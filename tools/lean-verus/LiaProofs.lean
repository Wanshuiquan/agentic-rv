import LiaProofModels
import Emit
import NumericLower

/-! Lean proof statements for sequence extrema and finite exclusion. An exact
integer sequence is interpreted pointwise through its existing ghost view. -/

namespace LeanVerus.LiaProofs

open Lean Meta
open LeanVerus.Numeric

private def intType : Expr := mkConst ``Int
private def listInt : Expr := mkApp (mkConst ``List [.zero]) intType

private def integerCast (e : Expr) : MetaM Expr := do
  let args := e.getAppArgs
  let src := args[2]!
  requireType src (mkConst ``Nat)
  let canonical := mkApp3 (mkConst ``Nat.cast [.zero]) intType (mkConst ``instNatCastInt) src
  unless ← isDefEq e canonical do throwError "expected standard integer cast: {e}"
  return src

private def contains (emit : Expr → MetaM Numeric.Term) (e : Expr) : MetaM (String × String) := do
  unless e.isAppOfArity ``Membership.mem 5 do throwError "expected integer list membership: {e}"
  let args := e.getAppArgs
  requireType args[3]! listInt
  requireType args[4]! intType
  let canonical ← mkAppM ``Membership.mem (args.extract 3 5)
  unless ← isDefEq e canonical do throwError "expected contextual list membership: {e}"
  return ((← emit args[3]!).code, (← emit args[4]!).code)

private def finRange (emit : Expr → MetaM Numeric.Term) (idx : Expr) : MetaM String := do
  let t ← inferType idx
  unless t.isAppOfArity ``Fin 1 do throwError "expected sequence index: {idx}"
  let len := t.getAppArgs[0]!
  unless len.isAppOfArity ``List.length 2 do throwError "expected a sequence length: {len}"
  requireType len.getAppArgs[1]! listInt
  return (← emit len).code

private partial def render (scope : Scope) (raw : Expr) : MetaM Numeric.Term :=
  translateWith (fun _ emit e => do
    let args := e.getAppArgs
    if e.isAppOfArity ``Nat.cast 3 then return some (← emit (← integerCast e))
    if e.isAppOfArity ``List.length 2 then
      requireType args[1]! listInt
      return some ⟨(← emit args[1]!).code ++ ".len()", 100⟩
    if e.isAppOfArity ``List.dropLast 2 then
      requireType args[1]! listInt
      return some ⟨(← emit args[1]!).code ++ ".drop_last()", 100⟩
    if e.isAppOfArity ``List.getLastD 3 || e.isAppOfArity ``List.headD 3 then
      requireType args[1]! listInt
      unless ← isDefEq args[2]! (mkIntLit 0) do throwError "unsupported sequence default {args[2]!}"
      -- The recommends clause and branch conditions make the default unreachable.
      let view := if e.isAppOfArity ``List.headD 3 then "[0]" else ".last()"
      return some ⟨(← emit args[1]!).code ++ view ++ ".view_int()", 100⟩
    if e.isAppOfArity ``seq_max_int 1 || e.isAppOfArity ``seq_min_int 1 then
      requireType args[0]! listInt
      return some ⟨e.getAppFn.constName!.getString! ++ "(" ++ (← emit args[0]!).code ++ ")", 100⟩
    if e.isAppOfArity ``Membership.mem 5 then
      let (xs, x) ← contains emit e
      return some ⟨"contains_int_elem(" ++ xs ++ ", " ++ x ++ ")", 100⟩
    if e.isAppOfArity ``List.get 3 then
      requireType args[1]! listInt
      let xs ← emit args[1]!
      let i ← emit args[2]!
      let sub := xs.code ++ "[" ++ i.code ++ "]"
      return some ⟨if xs.code == "s" then sub else "(#[trigger] " ++ sub ++ ").view_int()", 100⟩
    if e.isAppOfArity ``Exists 2 then
      lambdaTelescope args[1]! fun xs body => do
        unless xs.size == 1 do throwError "unexpected existential: {e}"
        let x := xs[0]!
        let name ← requireVarName (← x.fvarId!.getDecl).userName
        let child ← render ((x.fvarId!, name) :: scope) body
        if ← isDefEq (← inferType x) intType then
          return some ⟨"exists|" ++ name ++ ": int| " ++ child.code, 15⟩
        let len ← finRange emit x
        return some ⟨"exists|" ++ name ++ ": int| 0 <= " ++ name ++ " < " ++ len ++ " && " ++ child.atPrec 30, 15⟩
    else if e.isForall then
      forallTelescope e fun xs body => do
        if xs.size == 1 then
          let i := xs[0]!
          let len ← finRange emit i
          let rhs ← render ((i.fvarId!, "i") :: scope) body
          return some ⟨"forall|i: int| 0 <= i < " ++ len ++ " ==> " ++ rhs.code, 15⟩
        else
          unless xs.size == 3 do throwError "unsupported pairwise quantifier: {e}"
          let i := xs[0]!
          let j := xs[1]!
          let bound ← finRange emit i
          unless bound == (← finRange emit j) do throwError "pairwise indices refer to different lists"
          let h ← inferType xs[2]!
          unless ← isDefEq h (← mkAppM ``LT.lt #[i,j]) do throwError "expected sorted indices: {h}"
          let child ← render ((i.fvarId!, "i") :: (j.fvarId!, "j") :: scope) body
          return some ⟨"forall|i: int, j: int| 0 <= i < j < " ++ bound ++ " ==> " ++ child.code, 15⟩
    else
      return none) scope raw

private partial def renderSequenceBody (scope : Scope) (pad : String) (e : Expr) : MetaM String := do
  if let .letE name t v body _ := e then
    requireType v intType
    let n ← requireVarName name
    let rhs ← render scope v
    return ← withLocalDeclD name t fun x => do
      let inner ← renderSequenceBody ((x.fvarId!, n) :: scope) pad (body.instantiate1 x)
      return pad ++ "let " ++ n ++ " = " ++ rhs.code ++ ";\n" ++ inner
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let pred ← render scope args[1]!
    let l ← renderSequenceBody scope (pad ++ "    ") args[3]!
    let r ← renderSequenceBody scope (pad ++ "    ") args[4]!
    return pad ++ "if " ++ pred.code ++ " {\n" ++ l ++ "\n" ++ pad ++ "} else {\n" ++ r ++ "\n" ++ pad ++ "}"
  return pad ++ (← render scope e).code

private def emitExtremum (decl theoremName : Name) : MetaM Unit := do
  let some eqs ← getEqnsFor? decl | throwError "missing defining equations for {decl}"
  unless eqs.size == 1 do throwError "unexpected equations for {decl}"
  let prep ← forallTelescope (← getConstInfo theoremName).type fun xs body => do
    unless xs.size == 2 && body.isAppOfArity ``And 2 do throwError "expected extremum theorem for {decl}"
    let scope : Scope := [(xs[0]!.fvarId!, "xs")]
    let pre ← render scope (← inferType xs[1]!)
    let post ← body.getAppArgs.mapM fun e => do return (← render scope e).code
    pure (pre.code, post)
  let body ← forallTelescope (← getConstInfo eqs[0]!).type fun xs eq => do
    unless xs.size == 1 && eq.isAppOfArity ``Eq 3 do throwError "unexpected sequence equation {eq}"
    let args := eq.getAppArgs
    unless args[1]!.isAppOfArity decl 1 && args[1]!.getAppArgs == xs do
      throwError "expected defining equation for {decl}"
    renderSequenceBody [(xs[0]!.fvarId!, "xs")] "    " args[2]!
  let name := decl.getString!
  let lemmaName := theoremName.getString!
  LeanVerus.emit "lia_rqc" "" name "spec" decl.toString
    ("pub open spec fn " ++ name ++ "(xs: Seq<ExactInt>) -> int" ++
      contract "recommends" #[prep.1] ++ "\n    decreases xs.len(),\n{\n" ++ body ++ "\n}")
  LeanVerus.emit "lia_rqc" "" lemmaName "proof" theoremName.toString
    ("pub proof fn " ++ lemmaName ++ "(xs: Seq<ExactInt>)" ++
      contract "requires" #[prep.1] ++ contract "ensures" prep.2 ++ "\n    decreases xs.len(),")

private def emitProof (decl : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo decl).type fun xs body => do
    let mut scope : Scope := []
    let mut params : Array String := #[]
    let mut pre : Array String := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then pre := pre.push (← render scope t).code
      else
        let name ← requireVarName (← x.fvarId!.getDecl).userName
        let ty ← if ← isDefEq t listInt then
            pure (if name == "s" then "Seq<int>" else "Seq<ExactInt>")
          else if ← isDefEq t intType then pure "int"
          else throwError "unsupported LIA sequence parameter: {t}"
        scope := scope ++ [(x.fvarId!, name)]
        params := params.push (name ++ ": " ++ ty)
    let post ← render scope body
    let name := decl.getString!
    let header := "pub proof fn " ++ name ++ "(" ++ String.intercalate ", " params.toList ++ ")"
    let decreases := if decl == ``lemma_seq_pigeonhole then "\n    decreases excl.len()," else ""
    LeanVerus.emit "lia_rqc" "" name "proof" decl.toString
      (header ++ contract "requires" pre ++ contract "ensures" #[post.code] ++ decreases)

private def emitHasCut : MetaM Unit := do
  let decl := ``CRV.LiaSplitBound.cutOf
  let some eqs ← getEqnsFor? decl | failure
  let mut absent := #[]
  for e in eqs do
    let withoutCut ← forallTelescope (← getConstInfo e).type fun xs body => do
      unless xs.size == 1 && body.isAppOfArity ``Eq 3 do throwError "unexpected cut equation {body}"
      let args := body.getAppArgs
      let call := args[1]!
      unless call.isAppOfArity decl 1 do throwError "expected a cutOf application"
      let pat := call.getAppArgs[0]!
      unless pat.getAppArgs == xs do throwError "expected a direct constructor payload: {pat}"
      if args[2]!.isAppOfArity ``Option.none 1 then
        unless pat.isAppOfArity ``CRV.LiaSplitBound.guard 1 do throwError "unexpected cut-free constructor {pat}"
        return true
      else
        unless args[2]!.isAppOfArity ``Option.some 2 && args[2]!.getAppArgs[1]! == xs[0]! do
          throwError "expected the constructor's cut payload"
        return false
    if withoutCut then absent := absent.push "LiaSplitBound::Guard(_)"
  unless absent.size == 1 do throwError "expected exactly one cut-free constructor"
  LeanVerus.emit "lia_rqc" "LiaSplitBound" "has_cut_spec" "spec" decl.toString
    ("pub open spec fn has_cut_spec(&self) -> bool {\n    !matches!(*self, " ++ absent[0]! ++ ")\n}")

run_meta do
  let proofs := [``lemma_exists_above_all, ``lemma_exists_below_all,
    ``lemma_seq_pigeonhole, ``lemma_int_interval_pigeonhole]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in proofs ++ [``lemma_seq_max_int_spec, ``lemma_seq_min_int_spec, ``seqMax_value, ``seqMin_value] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitExtremum ``seq_max_int ``lemma_seq_max_int_spec
  emitExtremum ``seq_min_int ``lemma_seq_min_int_spec
  proofs.forM emitProof
  emitHasCut

end LeanVerus.LiaProofs
