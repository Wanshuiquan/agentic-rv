module

import CrvBlock3.RQCTiers
import all FrontendBoundsModel
import Lean
import all Emit

namespace LeanVerus.RqcExtras

open Lean Meta
open LeanVerus.Frontend

private def linearEvalQ (a : CRV.LinearAtom1D Rat) (z : Rat) : Prop := a.eval z

private def foldLowerQ (lowers : List (CRV.LowerBound Rat)) : CRV.LowerBound Rat :=
  lowers.foldl CRV.maxLower .negInf

private def foldUpperQ (uppers : List (CRV.UpperBound Rat)) : CRV.UpperBound Rat :=
  uppers.foldl CRV.minUpper .posInf

private theorem foldLowerQ_snoc (lowers : List (CRV.LowerBound Rat)) (l : CRV.LowerBound Rat) :
    foldLowerQ (lowers ++ [l]) = maxLowerQ (foldLowerQ lowers) l := by
  simp only [foldLowerQ, List.foldl_append, List.foldl_cons, List.foldl_nil, maxLowerQ_eq]

private theorem foldUpperQ_snoc (uppers : List (CRV.UpperBound Rat)) (u : CRV.UpperBound Rat) :
    foldUpperQ (uppers ++ [u]) = minUpperQ (foldUpperQ uppers) u := by
  simp only [foldUpperQ, List.foldl_append, List.foldl_cons, List.foldl_nil, minUpperQ_eq]

private def hellySpecQ (guards : Bool) (lowers : List (CRV.LowerBound Rat))
    (uppers : List (CRV.UpperBound Rat)) (excl : List Rat) : Bool :=
  guards && hellyDecisionQ (foldLowerQ lowers) (foldUpperQ uppers) excl

private theorem hellySpecQ_eq (guards : Bool) (lowers : List (CRV.LowerBound Rat))
    (uppers : List (CRV.UpperBound Rat)) (excl : List Rat) :
    hellySpecQ guards lowers uppers excl = CRV.hellyDecideQ guards lowers uppers excl := by
  cases guards <;> rfl

private def hellyScanQ (guards : Bool) (lowers : List (CRV.LowerBound Rat))
    (uppers : List (CRV.UpperBound Rat)) : Prop :=
  guards = true ∧ closedSingletonQ (foldLowerQ lowers) (foldUpperQ uppers)

private theorem hellyScanQ_iff (guards : Bool) (lowers : List (CRV.LowerBound Rat))
    (uppers : List (CRV.UpperBound Rat)) :
    hellyScanQ guards lowers uppers ↔ (guards = true ∧
      CRV.hellyDecideBounds (foldLowerQ lowers) (foldUpperQ uppers) (fun _ => false) ≠
      CRV.hellyDecideBounds (foldLowerQ lowers) (foldUpperQ uppers) (fun _ => true)) :=
  and_congr Iff.rfl (hellyProbe_iff_closedSingletonQ ..).symm

private theorem sampleOutputFacts (roots : List Rat) :
    0 < (CRV.samplePointsQ roots).length ∧
    (CRV.samplePointsQ roots).length ≤ 2 * roots.length + 1 ∧
    List.Pairwise (· < ·) (CRV.samplePointsQ roots) ∧
    ∀ q ∈ roots, q ∈ CRV.samplePointsQ roots := by
  exact ⟨List.length_pos_iff.mpr (CRV.samplePointsQ_nonempty roots),
    CRV.samplePointsQ_length_le roots, CRV.samplePointsQ_strictMono roots,
    fun _ h => CRV.mem_samplePointsQ_of_mem roots h⟩

private abbrev Scope := List (FVarId × String)

private def expected (actual target : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual target) do
    throwError "expected {target}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def valOf (name : Name) : MetaM Expr := do
  let .defnInfo decl ← getConstInfo name | throwError "expected definition {name}"
  return decl.value

private def clauses (heading : String) (items : Array String) : String :=
  if items.isEmpty then ""
  else "\n    " ++ heading ++ "\n        " ++
    String.intercalate ",\n        " items.toList ++ ","

private def contract (signature : String) (pre post : Array String) : String :=
  signature ++ clauses "requires" pre ++ clauses "ensures" post

private structure Record where
  owner : String
  name : String
  kind : String
  source : Name
  code : String

private def Record.print (d : Record) : IO Unit :=
  LeanVerus.emit "rqc" d.owner d.name d.kind (privateToUserName d.source).toString d.code

private def ratType : Expr := mkConst ``Rat
private def atomType : Expr := mkApp (mkConst ``CRV.LinearAtom1D [.zero]) ratType
private def cmpType : Expr := mkConst ``CRV.CmpOp

private def readVar (scope : Scope) (e : Expr) : MetaM String := do
  unless e.isFVar do throwError "expected a variable, found {e}"
  let some name := scope.lookup e.fvarId! | throwError "unknown variable {e}"
  return name

private partial def atomField (scope : Scope) (e : Expr) : MetaM String := do
  if e.isFVar then return ← readVar scope e
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let args := e.getAppArgs
    expected args[0]! ratType
    unless args[1]!.rawNatLit? == some 0 do throwError "unexpected rational literal {e}"
    expected args[2]! (mkApp (mkConst ``Rat.instOfNat) args[1]!)
    return "rat_zero()"
  let some head := e.getAppFn.constName? | throwError "invalid linear atom expression {e}"
  let some field := [(``CRV.LinearAtom1D.A, "a.view_rat()"), (``CRV.LinearAtom1D.B, "b.view_rat()"),
    (``CRV.LinearAtom1D.op, "op")].lookup head
    | throwError "unsupported linear atom expression {e}"
  let args ← appArgs e head 2
  expected args[0]! ratType
  return (← readVar scope args[1]!) ++ "." ++ field

private def arithmeticArgs (e : Expr) (op : Name) (inst : Expr) : MetaM (Array Expr) := do
  let args ← appArgs e op 6
  for ty in args.extract 0 3 do
    expected ty ratType
  expected args[3]! inst
  return args.extract 4 6

private def compileLinearEval : MetaM Record := do
  lambdaTelescope (← valOf ``linearEvalQ) fun params body => do
    unless params.size == 2 do throwError "incorrect linear evaluation arity"
    expected (← inferType params[0]!) atomType
    expected (← inferType params[1]!) ratType
    let scope := [(params[0]!.fvarId!, "self"), (params[1]!.fvarId!, "z.view_rat()")]
    let atom := atomField scope
    let _ ← appArgs body ``CRV.LinearAtom1D.eval 6
    let call ← appArgs (← unfoldDefinition body) ``CRV.CmpOp.eval 6
    expected call[0]! ratType
    expected call[1]! (mkConst ``Rat.instLT)
    expected call[2]! (mkConst ``Rat.instLE)
    let mul ← arithmeticArgs call[4]! ``HMul.hMul
      (mkApp2 (mkConst ``instHMul [.zero]) ratType (mkConst ``Rat.instMul))
    let lhs ← atom mul[0]!
    let rhs ← atom mul[1]!
    let op ← atom call[3]!
    let threshold ← atom call[5]!
    -- The SMT witness can be any exact representation of the Lean product.
    let spec := "exists|r: (int, int)| #[trigger] crate::num::rat_wf(r)\n" ++
      "            && rat_eq(r, crate::num::rat_mul(" ++ lhs ++ ", " ++ rhs ++ "))\n" ++
      "            && res == " ++ op ++ ".eval_rat_spec(r, " ++ threshold ++ ")"
    return ⟨"LinearAtom1D", "eval_rat", "exec", ``CRV.LinearAtom1D.eval,
      contract "pub fn eval_rat(&self, z: &ExactRat) -> (res: bool)" #["self.wf()", "z.wf()"] #[spec]⟩

private def compileLinearRoot : MetaM Record := do
  lambdaTelescope (← valOf ``CRV.LinearAtom1D.root) fun params body => do
    unless params.size == 1 do throwError "incorrect linear root arity"
    expected (← inferType params[0]!) atomType
    let atom := atomField [(params[0]!.fvarId!, "self")]
    let branches ← appArgs body ``ite 5
    let eq ← appArgs branches[1]! ``Eq 3
    expected eq[0]! ratType
    let coefficient ← atom eq[1]!
    let zero ← atom eq[2]!
    unless zero == "rat_zero()" do throwError "root existence must test division by zero"
    let noneBranch ← appArgs branches[3]! ``Option.none 1
    expected noneBranch[0]! ratType
    let someBranch ← appArgs branches[4]! ``Option.some 2
    expected someBranch[0]! ratType
    let div ← arithmeticArgs someBranch[1]! ``HDiv.hDiv
      (mkApp2 (mkConst ``instHDiv [.zero]) ratType (mkConst ``Rat.instDiv))
    let numerator ← atom div[0]!
    let denominator ← atom div[1]!
    unless coefficient == denominator do throwError "incorrect zero test for quotient denominator"
    let quotient := "r.view_rat().0 * " ++ denominator ++ ".0 * " ++ numerator ++ ".1 == " ++
      numerator ++ ".0 * " ++ denominator ++ ".1 * r.view_rat().1"
    let spec := "match res {\n            Some(r) => r.wf()\n                && " ++
      quotient ++ ",\n            None => true,\n        }"
    let someEquation := "res.is_some() <==> !rat_eq(" ++ coefficient ++ ", " ++ zero ++ ")"
    return ⟨"LinearAtom1D", "root", "exec", ``CRV.LinearAtom1D.root,
      contract "pub fn root(&self) -> (res: Option<ExactRat>)" #["self.wf()"] #[someEquation, spec]⟩

private def compileBoundClone (owner : String) (ty : Expr) : MetaM Record := do
  lambdaTelescope (← unfoldDefinition (mkApp (mkConst ``id [.succ .zero]) ty)) fun params body => do
    unless params.size == 1 && body == params[0]! do throwError "expected identity for bound cloning"
    expected (← inferType body) ty
    return ⟨owner, "clone_bound", "exec", ``id,
      contract "pub fn clone_bound(&self) -> (res: Self)" #["self.wf()"] #["res == *self"]⟩

private def lowerType := mkApp (mkConst ``CRV.LowerBound [.zero]) ratType
private def upperType := mkApp (mkConst ``CRV.UpperBound [.zero]) ratType

private def listType (item : Expr) := mkApp (mkConst ``List [.zero]) item

private def lowerFold : Name × String := (``foldLowerQ, "fold_max_lower_spec")
private def upperFold : Name × String := (``foldUpperQ, "fold_min_upper_spec")

private partial def lowerHelly (scope : Scope) (raw : Expr) : MetaM String := do
  let e := raw.headBeta.consumeMData
  if e.isFVar then return ← readVar scope e
  let some head := e.getAppFn.constName? | throwError "unsupported Helly expression {e}"
  let emit := lowerHelly scope
  if head == ``Bool.and || head == ``And then
    let args ← appArgs e head 2
    return (← emit args[0]!) ++ " && " ++ (← emit args[1]!)
  if head == ``Eq then
    let args ← appArgs e head 3
    expected args[0]! (mkConst ``Bool)
    expected args[2]! (mkConst ``Bool.true)
    return ← emit args[1]!
  let signatures := [(``hellyDecisionQ, "helly_decide_bounds_spec", 3),
    (``closedSingletonQ, "is_closed_singleton_spec", 2),
    (lowerFold.1, lowerFold.2, 1), (upperFold.1, upperFold.2, 1)]
  let some (_, name, arity) := signatures.find? (fun (symbol, _, _) => head == symbol)
    | throwError "unmapped Helly operation {head}"
  let args ← appArgs e head arity
  return name ++ "(" ++ String.intercalate ", " (← args.toList.mapM emit) ++ ")"

private def compileFold (isLower : Bool) : MetaM Record := do
  let (source, rustFn) := if isLower then lowerFold else upperFold
  let ty := if isLower then lowerType else upperType
  let tyName := if isLower then "LowerBound" else "UpperBound"
  let argName := if isLower then "lowers" else "uppers"
  let initial := if isLower then "NegInf" else "PosInf"
  let initialCtor := if isLower then ``CRV.LowerBound.negInf else ``CRV.UpperBound.posInf
  let operation := if isLower then ``CRV.maxLower else ``CRV.minUpper
  let selector := if isLower then ``maxLowerQ else ``minUpperQ
  let order := if isLower then ``lowerLeQ else ``upperLeQ
  lambdaTelescope (← valOf source) fun formals body => do
    unless formals.size == 1 do throwError "bound fold argument count changed"
    expected (← inferType formals[0]!) (listType ty)
    let args ← appArgs body ``List.foldl 5
    for target in args.extract 0 2 do expected target ty
    expected args[2]! (mkApp2 (mkConst operation [.zero]) ratType (mkConst ``Rat.linearOrder))
    expected args[3]! (mkApp (mkConst initialCtor [.zero]) ratType)
    expected args[4]! formals[0]!
    let select ← lambdaTelescope (← valOf selector) fun vars expr => do
      unless vars.size == 2 do throwError "bound selector argument count changed"
      let branches ← appArgs expr ``ite 5
      expected branches[1]! (mkApp2 (mkConst order) vars[0]! vars[1]!)
      let scope := [(vars[0]!.fvarId!, "prev"), (vars[1]!.fvarId!, "last")]
      let thenValue ← readVar scope branches[3]!
      let elseValue ← readVar scope branches[4]!
      return "if prev.le_spec(&last) { " ++ thenValue ++ " } else { " ++ elseValue ++ " }"
    let signature := "pub open spec fn " ++ rustFn ++ "(" ++ argName ++ ": Seq<" ++ tyName ++ ">) -> " ++ tyName
    let code := signature ++ "\n    decreases " ++ argName ++ ".len(),\n{\n" ++
      "    if " ++ argName ++ ".len() == 0 {\n        " ++ tyName ++ "::" ++ initial ++ "\n" ++
      "    } else {\n        let prev = " ++ rustFn ++ "(" ++ argName ++ ".drop_last());\n" ++
      "        let last = " ++ argName ++ ".last();\n        " ++ select ++ "\n    }\n}"
    return ⟨"", rustFn, "spec", source, code⟩

private def lowerDeclaration (source : Name) (tys : Array Expr) (names : Array String) : MetaM String := do
  lambdaTelescope (← valOf source) fun args body => do
    unless args.size == tys.size && args.size == names.size do
      throwError "arity changed for {source}"
    let mut scope : Scope := []
    for arg in args, ty in tys, name in names do
      expected (← inferType arg) ty
      scope := (arg.fvarId!, name) :: scope
    lowerHelly scope body

private def allWf (seq : String) : String :=
  "forall|i: int| 0 <= i < " ++ seq ++ ".len() ==> (#[trigger] " ++ seq ++ "[i]).wf()"

private def compileHelly : MetaM (List Record) := do
  let tys := #[mkConst ``Bool, listType lowerType, listType upperType]
  let spec ← lowerDeclaration ``hellySpecQ (tys.push (listType ratType)) #["guards", "lowers", "uppers", "excl"]
  let scan ← lowerDeclaration ``hellyScanQ tys #["guards", "lowers@", "uppers@"]
  let specCode := "pub open spec fn helly_spec(\n    guards: bool,\n    lowers: Seq<LowerBound>,\n" ++
    "    uppers: Seq<UpperBound>,\n    excl: Seq<ExactRat>,\n) -> bool {\n    " ++ spec ++ "\n}"
  let execSig := "pub fn helly_decide(\n    guards: bool,\n    lowers: &[LowerBound],\n" ++
    "    uppers: &[UpperBound],\n    excluded: &[ExactRat],\n) -> (res: (bool, Ghost<bool>))"
  let code := contract execSig (#["lowers@", "uppers@", "excluded@"].map allWf)
    #["res.0 == helly_spec(guards, lowers@, uppers@, excluded@)", "res.1@ == (" ++ scan ++ ")"]
  return [⟨"", "helly_spec", "spec", ``hellySpecQ, specCode⟩, ⟨"", "helly_decide", "exec", ``hellySpecQ, code⟩]

private partial def natTerm (scope : Scope) (e : Expr) : MetaM String := do
  let letDown := natTerm scope
  if e.isAppOfArity ``List.length 2 then
    let args := e.getAppArgs
    expected args[0]! ratType
    if e.getAppArgs[1]!.isAppOfArity ``CRV.samplePointsQ 1 then
      let _ ← readVar scope e.getAppArgs[1]!.getAppArgs[0]!
      return "samples@.len()"
    return (← readVar scope e.getAppArgs[1]!) ++ "@.len()"
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let args := e.getAppArgs
    expected args[0]! (mkConst ``Nat)
    expected args[2]! (mkApp (mkConst ``instOfNatNat) args[1]!)
    let some n := args[1]!.rawNatLit? | throwError "expected a natural literal"
    return toString n
  let some head := e.getAppFn.constName? | throwError "unsupported natural expression {e}"
  unless head == ``HAdd.hAdd || head == ``HMul.hMul do
    throwError "unsupported natural operation {head}"
  let args ← appArgs e head 6
  let ty := mkConst ``Nat
  for arg in args.extract 0 3 do expected arg ty
  let (operator, adapter, instanceName) :=
    if head == ``HAdd.hAdd then ("+", ``instHAdd, ``instAddNat)
    else ("*", ``instHMul, ``instMulNat)
  expected args[3]! (mkApp2 (mkConst adapter [.zero]) ty (mkConst instanceName))
  let a ← letDown args[4]!
  let b ← letDown args[5]!
  return "(" ++ a ++ " " ++ operator ++ " " ++ b ++ ")"

private def checkRatLess (e : Expr) : MetaM Unit := do
  lambdaTelescope e fun args body => do
    unless args.size == 2 do throwError "expected binary rational strict order"
    let applied ← appArgs body ``LT.lt 4
    expected applied[0]! ratType
    expected applied[1]! (mkConst ``Rat.instLT)
    expected applied[2]! args[0]!
    expected applied[3]! args[1]!

private def compileSamplePoints : MetaM (List Record) := do
  let .thmInfo info ← getConstInfo ``sampleOutputFacts | throwError "missing sample output proof"
  forallTelescope info.type fun params goal => do
    unless params.size == 1 do throwError "sample output theorem arity changed"
    let roots := params[0]!
    expected (← inferType roots) (listType ratType)
    let scope := [(roots.fvarId!, "roots")]
    let sampleTerm := mkApp (mkConst ``CRV.samplePointsQ) roots
    let posProps ← appArgs goal ``And 2
    let lenProps ← appArgs posProps[1]! ``And 2
    let seqProps ← appArgs lenProps[1]! ``And 2
    let lt ← appArgs posProps[0]! ``LT.lt 4
    expected lt[0]! (mkConst ``Nat)
    expected lt[1]! (mkConst ``instLTNat)
    let pos := (← natTerm scope lt[3]!) ++ " > " ++ (← natTerm scope lt[2]!)
    let le ← appArgs lenProps[0]! ``LE.le 4
    expected le[0]! (mkConst ``Nat)
    expected le[1]! (mkConst ``instLENat)
    let size := (← natTerm scope le[2]!) ++ " <= " ++ (← natTerm scope le[3]!)
    let pairwise ← appArgs seqProps[0]! ``List.Pairwise 3
    expected pairwise[0]! ratType
    checkRatLess pairwise[1]!
    expected pairwise[2]! sampleTerm
    forallTelescope seqProps[1]! fun memberArgs goal => do
      unless memberArgs.size == 2 do throwError "sample membership theorem arity changed"
      let target := memberArgs[0]!
      expected (← inferType target) ratType
      for (term, list) in [(← inferType memberArgs[1]!, roots), (goal, sampleTerm)] do
        let args ← appArgs term ``Membership.mem 5
        expected args[0]! ratType
        expected args[1]! (listType ratType)
        expected args[2]! (mkApp (mkConst ``List.instMembership [.zero]) ratType)
        expected args[3]! list
        expected args[4]! target
      let code := contract "pub fn build_sample_points(roots: &[ExactRat]) -> (samples: Vec<ExactRat>)"
        #[allWf "roots@"]
        #[pos, size, "strictly_increasing_spec(samples@)",
          "forall|i: int| 0 <= i < roots@.len() ==> contains_rat_elem(samples@, (#[trigger] roots@[i]).view_rat())"]
      let ordering := "pub open spec fn strictly_increasing_spec(xs: Seq<ExactRat>) -> bool {\n" ++
        "    (" ++ allWf "xs" ++ ")\n" ++
        "        && (forall|i: int, j: int|\n" ++
        "            0 <= i < j < xs.len() ==> rat_lt((#[trigger] xs[i]).view_rat(), (#[trigger] xs[j]).view_rat()))\n}"
      return [⟨"", "strictly_increasing_spec", "spec", ``List.Pairwise, ordering⟩,
        ⟨"", "build_sample_points", "exec", ``sampleOutputFacts, code⟩]

private def emptyConjQ : CRV.ConjBounds := {}

private def pushConjQ (before : CRV.ConjBounds) (b : CRV.SignSplitBound) : CRV.ConjBounds :=
  before.combine (CRV.boundOf b)

private structure ConjField where
  leanName : Name
  rustName : String
  element : Option (Expr × String) := none

private def conjFields : Array ConjField := #[
  { leanName := ``CRV.ConjBounds.guards, rustName := "guards" },
  { leanName := ``CRV.ConjBounds.lowers, rustName := "lowers", element := some (lowerType, "LowerBound") },
  { leanName := ``CRV.ConjBounds.uppers, rustName := "uppers", element := some (upperType, "UpperBound") },
  { leanName := ``CRV.ConjBounds.excluded, rustName := "excluded", element := some (ratType, "ExactRat") }
]

private inductive Value where
  | plain (code : String)
  | emptySeq (itemType : String)
  | one (item : String)

private def Value.render : Value → String
  | .plain code => code
  | .emptySeq itemType => "Seq::<" ++ itemType ++ ">::empty()"
  | .one item => "seq![" ++ item ++ "]"

private def appendValue (left right : Value) : Value :=
  match left, right with
  | .emptySeq _, r => r
  | l, .emptySeq _ => l
  | l, .one item => .plain (l.render ++ ".push(" ++ item ++ ")")
  | l, r => .plain (l.render ++ " + " ++ r.render)

private partial def lowerConj (scope : Scope) (raw : Expr) : MetaM Value := do
  let e := raw.headBeta.consumeMData
  if e.isFVar then return .plain (← readVar scope e)
  let some head := e.getAppFn.constName? | throwError "unsupported conjunction expression {e}"
  let args := e.getAppArgs
  let emit := lowerConj scope
  if head == ``Bool.true || head == ``Bool.false then
    let _ ← appArgs e head 0
    return .plain (if head == ``Bool.true then "true" else "false")
  if head == ``Bool.and then
    let args ← appArgs e head 2
    let a := (← emit args[0]!).render
    let b := (← emit args[1]!).render
    return .plain (if a == "true" then b else if b == "true" then a else "(" ++ a ++ " && " ++ b ++ ")")
  if let some index := conjFields.findIdx? (fun field => field.leanName == head) then
    let args ← appArgs e head 1
    let x := args[0]!
    if x.isAppOfArity ``CRV.ConjBounds.mk conjFields.size then
      return ← emit x.getAppArgs[index]!
    let name ← readVar scope x
    let some field := conjFields[index]? | throwError "missing conjunction field"
    return .plain (name ++ "." ++ field.rustName ++ (if field.element.isSome then "@" else ""))
  if head == ``List.nil || head == ``List.cons then
    let args ← appArgs e head (if head == ``List.nil then 1 else 3)
    let some (_, itemName) := (conjFields.filterMap (·.element)).find? (fun (t, _) => t.eqv args[0]!)
      | throwError "unsupported conjunction list element type {args[0]!}"
    if head == ``List.nil then return .emptySeq itemName
    let nil ← appArgs args[2]! ``List.nil 1
    expected nil[0]! args[0]!
    return .one ((← emit args[1]!).render)
  if head == ``HAppend.hAppend then
    let args ← appArgs e head 6
    let listTy := args[0]!
    let element ← appArgs listTy ``List 1
    expected args[1]! listTy
    expected args[2]! listTy
    expected args[3]! (mkApp2 (mkConst ``instHAppendOfAppend [.zero]) listTy
      (mkApp (mkConst ``List.instAppend [.zero]) element[0]!))
    return appendValue (← emit args[4]!) (← emit args[5]!)
  if head == ``CRV.LowerBound.finite || head == ``CRV.UpperBound.finite then
    let args ← appArgs e head 3
    expected args[0]! ratType
    let target := if head == ``CRV.LowerBound.finite then "LowerBound" else "UpperBound"
    let value := (← emit args[1]!).render
    let strict := (← emit args[2]!).render
    return .plain (target ++ "::Finite { val: " ++ value ++ ", strict: " ++ strict ++ " }")
  throwError "unsupported conjunction expression {e} with {args.size} arguments"

private def lowerConjFields (target : String) (scope : Scope) (model : Expr) : MetaM (Array String) := do
  let args ← appArgs model ``CRV.ConjBounds.mk conjFields.size
  (conjFields.zip args).mapM fun (field, expr) => do
    let value ← lowerConj scope expr
    let fieldName := target ++ "." ++ field.rustName
    if field.element.isNone then return fieldName ++ " == " ++ value.render
    return fieldName ++ "@ =~= " ++ value.render

private def specializeCase (e ctor expectedDiscr : Expr) : MetaM Expr := do
  let some matcher ← matchMatcherApp? e | throwError "expected a constructor case in {e}"
  let some discr := matcher.discrs[0]? | throwError "missing constructor discriminant"
  unless matcher.discrs.size == 1 && matcher.remaining.isEmpty do
    throwError "unexpected number of conjunction discriminants"
  expected discr expectedDiscr
  expected (← inferType expectedDiscr) (← inferType ctor)
  let specialized := { matcher with discrs := #[ctor] }
  let .reduced rhs ← reduceMatcher? specialized.toExpr
    | throwError "constructor case did not reduce at {ctor}"
  return rhs

private def exactCtors (typeName : Name) (ctors : List Name) : MetaM Unit := do
  let info ← getConstInfoInduct typeName
  unless info.ctors.length == ctors.length && info.ctors.all ctors.contains do
    throwError "unexpected variants for {typeName}"

private def compileConjBounds : MetaM (List Record) := do
  let owner := "ConjBounds"
  let conjTy := mkConst ``CRV.ConjBounds
  let empty ← lowerConjFields "res" [] (← valOf ``emptyConjQ)
  let combine ← lambdaTelescope (← valOf ``CRV.ConjBounds.combine) fun vars body => do
    unless vars.size == 2 do throwError "ConjBounds.combine argument count changed"
    for var in vars do expected (← inferType var) conjTy
    lowerConjFields "res" [(vars[0]!.fvarId!, "self"), (vars[1]!.fvarId!, "other")] body
  let push ← lambdaTelescope (← valOf ``pushConjQ) fun vars body => do
    unless vars.size == 2 do throwError "push argument count changed"
    let call ← appArgs body ``CRV.ConjBounds.combine 2
    expected call[0]! vars[0]!
    let boundFn ← appArgs call[1]! ``CRV.boundOf 1
    expected boundFn[0]! vars[1]!
    exactCtors ``CRV.SignSplitBound [``CRV.SignSplitBound.guard, ``CRV.SignSplitBound.bound]
    let branchModel ← unfoldDefinition call[1]!
    let scope := [(vars[0]!.fvarId!, "old(self)")]
    let branch := fun localScope arm => do
      let combine := mkApp2 (mkConst ``CRV.ConjBounds.combine) vars[0]! arm
      lowerConjFields "final(self)" (localScope ++ scope) (← unfoldDefinition combine)
    let guard ← withLocalDeclD `flag (mkConst ``Bool) fun flag => do
      branch [(flag.fvarId!, "flag")] (← specializeCase branchModel (mkApp (mkConst ``CRV.SignSplitBound.guard) flag) vars[1]!)
    let comparison := [(``CRV.CmpOp.eq, "Eq"), (``CRV.CmpOp.ne, "Ne"), (``CRV.CmpOp.lt, "Lt"),
      (``CRV.CmpOp.le, "Le"), (``CRV.CmpOp.gt, "Gt"), (``CRV.CmpOp.ge, "Ge")]
    exactCtors ``CRV.CmpOp (comparison.map Prod.fst)
    let bounds ← withLocalDeclD `op cmpType fun op => withLocalDeclD `threshold ratType fun threshold => do
      let rhs ← specializeCase branchModel (mkApp2 (mkConst ``CRV.SignSplitBound.bound) op threshold) vars[1]!
      comparison.mapM fun (opName, name) => do
        let post ← branch [(threshold.fvarId!, "threshold")] (← specializeCase rhs (mkConst opName) op)
        return "                CmpOp::" ++ name ++ " => {\n                    " ++
          String.intercalate "\n                        && " post.toList ++ "\n                }\n"
    return "match b {\n            SignSplitBound::Guard(flag) => {\n                " ++
      String.intercalate "\n                    && " guard.toList ++
      "\n            }\n            SignSplitBound::Bound { op, threshold } => match op {\n" ++
      String.join bounds ++ "            }\n        }"
  return [
    ⟨owner, "empty_true", "exec", ``emptyConjQ,
      contract "pub fn empty_true() -> (res: Self)" #[] empty⟩,
    ⟨owner, "combine", "exec", ``CRV.ConjBounds.combine,
      contract "pub fn combine(self, other: Self) -> (res: Self)" #[] combine⟩,
    ⟨owner, "push_sign_split", "exec", ``pushConjQ,
      contract "pub fn push_sign_split(&mut self, b: SignSplitBound)" #[] #[push]⟩
  ]

private def checkAxioms (name : Name) : MetaM Unit := do
  for usedAxiom in ← collectAxioms name do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains usedAxiom do
      throwError "unexpected axiom {usedAxiom} in {name}"

run_meta do
  for name in [``hellySpecQ_eq, ``hellyScanQ_iff, ``foldLowerQ_snoc, ``foldUpperQ_snoc,
      ``sampleOutputFacts, ``linearEvalQ, ``CRV.LinearAtom1D.root, ``emptyConjQ, ``pushConjQ] do
    checkAxioms name
  let records ← [compileLinearEval, compileLinearRoot, compileBoundClone "LowerBound" lowerType,
    compileBoundClone "UpperBound" upperType].mapM id
  let folds ← [true, false].mapM compileFold
  let helly ← compileHelly
  let samples ← compileSamplePoints
  let conj ← compileConjBounds
  for record in records ++ folds ++ helly ++ samples ++ conj do record.print

end LeanVerus.RqcExtras
