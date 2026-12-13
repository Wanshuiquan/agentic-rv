import Emit
import CrvBlock3.RqcLRA
import NumericLower

/-! Compile Lean's LRA affine equations into the Rust ghost syntax. Targets
are represented by de Bruijn positions for indices in the Rust AST's range.
The extra Rust-only malformed rational constructor is rejected explicitly. -/

namespace LeanVerus.LraAffine

open Lean Meta
open LeanVerus.Numeric

noncomputable def ratValue (q : Pair) : ℝ := ((q.1 : Int) : ℝ) / ((q.2 : Int) : ℝ)

theorem ratValue_eq (q : Pair) : ratValue q = (value q : ℝ) := by
  simp [ratValue, value]

private def optionIndex {V : Type} (ix : V → Int) : Option V → Int
  | none => 0
  | some v => ix v + 1

theorem absentTarget_index {V : Type} (ix : V → Int) (h : ∀ v, 0 ≤ ix v) (v : V) :
    (CRV.LraTargeting.none : CRV.LraTargeting V).test v = decide (ix v = -1) := by
  simp [CRV.LraTargeting.none, show ix v ≠ -1 by have := h v; omega]

theorem hereTarget_index {V : Type} (ix : V → Int) (h : ∀ v, 0 ≤ ix v) (v : Option V) :
    CRV.LraTargeting.here.test v = decide (optionIndex ix v = 0) := by
  cases v with
  | none => rfl
  | some v => simp [CRV.LraTargeting.here, optionIndex, show ix v + 1 ≠ 0 by have := h v; omega]

theorem atomParts_mkAtom {V : Type} (op : CRV.CmpOp) (l r : RV.Poly V) :
    CRV.arithAtomParts (CRV.mkArithAtom op l r) = (op, l, r) := by
  cases op <;> rfl

private def ratType : Expr := mkConst ``Rat
private def realType : Expr := mkConst ``Real
private def cmpType : Expr := mkConst ``CRV.CmpOp
private def mkPoly (w : Expr) : Expr := mkApp (mkConst ``RV.Poly) w
private def mkAffine (w : Expr) : Expr := mkApp (mkConst ``CRV.ConstAffineExpr) w

private def eqZeroRat : ℚ := 0
private def eqOneRat : ℚ := 1

private def indent (pad text : String) : String :=
  String.intercalate "\n" ((text.splitOn "\n").map (pad ++ ·))

private def emitIf (condition yes no : String) : String :=
  "if " ++ condition ++ " {\n" ++ indent "    " yes ++ "\n} else {\n" ++ indent "    " no ++ "\n}"

private def emitMatch (subject : String) (rows : List (String × String)) : String :=
  "match " ++ subject ++ " {\n" ++
    String.join (rows.map fun (p, r) => indent "    " (p ++ " => " ++ r ++ ",") ++ "\n") ++ "}"

private structure Context where
  scope : Scope := []
  substitute : List (Expr × Expr) := []
  reuse : List (Expr × String) := []
  target : Option Expr := none
  fuel : Nat := 100

private def rewritten (ctx : Context) (e : Expr) : Expr :=
  e.replace fun x => ctx.substitute.lookup x.consumeMData

private def requireOp (f : Name) (e : Expr) (explicit : Array Expr) : MetaM Unit := do
  let canonical ← mkAppM f explicit
  unless ← isDefEq e canonical do throwError "nonstandard operation in affine lowering: {e}"

private def polyOp (ctor : Name) : Option String :=
  if [``RV.Poly.add,``CRV.ConstAffineExpr.add].contains ctor then some "Add"
  else if [``RV.Poly.sub,``CRV.ConstAffineExpr.sub].contains ctor then some "Sub"
  else if ctor == ``RV.Poly.mul then some "Mul"
  else none

private partial def render (ctx : Context) (raw : Expr) : MetaM Numeric.Term := do
  if ctx.fuel == 0 then throwError "unable to reduce affine expression: {raw}"
  let e := (rewritten ctx raw).consumeMData
  if let some reused := ctx.reuse.lookup e then return ⟨reused, 100⟩
  let ctx := {ctx with fuel := ctx.fuel - 1}
  let emit := render ctx
  if e.isFVar then
    let some text := ctx.scope.lookup e.fvarId! | throwError "unbound affine value {e}"
    return ⟨text, 100⟩
  if let .letE name t v body _ := e then
    let v ← emit v
    let nameRust := if name.toString == "k" then "k" else "value_" ++ toString ctx.scope.length
    return ← withLocalDeclD name t fun x => do
      let code ← render {ctx with scope := (x.fvarId!, nameRust) :: ctx.scope} (body.instantiate1 x)
      return ⟨"{\n" ++ indent "    " ("let " ++ nameRust ++ " = " ++ v.code ++ ";\n" ++ code.code) ++ "\n}", 100⟩
  let some f := e.getAppFn.constName? | throwError "unsupported affine expression {e}"
  let args := e.getAppArgs
  if e.isConstOf ``Bool.true then return ⟨"true", 100⟩
  if e.isConstOf ``Bool.false then return ⟨"false", 100⟩
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
    return ← emit args[1]!
  if e.isAppOfArity ``CRV.LraTargeting.test 3 then
    unless ctx.target == some args[1]! do throwError "unmapped affine targeting: {e}"
    return ⟨(← emit args[2]!).code ++ " == target", 40⟩
  if e.isAppOfArity ``Option.none 1 then return ⟨"None", 100⟩
  if e.isAppOfArity ``Option.some 2 then
    return ⟨"Some(" ++ (← emit args[1]!).code ++ ")", 100⟩
  if e.isAppOfArity ``Pure.pure 4 then
    let canonical ← mkAppM ``Option.some #[args[3]!]
    unless ← isDefEq e canonical do throwError "non-Option pure in affine lowering: {e}"
    return ← emit canonical
  if e.isAppOfArity ``Bind.bind 6 then
    let canonical ← mkAppM ``Option.bind (args.extract 4 6)
    unless ← isDefEq e canonical do throwError "non-Option bind in affine lowering: {e}"
    let input := args[4]!.consumeMData
    if input.isAppOfArity ``Option.none 1 then return ⟨"None", 100⟩
    if input.isAppOfArity ``Option.some 2 then
      return ← emit (args[5]!.beta #[input.getAppArgs[1]!])
    let src ← emit input
    let rhs ← lambdaTelescope args[5]! fun xs body => do
      unless xs.size == 1 do throwError "unsupported Option payload: {e}"
      render {ctx with scope := (xs[0]!.fvarId!, "q") :: ctx.scope} body
    return ⟨emitMatch src.code [("Some(q)", rhs.code), ("None", "None")], 100⟩
  if e.isAppOfArity ``Prod.mk 4 then
    return ⟨"(" ++ (← emit args[2]!).code ++ ", " ++ (← emit args[3]!).code ++ ")", 100⟩
  if e.isAppOfArity ``ite 5 then
    let pred ← emit args[1]!
    let yes ← emit args[3]!
    let no ← emit args[4]!
    return ⟨emitIf pred.code yes.code no.code, 1⟩
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Rat then
    if ← isDefEq e (mkConst ``eqZeroRat) then return ⟨"0 as real", 75⟩
    if ← isDefEq e (mkConst ``eqOneRat) then return ⟨"1 as real", 75⟩
    throwError "unsupported rational literal {e}"
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Rat then
    return Numeric.Term.binary "==" 40 (← emit args[1]!) (← emit args[2]!)
  if e.isAppOfArity ``LT.lt 4 && args[0]!.isConstOf ``Rat then
    requireOp f e (args.extract 2 4)
    if ← isDefEq args[2]! (mkConst ``eqZeroRat) then
      return Numeric.Term.binary ">" 50 (← emit args[3]!) (← emit args[2]!)
    return Numeric.Term.binary "<" 50 (← emit args[2]!) (← emit args[3]!)
  if args.size == 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].contains f then
    let ty := args[0]!
    unless ty.isConstOf ``Rat || ty.isConstOf ``Real do throwError "unsupported scalar operator {e}"
    for a in args.extract 1 3 do
      unless a == ty do throwError "heterogeneous scalar operator {e}"
    requireOp f e (args.extract 4 6)
    let (op, pri) := if f == ``HAdd.hAdd then ("+", 60) else if f == ``HSub.hSub then ("-", 60)
      else if f == ``HMul.hMul then ("*", 70) else ("/", 70)
    return Numeric.Term.binary op pri (← emit args[4]!) (← emit args[5]!)
  if e.isAppOfArity ``Inv.inv 3 && args[0]!.isConstOf ``Rat then
    requireOp f e (args.extract 2 3)
    return Numeric.Term.binary "/" 70 ⟨"(1 as real)", 100⟩ (← emit args[2]!)
  if e.isAppOfArity ``Int.cast 3 && args[0]!.isConstOf ``Real then
    let canonical := mkApp3 (mkConst ``Int.cast [.zero]) realType (mkConst ``Real.instIntCast) args[2]!
    unless ← isDefEq e canonical do throwError "nonstandard real cast: {e}"
    return ⟨"(" ++ (← translate ctx.scope args[2]!).code ++ " as real)", 100⟩
  if e.isAppOfArity ``CRV.polyConstant 2 then
    return ⟨"lra_poly_constant(" ++ (← emit args[1]!).code ++ ")", 100⟩
  if e.isAppOfArity ``CRV.CmpOp.rev 1 then
    return ⟨(← emit args[0]!).atPrec 90 ++ ".rev_spec()", 90⟩
  if [``RV.Poly.const,``CRV.ConstAffineExpr.const].contains f && args.size == 2 then
    return ⟨"LraPoly::Const(" ++ (← emit args[1]!).code ++ ")", 100⟩
  if [``RV.Poly.var,``CRV.ConstAffineExpr.var].contains f && args.size == 2 then
    return ⟨"LraPoly::Var(" ++ (← emit args[1]!).code ++ ")", 100⟩
  if let some op := polyOp f then
    unless args.size == 3 do throwError "unexpected polynomial operands: {e}"
    return ⟨"LraPoly::" ++ op ++ "(Box::new(" ++ (← emit args[1]!).code ++ "), Box::new(" ++
      (← emit args[2]!).code ++ "))", 100⟩
  if e.isAppOfArity ``CRV.ConstAffineExpr.smul 3 then
    return ⟨"LraPoly::Mul(Box::new(LraPoly::Const(" ++ (← emit args[1]!).code ++ ")), Box::new(" ++
      (← emit args[2]!).code ++ "))", 100⟩
  if e.isAppOfArity ``CRV.LinearTargetAtom.unit 3 then
    return ⟨"LraLinearAtom::Unit(" ++ (← emit args[1]!).code ++ ", " ++ (← emit args[2]!).code ++ ")", 100⟩
  if e.isAppOfArity ``CRV.LinearTargetAtom.free 2 then
    let atom := args[1]!
    unless atom.isAppOfArity ``CRV.mkArithAtom 4 do throwError "unexpected free normalized atom: {e}"
    let parts ← (atom.getAppArgs.extract 1 4).mapM fun a => do return (← emit a).code
    return ⟨"LraLinearAtom::Free(" ++ String.intercalate ", " parts.toList ++ ")", 100⟩
  if let .reduced stepped ← reduceMatcher? e then return ← emit stepped
  let reduced ← withTransparency .reducible (whnf e)
  if reduced != e then return ← emit reduced
  throwError "unsupported affine expression {e}"

private structure Equation where
  params : Array Expr
  body : Expr

private def equations (decl type : Name) (compile : Name → Equation → MetaM String) :
    MetaM (List String) := do
  let .inductInfo ty ← getConstInfo type | failure
  let some eqs ← getEqnsFor? decl | throwError "missing defining equations for {decl}"
  let rows ← eqs.toList.mapM fun eq => do
    forallTelescope (← getConstInfo eq).type fun _ goal => do
      unless goal.isAppOfArity ``Eq 3 do throwError "unexpected defining proposition: {goal}"
      let args := goal.getAppArgs
      let call := args[1]!
      unless call.getAppFn.isConstOf decl do throwError "unexpected left side: {call}"
      let some ctor := call.getAppArgs.back!.getAppFn.constName? | throwError "expected explicit constructor: {call}"
      return (ctor, ← compile ctor ⟨call.getAppArgs, args[2]!⟩)
  let names := rows.map Prod.fst
  unless names.length == ty.ctors.length && names.Nodup && ty.ctors.all names.contains do
    throwError "incomplete constructor coverage for {decl}"
  return rows.map Prod.snd

private def mkNone (ty : Expr) : Expr := mkApp (mkConst ``Option.none [.zero]) ty
private def mkSome (ty val : Expr) : Expr := mkApp2 (mkConst ``Option.some [.zero]) ty val

private def product (tyA tyB a b : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero,.zero]) tyA tyB a b

private structure OptionInput where
  call : Expr
  type : Expr
  someValue : Expr
  binding : String

private def renderOptions (ctx : Context) (body : Expr) (inputs : List OptionInput)
    (scrutinee : String) : MetaM String := do
  let mut states : List (List String × Context) := [([], ctx)]
  for input in inputs do
    unless ← isDefEq (← inferType input.call)
        (mkApp (mkConst ``Option [.zero]) input.type) do
      throwError "unsupported optional input type: {input.call}"
    requireType input.someValue input.type
    states := states.flatMap fun (ps, state) =>
      [(ps ++ ["None"], {state with substitute := (input.call, mkNone input.type) :: state.substitute}),
       (ps ++ ["Some(" ++ input.binding ++ ")"], {state with substitute := (input.call,
          mkSome input.type input.someValue) :: state.substitute})]
  let rows ← states.mapM fun (ps, state) => do
    let rhs ← render state body
    let pat := if ps.length == 1 then ps.head! else "(" ++ String.intercalate ", " ps ++ ")"
    return (pat, rhs.code)
  let noneRows := rows.filter fun (_, rhs) => rhs == "None"
  let otherRows := rows.filter fun (_, rhs) => rhs != "None"
  return emitMatch scrutinee (otherRows ++ if noneRows.isEmpty then [] else [("_", "None")])

private def renderRatValue : MetaM Unit := do
  let code ← withBody ``ratValue ["q"] fun scope body => do return (← render {scope} body).code
  LeanVerus.emit "lra_rqc_philly" "" "lra_rat_value" "spec" (``ratValue).toString
    ("pub open spec fn lra_rat_value(q: (int, int)) -> real {\n    " ++ code ++ "\n}")

private def emitRecursive (name signature rustArg : String) (source : Name) (arms : List String) : IO Unit := do
  LeanVerus.emit "lra_rqc_philly" "" name "spec" source.toString
    ("pub open spec fn " ++ name ++ signature ++ "\n    decreases " ++ rustArg ++ ",\n{\n    match " ++ rustArg ++ " {\n" ++
      String.join (arms.map fun row => indent "        " (row ++ ",") ++ "\n") ++ "    }\n}")

private def extractPairType (poly : Expr) : Expr :=
  mkApp2 (mkConst ``Prod [.zero,.zero]) ratType poly

private def extractOptionRows (ctx : Context) (body poly left right : Expr) (scrutinee : String) :
    MetaM String := do
  let tuple := extractPairType poly
  withLocalDeclD `a ratType fun a => withLocalDeclD `lhs poly fun lhs =>
    withLocalDeclD `b ratType fun b => withLocalDeclD `rhs poly fun rhs => do
      let scope := [(a.fvarId!, "a"), (lhs.fvarId!, "lhs"), (b.fvarId!, "b"), (rhs.fvarId!, "rhs")]
      renderOptions {ctx with scope := ctx.scope ++ scope} body
        [⟨left, tuple, product ratType poly a lhs, "(a, lhs)"⟩,
         ⟨right, tuple, product ratType poly b rhs, "(b, rhs)"⟩] scrutinee

private def emitExtractPoly : MetaM Unit := do
  let src := ``CRV.extractLinearPoly
  let arms ← equations src ``RV.Poly fun ctor eq => do
    let par := eq.params
    unless par.size == 3 do throwError "unexpected polynomial extraction inputs"
    let w := par[0]!
    let target := par[1]!
    let input := par[2]!
    let fields := input.getAppArgs
    let poly := mkPoly w
    let ctx : Context := {target := some target, reuse := [(input, "p")]}
    if ctor == ``RV.Poly.const then
      return "LraPoly::Const(_) => " ++ (← render ctx eq.body).code
    else if ctor == ``RV.Poly.var then
      let ctx := {ctx with scope := [(fields[1]!.fvarId!, "v")]}
      return "LraPoly::Var(v) => " ++ (← render ctx eq.body).code
    else
      let some op := polyOp ctor | throwError "unknown source polynomial constructor: {ctor}"
      let call x := mkApp3 (mkConst src) w target x
      let compiled ← extractOptionRows ctx eq.body poly (call fields[1]!) (call fields[2]!)
        "(lra_extract_linear_poly(*l, target), lra_extract_linear_poly(*r, target))"
      return "LraPoly::" ++ op ++ "(l, r) => " ++ compiled
  emitRecursive "lra_extract_linear_poly" "(p: LraPoly, target: int) -> Option<(real, LraPoly)>" "p" src
    (arms ++ ["LraPoly::MalformedConst => None"])

private def emitExtractAtom : MetaM Unit := do
  let src := ``CRV.extractLinearTargetAtom
  let some source := (← getConstInfo src).value? | failure
  let body ← lambdaTelescope source fun xs body => do
    unless xs.size == 3 do throwError "unexpected linear atom argument count"
    let w := xs[0]!
    let target := xs[1]!
    let atom := xs[2]!
    let poly := mkPoly w
    withLocalDeclD `op cmpType fun op => withLocalDeclD `l poly fun l =>
      withLocalDeclD `r poly fun r => do
        let parts := mkApp2 (mkConst ``CRV.arithAtomParts) w atom
        let tuple := product cmpType (mkApp2 (mkConst ``Prod [.zero,.zero]) poly poly)
          op (product poly poly l r)
        -- atomParts_mkAtom proves this replacement for every comparison.
        let body := body.replace fun e => if e == parts then some tuple else none
        let .reduced body ← reduceMatcher? body
          | throwError "expected arithAtomParts tuple destructuring"
        let call x := mkApp3 (mkConst ``CRV.extractLinearPoly) w target x
        extractOptionRows {scope := [(op.fvarId!, "op")]} body poly (call l) (call r)
          "(lra_extract_linear_poly(lhs, target), lra_extract_linear_poly(rhs, target))"
  let decl := "pub open spec fn lra_extract_linear_atom(\n    op: CmpOp, lhs: LraPoly, rhs: LraPoly, target: int,\n) -> Option<LraLinearAtom>"
  LeanVerus.emit "lra_rqc_philly" "" "lra_extract_linear_atom" "spec" src.toString
    (decl ++ " {\n" ++ indent "    " body ++ "\n}")

private def emitCompileAffine : MetaM Unit := do
  let src := ``CRV.compileAffineExpr
  let arms ← equations src ``RV.Poly fun ctor eq => do
    let par := eq.params
    unless par.size == 2 do throwError "unexpected compileAffineExpr inputs"
    let w := par[0]!
    let input := par[1]!
    let fields := input.getAppArgs
    let aff := mkAffine w
    let ctx : Context := {}
    if ctor == ``RV.Poly.const || ctor == ``RV.Poly.var then
      let var := fields[1]!
      let pat := if ctor == ``RV.Poly.const then "LraPoly::Const(r)" else "LraPoly::Var(r)"
      return pat ++ " => " ++ (← render {ctx with scope := [(var.fvarId!, "r")]} eq.body).code
    else
      let some op := polyOp ctor | throwError "unknown source polynomial constructor: {ctor}"
      let call x := mkApp2 (mkConst src) w x
      let l := fields[1]!
      let r := fields[2]!
      if ctor == ``RV.Poly.mul then
        withLocalDeclD `c ratType fun c => withLocalDeclD `a aff fun a => do
          let lc := mkApp2 (mkConst ``CRV.polyConstant) w l
          let rc := mkApp2 (mkConst ``CRV.polyConstant) w r
          let scope := [(c.fvarId!, "c"), (a.fvarId!, "a")]
          let left ← renderOptions {ctx with scope, substitute := [(lc, mkSome ratType c)]}
            eq.body [⟨call r, aff, a, "a"⟩] "lra_compile_affine(*r)"
          let right ← renderOptions {ctx with scope, substitute := [(lc, mkNone ratType)]}
            eq.body [⟨rc, ratType, c, "c"⟩, ⟨call l, aff, a, "a"⟩]
            "(lra_poly_constant(*r), lra_compile_affine(*l))"
          return "LraPoly::Mul(l, r) => " ++ emitMatch "lra_poly_constant(*l)" [("Some(c)", left), ("None", right)]
      else
        withLocalDeclD `a aff fun a => withLocalDeclD `b aff fun b => do
          let scope := [(a.fvarId!, "a"), (b.fvarId!, "b")]
          let compiled ← renderOptions {ctx with scope} eq.body
            [⟨call l, aff, a, "a"⟩, ⟨call r, aff, b, "b"⟩]
            "(lra_compile_affine(*l), lra_compile_affine(*r))"
          return "LraPoly::" ++ op ++ "(l, r) => " ++ compiled
  emitRecursive "lra_compile_affine" "(p: LraPoly) -> Option<LraPoly>" "p" src
    (arms ++ ["LraPoly::MalformedConst => None"])

private structure FormulaConstructor where
  input : Name
  output : Name
  op : String
  children : Nat
  interval : Bool := false

private def formulaConstructors : List FormulaConstructor := [
  ⟨``CRV.CoreFormula.neg, ``CRV.QueryPlan.neg, "Neg", 1, false⟩,
  ⟨``CRV.CoreFormula.prev, ``CRV.QueryPlan.prev, "Prev", 1, true⟩,
  ⟨``CRV.CoreFormula.once, ``CRV.QueryPlan.once, "Once", 1, true⟩,
  ⟨``CRV.CoreFormula.next, ``CRV.QueryPlan.next, "Next", 1, true⟩,
  ⟨``CRV.CoreFormula.eventually, ``CRV.QueryPlan.eventually, "Eventually", 1, true⟩,
  ⟨``CRV.CoreFormula.exAdom, ``CRV.QueryPlan.adom, "ExAdom", 1, false⟩,
  ⟨``CRV.CoreFormula.exR, ``CRV.QueryPlan.project, "ExR", 1, false⟩,
  ⟨``CRV.CoreFormula.conj, ``CRV.QueryPlan.conj, "Conj", 2, false⟩,
  ⟨``CRV.CoreFormula.disj, ``CRV.QueryPlan.disj, "Disj", 2, false⟩,
  ⟨``CRV.CoreFormula.since, ``CRV.QueryPlan.since, "Since", 2, true⟩,
  ⟨``CRV.CoreFormula.until, ``CRV.QueryPlan.until, "Until", 2, true⟩]

private def FormulaConstructor.pattern (layout : FormulaConstructor) (intervalName := "_") : String :=
  let ty := if layout.children == 1 then "Unary" else "Binary"
  let i := if layout.interval then "(" ++ intervalName ++ ")" else ""
  let children := if layout.children == 1 then ", p)" else ", p, q)"
  "LraFormula::" ++ ty ++ "(Lra" ++ ty ++ "::" ++ layout.op ++ i ++ children

private partial def renderLinear (scope : Scope) (target raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if e.isConstOf ``Bool.true then return "true"
  if e.isConstOf ``Bool.false then return "false"
  let args := e.getAppArgs
  if e.isAppOfArity ``Bool.and 2 then
    return (← renderLinear scope target args[0]!) ++ " && " ++ (← renderLinear scope target args[1]!)
  if e.isAppOfArity ``CRV.isLinearTargetFormula 4 then
    let child := args[3]!.consumeMData
    unless child.isFVar do throwError "expected recursive formula child: {e}"
    let some r := scope.lookup child.fvarId! | throwError "unknown recursive formula child: {e}"
    let d := args[2]!
    let t ← if d == target then pure "target"
      else if d.isAppOfArity ``CRV.LraTargeting.lift 2 && d.getAppArgs[1]! == target then
        pure "lra_lift_target(target)"
      else if d.isAppOfArity ``CRV.LraTargeting.here 1 then pure "0"
      else throwError "unsupported target transformation: {d}"
    return "lra_formula_linear_at(*" ++ r ++ ", " ++ t ++ ")"
  if e.isAppOfArity ``Option.isSome 2 then
    let call := args[1]!
    unless call.isAppOfArity ``CRV.extractLinearTargetAtom 3 &&
        call.getAppArgs[1]! == target && call.getAppArgs[2]!.isFVar &&
        scope.lookup call.getAppArgs[2]!.fvarId! == some "atom" do
      throwError "expected linear atom extraction at current target: {call}"
    return "lra_extract_linear_atom(op, l, r, target).is_some()"
  throwError "unsupported linearity equation: {e}"

private def emitLinearity : MetaM Unit := do
  let src := ``CRV.isLinearTargetFormula
  let arms ← equations src ``CRV.CoreFormula fun ctor eq => do
    let par := eq.params
    unless par.size == 4 do throwError "unexpected linear formula arguments"
    let target := par[2]!
    let fields := par[3]!.getAppArgs
    if ctor == ``CRV.CoreFormula.atom then
      return "LraFormula::Atom(op, l, r) => " ++ (← renderLinear [(fields.back!.fvarId!, "atom")] target eq.body)
    else if ctor == ``CRV.CoreFormula.rel || ctor == ``CRV.CoreFormula.tp then
      let pat := if ctor == ``CRV.CoreFormula.rel then "LraFormula::Rel(_, _)" else "LraFormula::Tp(_)"
      return pat ++ " => " ++ (← renderLinear [] target eq.body)
    else
      let some layout := formulaConstructors.find? (·.input == ctor) | throwError "unknown linear formula constructor: {ctor}"
      let start := fields.size - layout.children
      let children := fields.extract start fields.size
      unless children.all Expr.isFVar do throwError "expected direct recursive children: {eq.body}"
      let names := if layout.children == 1 then ["p"] else ["p", "q"]
      let scope := (children.toList.map Expr.fvarId!).zip names
      return layout.pattern ++ " => " ++ (← renderLinear scope target eq.body)
  emitRecursive "lra_formula_linear_at" "(f: LraFormula, target: int) -> bool" "f" src arms
  let wrapper := ``CRV.hasLinearExRTargets
  let some model := (← getConstInfo wrapper).value? | failure
  lambdaTelescope model fun xs body => do
    unless xs.size == 3 && body.isAppOfArity src 4 && body.getAppArgs.back! == xs[2]! &&
        body.getAppArgs[2]!.isAppOfArity ``CRV.LraTargeting.none 1 do
      throwError "unexpected initial real target: {body}"
  LeanVerus.emit "lra_rqc_philly" "" "has_linear_ex_r_targets_spec" "spec" wrapper.toString
    "pub open spec fn has_linear_ex_r_targets_spec(f: CoreFormula) -> bool {\n    lra_formula_linear_at(lra_formula_view(f), -1)\n}"
  LeanVerus.emit "lra_rqc_philly" "" "has_linear_ex_r_targets" "exec" wrapper.toString
    "pub fn has_linear_ex_r_targets(f: &CoreFormula) -> (result: bool)\n    ensures\n        result == has_linear_ex_r_targets_spec(*f),"

theorem compileAffineAtom_mk {W : Type} (op : CRV.CmpOp) (l r : RV.Poly W) :
    CRV.compileAffineAtom (CRV.mkArithAtom op l r) = CRV.compileComparison op l r := by
  cases op <;> rfl

theorem compileComparison_options {W : Type} (op : CRV.CmpOp) (l r : RV.Poly W) :
    CRV.compileComparison op l r =
      match CRV.compileAffineExpr l, CRV.compileAffineExpr r with
      | some a, some b => some (.cmp op a b)
      | _, _ => none := by
  cases h₁ : CRV.compileAffineExpr l <;> cases h₂ : CRV.compileAffineExpr r <;>
    simp [CRV.compileComparison, h₁, h₂]

private def queryBody (sigma w : Expr) : Expr :=
  mkApp2 (mkConst ``CRV.QueryPlan) sigma w

private def queryCase (layout : FormulaConstructor) (fields : Array Expr) (ys : List Expr)
    (eqBody : Expr) (ctx : Context) : MetaM String := do
  let out ← withTransparency .all (whnf (rewritten ctx eqBody))
  if out.isAppOfArity ``Option.none 1 then return "None"
  unless out.isAppOfArity ``Option.some 2 do throwError "unexpected result of compiling query body: {out}"
  let value := out.getAppArgs[1]!
  unless value.getAppFn.isConstOf layout.output do
    throwError "unexpected output query constructor: {value}"
  let args := value.getAppArgs
  let children := args.extract (args.size - layout.children) args.size
  unless children.toList == ys do throwError "query compiler changes order of recursive children: {value}"
  if layout.interval then
    unless args[args.size-layout.children-1]! == fields[fields.size-layout.children-1]! do
      throwError "query compiler changes interval: {value}"
  let ns := if layout.children == 1 then ["a"] else ["a", "b"]
  return "Some(LraFormula::" ++ (if layout.children == 1 then "Unary" else "Binary") ++
    "(op, " ++ String.intercalate ", " (ns.map fun n => "Box::new(" ++ n ++ ")") ++ "))"

private def emitCompileBody : MetaM Unit := do
  let src := ``CRV.compileBody
  let arms ← equations src ``CRV.CoreFormula fun ctor eq => do
    let par := eq.params
    unless par.size == 3 do throwError "unexpected compileBody arguments"
    let sigma := par[0]!
    let input := par[2]!
    let fields := input.getAppArgs
    if ctor == ``CRV.CoreFormula.atom then
      let a := fields.back!
      let ty ← inferType a
      unless ty.isAppOfArity ``RV.ArithAtom 1 do throwError "expected original arithmetic atom: {a}"
      let w := ty.getAppArgs[0]!
      withLocalDeclD `op cmpType fun op => withLocalDeclD `a (mkAffine w) fun lhs =>
        withLocalDeclD `b (mkAffine w) fun rhs => do
          let affine := mkApp4 (mkConst ``CRV.ConstAffineAtom.cmp) w op lhs rhs
          let compile := mkApp2 (mkConst ``CRV.compileAffineAtom) w a
          let t := mkApp (mkConst ``CRV.ConstAffineAtom) w
          let eval source := withTransparency .all (whnf (eq.body.replace fun e => if e == compile then some source else none))
          let ok ← eval (mkSome t affine)
          let failResult ← eval (mkNone t)
          unless ok.isAppOfArity ``Option.some 2 && failResult.isAppOfArity ``Option.none 1 &&
              ok.getAppArgs[1]!.isAppOfArity ``CRV.QueryPlan.atom 3 &&
              ok.getAppArgs[1]!.getAppArgs.back! == affine do
            throwError "unexpected query atom injection: {eq.body}"
          -- compileAffineAtom_mk reduces this adapter to the two affine
          -- polynomial option calls in the Lean compileComparison definition.
          return "LraFormula::Atom(op, l, r) => " ++ emitMatch "(lra_compile_affine(l), lra_compile_affine(r))"
            [("(Some(a), Some(b))", "Some(LraFormula::Atom(op, a, b))"), ("_", "None")]
    else if ctor == ``CRV.CoreFormula.rel then
      let r := fields[fields.size-2]!
      let args := fields.back!
      let argType ← inferType args
      forallTelescope argType fun xs rt => do
        unless xs.size == 1 do throwError "expected finite list of relation terms: {args}"
        let idx ← inferType xs[0]!
        let .forallE name _ _ _ := argType | throwError "expected relation index"
        withLocalDeclD name idx fun k => do
          -- The LRA constructor is expected to lift relation arguments to
          -- affine variable expressions. Check this through the output type.
          let output := eq.body.getAppArgs
          unless eq.body.isAppOfArity ``Option.some 2 && output[1]!.isAppOfArity ``CRV.QueryPlan.rel 4 do
            throwError "unexpected compiled relation: {eq.body}"
          let actual := output[1]!.getAppArgs
          let expected := mkApp2 (mkConst ``CRV.ConstAffineExpr.var) rt (mkApp args k)
          unless actual[2]! == r && (← isDefEq (mkApp actual[3]! k) expected) do
            throwError "query compiler changes the relation arguments: {eq.body}"
          return "LraFormula::Rel(_, _) => Some(f)"
    else if ctor == ``CRV.CoreFormula.tp then
      unless eq.body.isAppOfArity ``Option.some 2 && eq.body.getAppArgs[1]!.isAppOfArity ``CRV.QueryPlan.tp 3 &&
          eq.body.getAppArgs[1]!.getAppArgs.back! == fields.back! do
        throwError "query compiler changes the timepoint variable: {eq.body}"
      return "LraFormula::Tp(_) => Some(f)"
    else
      let some layout := formulaConstructors.find? (·.input == ctor) | throwError "unknown formula constructor {ctor}"
      let p := fields[fields.size-layout.children]!
      let q := fields.back!
      let pType ← inferType p
      let qType ← inferType q
      let wP := pType.getAppArgs[1]!
      let wQ := qType.getAppArgs[1]!
      let qp := queryBody sigma wP
      let qq := queryBody sigma wQ
      let pCall := mkApp3 (mkConst src) sigma wP p
      let qCall := mkApp3 (mkConst src) sigma wQ q
      let pat := "op @ " ++ (if layout.children == 1 then "LraUnary::" else "LraBinary::") ++ layout.op ++
        (if layout.interval then "(_)" else "")
      let ctorPat := "LraFormula::" ++ (if layout.children == 1 then "Unary" else "Binary") ++ "(" ++ pat ++
        (if layout.children == 1 then ", p)" else ", p, q)")
      withLocalDeclD `a qp fun a => withLocalDeclD `b qq fun b => do
        if layout.children == 1 then
          let yes ← queryCase layout fields [a] eq.body {substitute := [(pCall, mkSome qp a)]}
          let no ← queryCase layout fields [] eq.body {substitute := [(pCall, mkNone qp)]}
          return ctorPat ++ " => " ++ emitMatch "lra_compile_body(*p)" [("Some(a)", yes), ("None", no)]
        else
          let mut rows : List (String × String) := []
          for (pPat, pVal) in [("None", mkNone qp), ("Some(a)", mkSome qp a)] do
            for (qPat, qVal) in [("None", mkNone qq), ("Some(b)", mkSome qq b)] do
              let result ← queryCase layout fields [a, b] eq.body {substitute := [(pCall, pVal), (qCall, qVal)]}
              rows := rows ++ [("(" ++ pPat ++ ", " ++ qPat ++ ")", result)]
          return ctorPat ++ " => " ++ emitMatch "(lra_compile_body(*p), lra_compile_body(*q))"
            (rows.filter (·.2 != "None") ++ [("_", "None")])
  emitRecursive "lra_compile_body" "(f: LraFormula) -> Option<LraFormula>" "f" src arms

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ratValue_eq, ``absentTarget_index, ``hereTarget_index, ``atomParts_mkAtom,
      ``compileAffineAtom_mk, ``compileComparison_options, ``CRV.eval_extractLinearTarget_iff, ``CRV.compileAffineExpr_sound,
      ``CRV.compileBody_sound] do
    let assumps := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless assumps.isEmpty do throwError "unexpected axioms in {decl}: {assumps}"
  renderRatValue
  emitExtractPoly
  emitExtractAtom
  emitLinearity
  emitCompileAffine
  emitCompileBody
  LeanVerus.emit "lra_rqc_philly" "" "compile_lra_leaf" "exec" (``CRV.compileBody_sound).toString
    "pub(crate) fn compile_lra_leaf(f: &CoreFormula) -> (out: Option<QueryPlan>)
    requires
        *f is Tp || *f is Rel || *f is Atom,
        core_formula_all_wf_spec(*f),
    ensures
        match out {
            Some(q) => (forall|t: IndexedTrace, i: int, e: Seq<real>, lo: int, hi: int|
                #[trigger] crate::compiler::lra_eval_tree(lra_affine_eval_tree(q), t, i, e, lo, hi)
                    == crate::compiler::lra_eval_tree(crate::compiler::lra_formula_eval_tree(lra_formula_view(*f)), t, i, e, lo, hi))
                && (forall|d: nat, cap: nat|
                    #[trigger] lra_eval_tree_need(lra_affine_eval_tree(q), d, cap)
                        == lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(lra_formula_view(*f)), d, cap)),
            None => lra_compile_body(lra_formula_view(*f)).is_none(),
        },"

end LeanVerus.LraAffine
