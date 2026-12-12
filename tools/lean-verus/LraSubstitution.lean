import Emit
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.LraSubstitution

private def optionIndex {α : Type} (index : α → Int) : Option α → Int
  | none => 0
  | some a => index a + 1

def liftIndex (target : Int) : Int :=
  if target < 0 then target else target + 1

/-- An absent target is represented by a negative index. Real indices are
nonnegative, so extending the binder cannot make an absent target present. -/
theorem liftIndex_refines {α : Type} (index : α → Int) (target : Int)
    (test : CRV.LraTargeting α) (nonneg : ∀ a, 0 ≤ index a)
    (hTest : ∀ a, test.test a = decide (index a = target)) (a : Option α) :
    test.lift.test a = decide (optionIndex index a = liftIndex target) := by
  by_cases hn : target < 0
  · cases a with
    | none => simp [CRV.LraTargeting.lift, liftIndex, optionIndex, hn, show 0 ≠ target by omega]
    | some a =>
      have h := nonneg a
      simp [CRV.LraTargeting.lift, liftIndex, optionIndex, hTest, hn,
        show index a ≠ target by omega, show index a + 1 ≠ target by omega]
  · cases a with
    | none => simp [CRV.LraTargeting.lift, liftIndex, optionIndex, hn, show 0 ≠ target + 1 by omega]
    | some a => simp [CRV.LraTargeting.lift, liftIndex, optionIndex, hTest, hn]

private abbrev Scope := List (FVarId × String)

private def lookup (scope : Scope) (raw : Expr) : MetaM String := do
  let .fvar id := raw.consumeMData | throwError "expected symbolic variable, found {raw}"
  let some name := scope.lookup id | throwError "unbound variable {raw}"
  return name

private def intZero : Int := 0
private def intOne : Int := 1

private partial def intTerm (scope : Scope) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if e.isFVar then return ← lookup scope e
  if ← isDefEq e (mkConst ``intZero) then return "0"
  if ← isDefEq e (mkConst ``intOne) then return "1"
  let args := e.getAppArgs
  if e.isAppOfArity ``LT.lt 4 && args[0]!.isConstOf ``Int then
    unless ← isDefEq e (← mkAppM ``LT.lt #[args[2]!, args[3]!]) do
      throwError "unexpected integer ordering instance {e}"
    return s!"{← intTerm scope args[2]!} < {← intTerm scope args[3]!}"
  if e.isAppOfArity ``HAdd.hAdd 6 && args[0]!.isConstOf ``Int then
    unless ← isDefEq e (← mkAppM ``HAdd.hAdd #[args[4]!, args[5]!]) do
      throwError "unexpected integer addition instance {e}"
    return s!"{← intTerm scope args[4]!} + {← intTerm scope args[5]!}"
  if e.isAppOfArity ``ite 5 && args[0]!.isConstOf ``Int then
    let condition ← intTerm scope args[1]!
    let yes ← intTerm scope args[3]!
    let no ← intTerm scope args[4]!
    return "if " ++ condition ++ " { " ++ yes ++ " } else { " ++ no ++ " }"
  throwError "unsupported integer representation expression {e}"

private def emitLift : MetaM Unit := do
  let source := ``liftIndex
  let some value := (← getConstInfo source).value? | throwError "missing body for {source}"
  let body ← lambdaTelescope value fun xs expr => do
    unless xs.size == 1 && (← inferType xs[0]!).isConstOf ``Int do
      throwError "unexpected target representation"
    intTerm [(xs[0]!.fvarId!, "target")] expr
  LeanVerus.emit "lra_rqc_philly" "" "lra_lift_target" "spec" source.toString
    ("pub open spec fn lra_lift_target(target: int) -> int {\n    " ++ body ++ "\n}")

private def polyConstructors : List (Name × String × List String) :=
  [(``RV.Poly.const, "Const", ["_"]), (``RV.Poly.var, "Var", ["v"]),
   (``RV.Poly.add, "Add", ["l", "r"]), (``RV.Poly.sub, "Sub", ["l", "r"]),
   (``RV.Poly.mul, "Mul", ["l", "r"])]

private inductive Operation where
  | noTarget | rename
  deriving BEq

private def Operation.leanName : Operation → Name
  | .noTarget => ``CRV.lraPolyNoTarget
  | .rename => ``RV.Poly.rename

private def Operation.rustName : Operation → String
  | .noTarget => "lra_poly_no_target"
  | .rename => "lra_rename_poly"

private def Operation.arity : Operation → Nat
  | .noTarget => 3
  | .rename => 4

private def Operation.aux : Operation → String
  | .noTarget => "target"
  | .rename => "rename"

private def Operation.signature (op : Operation) : String :=
  let decl := match op with
    | .noTarget => "(p: LraPoly, target: int) -> bool"
    | .rename => "(p: LraPoly, rename: spec_fn(int) -> int) -> LraPoly"
  "pub open spec fn " ++ op.rustName ++ decl

private partial def polyTerm (op : Operation) (scope : Scope) (input : Expr) (e : Expr) :
    MetaM String := do
  let e := e.consumeMData
  let render := polyTerm op scope input
  if op == .rename && e.isAppOfArity ``RV.Poly.const 2 && input.isAppOfArity ``RV.Poly.const 2 then
    if ← isDefEq e.getAppArgs[1]! input.getAppArgs[1]! then return "p"
  if e.isFVar then return ← lookup scope e
  let args := e.getAppArgs
  if e.isAppOfArity op.leanName op.arity then
    let child ← lookup scope args.back!
    unless child == "l" || child == "r" do throwError "non-structural recursion {e}"
    let aux ← lookup scope args[args.size - 2]!
    unless aux == op.aux do throwError "recursive auxiliary input changed: {e}"
    return s!"{op.rustName}(*{child}, {aux})"
  if op == .noTarget then
    if e.isConstOf ``Bool.true then return "true"
    if e.isAppOfArity ``Bool.and 2 then
      return s!"{← render args[0]!} && {← render args[1]!}"
    if e.isAppOfArity ``Bool.not 1 && args[0]!.isAppOfArity ``CRV.LraTargeting.test 3 then
      let test := args[0]!.getAppArgs
      return s!"{← lookup scope test[2]!} != {← lookup scope test[1]!}"
  if op == .rename then
    if e.getAppFn.isFVar && args.size == 1 then
      return s!"{← lookup scope e.getAppFn}({← render args[0]!})"
    let some ctor := e.getAppFn.constName? | throwError "unsupported polynomial expression {e}"
    let some (name, names) := polyConstructors.lookup ctor
      | throwError "unsupported polynomial construction {e}"
    unless args.size == names.length + 1 do throwError "unexpected constructor arguments {e}"
    if name == "Var" then return s!"LraPoly::Var({← render args[1]!})"
    if names.length == 2 then
      let left ← render args[1]!
      let right ← render args[2]!
      return s!"LraPoly::{name}(Box::new({left}), Box::new({right}))"
  throwError "unsupported polynomial expression {e}"

private def polyEquation (op : Operation) (eqn : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "expected polynomial equation {goal}"
    let lhs := goal.getAppArgs[1]!
    let args := lhs.getAppArgs
    unless lhs.isAppOfArity op.leanName op.arity do throwError "unrelated polynomial equation {goal}"
    let .fvar aux := args[args.size - 2]! | throwError "expected symbolic renaming or targeting"
    let input := args.back!
    let some ctor := input.getAppFn.constName? | throwError "expected polynomial pattern {input}"
    let some (rustName, names) := polyConstructors.lookup ctor
      | throwError "unsupported polynomial pattern {input}"
    let fields := input.getAppArgs
    unless fields.size == names.length + 1 do throwError "unexpected polynomial constructor arity"
    let mut scope : Scope := [(aux, op.aux)]
    for field in fields.extract 1 fields.size, name in names do
      let .fvar id := field | throwError "non-variable polynomial constructor field {field}"
      if name != "_" then scope := (id, name) :: scope
    let body ← polyTerm op scope input goal.getAppArgs[2]!
    let pattern := s!"LraPoly::{rustName}({String.intercalate ", " names})"
    return (ctor, pattern, body)

private def emitPoly (op : Operation) : MetaM Unit := do
  let source := op.leanName
  let some eqns ← getEqnsFor? source | throwError "missing polynomial equations for {source}"
  let entries ← eqns.toList.mapM (polyEquation op)
  let .inductInfo poly ← getConstInfo ``RV.Poly | throwError "expected polynomial type"
  let constructors := entries.map (fun (n, _, _) => n)
  unless constructors.Nodup && constructors.length == poly.ctors.length &&
      poly.ctors.all constructors.contains do
    throwError "incomplete polynomial mapping"
  -- MalformedConst is a Rust representation case with no Lean payload.
  let extra := if op == .rename then "p" else "true"
  let arms := (entries ++ [(Name.anonymous, "LraPoly::MalformedConst", extra)]).map
    (fun (_, pattern, result) => "        " ++ pattern ++ " => " ++ result ++ ",")
  let code := op.signature ++ "\n    decreases p,\n{\n    match p {\n" ++
    String.intercalate "\n" arms ++ "\n    }\n}"
  LeanVerus.emit "lra_rqc_philly" "" op.rustName "spec" source.toString code

private def safeArity (e : Expr) (op : Name) (args : Nat) : MetaM (Array Expr) := do
  unless e.isAppOfArity op args do throwError "unsupported disjunction fragment {e}"
  return e.getAppArgs

private def emitDisjunction : MetaM Unit := do
  let source := ``CRV.lraDisjoinCore
  let some value := (← getConstInfo source).value? | throwError "missing body for {source}"
  let body ← lambdaTelescope value fun xs expr => do
    let args ← safeArity expr ``List.foldr 5
    unless xs.size == 3 && args[4]! == xs[2]! &&
        args[2]!.isAppOfArity ``CRV.CoreFormula.disj 2 &&
        args[3]!.isAppOfArity ``CRV.lraCoreFalsum 2 do
      throwError "unsupported disjunction fold {expr}"
    return "if candidates.len() == 0 {\n        lra_truth_formula(false)\n" ++
      "    } else {\n        LraFormula::Binary(\n            LraBinary::Disj,\n" ++
      "            Box::new(candidates[0]),\n" ++
      "            Box::new(lra_disjoin(candidates.drop_first())),\n        )\n    }"
  LeanVerus.emit "lra_rqc_philly" "" "lra_disjoin" "spec" source.toString
    ("pub open spec fn lra_disjoin(candidates: Seq<LraFormula>) -> LraFormula\n" ++
     "    decreases candidates.len(),\n{\n    " ++ body ++ "\n}")

/-! ## Unit-atom virtual substitution -/

def substUnit {σ : RV.Vocabulary} {U : Type} (op : CRV.CmpOp)
    (point : CRV.LraVirtualPt U) (t : RV.Poly U) : CRV.CoreFormula σ U :=
  match point with
  | .negInf => CRV.lraVSubstNegInfAtom op
  | .exact tStar => .atom (CRV.mkArithAtom op tStar t)
  | .after tStar => CRV.lraVSubstAfterAtom op tStar t

theorem substUnit_eq {σ : RV.Vocabulary} {W U : Type} (E : CRV.LraErasure W U)
    (point : CRV.LraVirtualPt U) (atom : RV.ArithAtom W) (op : CRV.CmpOp) (t : RV.Poly W)
    (linear : CRV.extractLinearTargetAtom E.target atom = some (.unit op t))
    (erased : CRV.lraPolyNoTarget E.target t = true) :
    CRV.substLraVirtualPt E point (.atom atom : CRV.CoreFormula σ W) =
      substUnit op point (E.projectPoly t erased) := by
  cases point <;> simp [CRV.substLraVirtualPt, linear, erased, substUnit]

private def Ambient (α : Type) : Nat → Type
  | 0 => α
  | n + 1 => Option (Ambient α n)

private def inAmbient {α : Type} : (n : Nat) → α → Ambient α n
  | 0, v => v
  | n + 1, v => some (inAmbient n v)

private def ambientIndex {α : Type} (encode : α → Int) : (n : Nat) → Ambient α n → Int
  | 0, a => encode a
  | _ + 1, none => 0
  | n + 1, some a => ambientIndex encode n a + 1

/-- Adjoining the local binders outside an existing point increments the
de Bruijn references already present in its boundary polynomial. -/
theorem pointIndex_lift {α : Type} (encode : α → Int) (n : Nat) (a : α) :
    ambientIndex encode n (inAmbient n a) = encode a + n := by
  induction n with
  | zero => simp [ambientIndex, inAmbient]
  | succ n ih => simp [ambientIndex, inAmbient, ih, add_assoc]

private def atomOps : List (Name × Name × String) :=
  [(``RV.ArithAtom.eq, ``CRV.CmpOp.eq, "Eq"), (``RV.ArithAtom.ne, ``CRV.CmpOp.ne, "Ne"),
   (``RV.ArithAtom.lt, ``CRV.CmpOp.lt, "Lt"), (``RV.ArithAtom.le, ``CRV.CmpOp.le, "Le"),
   (``RV.ArithAtom.gt, ``CRV.CmpOp.gt, "Gt"), (``RV.ArithAtom.ge, ``CRV.CmpOp.ge, "Ge")]

private def checkConstructorList (src : Name) (names : List Name) : MetaM Unit := do
  let .inductInfo decl ← getConstInfo src | throwError "expected inductive type {src}"
  unless names.length == decl.ctors.length && names.Nodup && decl.ctors.all names.contains do
    throwError "incomplete constructor map for {src}"

private def evalClosedComparison (op : CRV.CmpOp) (x y : ℚ) : Bool := decide (op.eval x y)

private def unitAtom (scope : Scope) (raw : Expr) : MetaM String := do
  let expr ← withTransparency .all (whnf raw)
  let args ← safeArity expr ``CRV.CoreFormula.atom 3
  let atom ← withTransparency .all (whnf args[2]!)
  let some head := atom.getAppFn.constName? | throwError "unsupported virtual point atom {atom}"
  let some (_, op, rustOp) := atomOps.find? (fun (n, _, _) => head == n)
    | throwError "unmapped virtual point comparison {head}"
  let args ← safeArity atom head 3
  let a := args[1]!
  let b := args[2]!
  if a.isAppOfArity ``RV.Poly.const 2 && b.isAppOfArity ``RV.Poly.const 2 then
    let pred := mkApp3 (mkConst ``evalClosedComparison) (mkConst op) a.getAppArgs[1]! b.getAppArgs[1]!
    let value ← withTransparency .all (whnf pred)
    if value.isConstOf ``Bool.true then return "lra_truth_formula(true)"
    if value.isConstOf ``Bool.false then return "lra_truth_formula(false)"
    throwError "closed virtual point comparison did not reduce: {value}"
  return s!"LraFormula::Atom(CmpOp::{rustOp}, {← lookup scope a}, {← lookup scope b})"

private def emitUnit : MetaM Unit := do
  checkConstructorList ``CRV.CmpOp (atomOps.map fun (_, n, _) => n)
  checkConstructorList ``RV.ArithAtom (atomOps.map Prod.fst)
  let points := [(``CRV.LraVirtualPt.negInf, "NegInf", false),
    (``CRV.LraVirtualPt.exact, "Exact", true), (``CRV.LraVirtualPt.after, "After", true)]
  checkConstructorList ``CRV.LraVirtualPt (points.map Prod.fst)
  let ty := mkConst ``Bool
  let poly := mkApp (mkConst ``RV.Poly) ty
  let cases ← withLocalDeclD `σ (mkConst ``RV.Vocabulary) fun sigma =>
    withLocalDeclD `lifted poly fun lifted => withLocalDeclD `bound poly fun bound => do
      let scope := [(bound.fvarId!, "bound"), (lifted.fvarId!, "lifted")]
      points.mapM fun (point, tag, usesPoly) => do
        let actual := mkAppN (mkConst point) (if usesPoly then #[ty, lifted] else #[ty])
        let rows ← atomOps.mapM fun (_, op, rustName) => do
          let e := mkAppN (mkConst ``substUnit) #[sigma, ty, mkConst op, actual, bound]
          return (rustName, ← unitAtom scope e)
        let patterns := (rows.map Prod.snd).eraseDups
        let arms := patterns.map fun term =>
          let keys := rows.filterMap fun (op, code) => if code == term then some ("CmpOp::" ++ op) else none
          "                " ++ String.intercalate " | " keys ++ " => " ++ term ++ ","
        let binding := if usesPoly then "(t_star)" else ""
        let shift := if usesPoly then ["            let lifted = lra_rename_poly(t_star, |v: int| v + depth);"] else []
        return ["        LraVirtualPoint::" ++ tag ++ binding ++ " => {"] ++
          shift ++ ["            match op {"] ++ arms ++ ["            }", "        },"]
  let header := ["pub open spec fn lra_subst_unit(",
    "    op: CmpOp, point: LraVirtualPoint, bound: LraPoly, depth: int,",
    ") -> LraFormula {", "    match point {"]
  let code := String.intercalate "\n" (header ++ cases.flatten ++ ["    }", "}"])
  LeanVerus.emit "lra_rqc_philly" "" "lra_subst_unit" "spec" (``substUnit).toString code

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``liftIndex_refines, ``CRV.lraPolyNoTarget, ``RV.Poly.rename, ``CRV.lraDisjoinCore,
      ``substUnit_eq, ``pointIndex_lift] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "unexpected axioms in {decl}: {unexpected}"
  emitLift
  emitPoly .noTarget
  emitPoly .rename
  emitDisjunction
  emitUnit

end LeanVerus.LraSubstitution
