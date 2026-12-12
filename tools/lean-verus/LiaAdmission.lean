import Emit
import CrvBlock5.LiaCompiler

/-! Rust's finite-shape and machine allocation policy has no analogue in
LiaExecutableQuery.Sat. The two policy arguments are instantiated with the
concrete private Verus definitions affine_summary and matrix_fits. -/
namespace LeanVerus.LiaAdmission
open Lean Meta CRV

def accepts {σ : RV.Vocabulary}
    (affine : ∀ {V : Type}, LiaQueryPlan σ V → Prop)
    (matrix : ∀ {V : Type}, ParametricLiaMatrix V → Prop) :
    {V : Type} → LiaExecutableQuery σ V → Prop
  | _, .affine p => affine p
  | _, .parametric m => matrix m
  | _, .neg p | _, .adom p => accepts affine matrix p
  | _, .conj p q | _, .disj p q => accepts affine matrix p ∧ accepts affine matrix q
  | _, .prev i p | _, .next i p | _, .once i p | _, .eventually i p =>
      i.WellFormed ∧ accepts affine matrix p
  | _, .since i p q | _, .until i p q =>
      i.WellFormed ∧ accepts affine matrix p ∧ accepts affine matrix q

/-- Discharging a stricter policy implies the structurally necessary checks
on every child, including those under a domain binder. -/
theorem accepts_mono {σ : RV.Vocabulary}
    {a b : ∀ {V : Type}, LiaQueryPlan σ V → Prop}
    {c d : ∀ {V : Type}, ParametricLiaMatrix V → Prop}
    (ha : ∀ {V : Type} (x : LiaQueryPlan σ V), a x → b x)
    (hc : ∀ {V : Type} (x : ParametricLiaMatrix V), c x → d x)
    {V : Type} (q : LiaExecutableQuery σ V) :
    accepts a c q → accepts b d q := by
  induction q <;> simp only [accepts] <;> first | apply ha | apply hc | tauto

def admissionResult {σ : RV.Vocabulary}
    (affine : ∀ {V : Type}, LiaQueryPlan σ V → Prop)
    (matrix : ∀ {V : Type}, ParametricLiaMatrix V → Prop)
    {V : Type} (q : LiaExecutableQuery σ V) (answer : Bool) : Prop :=
  answer = true ↔ accepts affine matrix q

def matrixAdmissionResult {σ : RV.Vocabulary}
    (affine : ∀ {V : Type}, LiaQueryPlan σ V → Prop)
    (matrix : ∀ {V : Type}, ParametricLiaMatrix V → Prop)
    {V : Type} (m : ParametricLiaMatrix V) (answer : Bool) : Prop :=
  admissionResult affine matrix (.parametric m) answer

private partial def render (affine matrix : Expr) (fields : List (Expr × String))
    (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  let xs := e.getAppArgs
  if e.isAppOfArity ``And 2 then
    return (← render affine matrix fields xs[0]!) ++ " && " ++ (← render affine matrix fields xs[1]!)
  let some arg := xs.back? | throwError "expected query operand {e}"
  let some (_, name) := fields.find? (fun p => p.1 == arg) | throwError "unexpected query field {arg}"
  if e.isAppOfArity ``accepts 5 then
    unless (← isDefEq xs[1]! affine) && (← isDefEq xs[2]! matrix) do throwError "admission policy changed"
    return "lia_query_wf_spec(*" ++ name ++ ")"
  if e.isAppOfArity ``RV.Interval.WellFormed 1 then return name ++ ".well_formed_spec()"
  if e.getAppFn == affine && xs.size == 2 then return "affine_summary(" ++ name ++ ", Seq::empty()).ok"
  if e.getAppFn == matrix && xs.size == 2 then return "matrix_fits(" ++ name ++ ")"
  throwError "unknown admission expression {e}"

private def arm (eqn : Name) : MetaM (Name × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ eq => do
    let some (_, lhs, rhs) := eq.eq? | throwError "expected a query equation"
    unless lhs.isAppOfArity ``accepts 5 do throwError "unexpected equation {lhs}"
    let args := lhs.getAppArgs
    let scrutinee := args[4]!
    let some ctor := scrutinee.getAppFn.constName? | throwError "expected a constructor"
    let fields := (scrutinee.getAppArgs.toList.drop 2)
    let names ← match ctor.getString! with
      | "affine" | "neg" | "adom" => pure ["p"]
      | "parametric" => pure ["m"]
      | "conj" | "disj" => pure ["p", "r"]
      | "prev" | "once" | "next" | "eventually" => pure ["iv", "p"]
      | "since" | "until" => pure ["iv", "p", "r"]
      | _ => throwError "unknown LiaExecutableQuery constructor {ctor}"
    unless fields.length == names.length do throwError "incorrect constructor arity {ctor}"
    let expr ← render args[1]! args[2]! (fields.zip names) rhs
    let head := "        LiaExecutableQuery::" ++ ctor.getString!.capitalize ++
      "(" ++ String.intercalate ", " names ++ ") =>"
    let sep := if head.length + expr.length > 110 then "\n            " else " "
    return (ctor, head ++ sep ++ expr ++ ",")

run_meta do
  for ax in ← collectAxioms ``accepts_mono do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  let some eqns ← getEqnsFor? ``accepts | throwError "no admission equations"
  let branches ← eqns.toList.mapM arm
  let .inductInfo decl ← getConstInfo ``LiaExecutableQuery | throwError "expected query type"
  let names := branches.map Prod.fst
  unless names.length == decl.ctors.length && names.Nodup && decl.ctors.all names.contains do
    throwError "incomplete admission model"
  let code := "pub closed spec fn lia_query_wf_spec(q: LiaExecutableQuery) -> bool\n" ++
    "    decreases q,\n{\n    match q {\n" ++ String.intercalate "\n" (branches.map Prod.snd) ++ "\n    }\n}"
  LeanVerus.emit "lia_compiler" "" "lia_query_wf_spec" "spec" (``accepts).toString code
  let .defnInfo result ← getConstInfo ``admissionResult
    | throwError "expected the admission result definition"
  lambdaTelescope result.value fun xs rhs => do
    unless xs.size == 6 && rhs.isAppOfArity ``Iff 2 do
      throwError "unexpected admission result: {rhs}"
    let aa := rhs.getAppArgs
    let eq ← mkEq xs[5]! (mkConst ``Bool.true)
    let declaration := mkAppN (mkConst ``accepts) (xs.extract 0 5)
    unless (← isDefEq aa[0]! eq) && aa[1]!.isAppOfArity ``accepts 5 &&
        (← isDefEq aa[1]! declaration) do
      throwError "admission result must reflect the checked recursive predicate: {rhs}"
    -- The ABI is read-only. The abstract affine and matrix policies retain their
    -- existing trust boundary and are not represented as checked implementations.
    LeanVerus.emit "lia_compiler" "" "lia_query_is_wf" "exec" result.name.toString
      "pub fn lia_query_is_wf(q: &LiaExecutableQuery) -> (b: bool)\n    ensures\n        b == lia_query_wf_spec(*q),"

  let .defnInfo matrixResult ← getConstInfo ``matrixAdmissionResult
    | throwError "expected the matrix admission result"
  lambdaTelescope matrixResult.value fun xs rhs => do
    unless xs.size == 6 do throwError "unexpected matrix admission parameters"
    let query := mkAppN (mkConst ``LiaExecutableQuery.parametric) #[xs[0]!, xs[3]!, xs[4]!]
    let expected := mkAppN (mkConst ``admissionResult) ((xs.extract 0 4).push query |>.push xs[5]!)
    unless ← isDefEq rhs expected do
      throwError "matrix admission must specialize the query predicate: {rhs}"
    LeanVerus.emit "lia_compiler" "ParametricLiaMatrix" "is_wf" "exec" matrixResult.name.toString
      ("pub fn is_wf(&self) -> (ok: bool)\n    ensures\n" ++
       "        ok == lia_query_wf_spec(LiaExecutableQuery::Parametric(*self)),")


end LeanVerus.LiaAdmission
