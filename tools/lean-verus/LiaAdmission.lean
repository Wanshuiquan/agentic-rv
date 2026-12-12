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

end LeanVerus.LiaAdmission
