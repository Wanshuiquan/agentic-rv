import Emit
import NumericLower

namespace LeanVerus.Rational

open Lean Meta Elab Command
open LeanVerus.Numeric

/-- Valid fractions use cross-product order. Nonpositive denominators sort
before positive ones. Two invalid fractions compare by denominator and then
numerator, so the order remains defined even for unvalidated raw values. -/
def rat_cmp_keys (a b : Pair) : Pair :=
  if rat_wf a ∧ rat_wf b then
    (a.1 * b.2, b.1 * a.2)
  else if rat_wf a ∨ rat_wf b ∨ a.2 ≠ b.2 then
    (a.2, b.2)
  else
    (a.1, b.1)

def compareRat (a b : Pair) : Ordering → Prop
  | .lt => (rat_cmp_keys a b).1 < (rat_cmp_keys a b).2
  | .eq => (rat_cmp_keys a b).1 = (rat_cmp_keys a b).2
  | .gt => (rat_cmp_keys a b).1 > (rat_cmp_keys a b).2

theorem compareRat_valid (a b : Pair) (ha : rat_wf a) (hb : rat_wf b) :
    (compareRat a b .lt ↔ value a < value b) ∧
    (compareRat a b .eq ↔ value a = value b) ∧
    (compareRat a b .gt ↔ value a > value b) := by
  simp only [compareRat, rat_cmp_keys, ha, hb, and_self, ite_true]
  exact ⟨rat_lt_iff ha hb, rat_eq_iff ha hb, rat_lt_iff hb ha⟩

theorem compareRat_invalid_first (a b : Pair) (ha : ¬ rat_wf a) (hb : rat_wf b) :
    compareRat a b .lt := by
  simpa [compareRat, rat_cmp_keys, ha, hb] using
    (lt_of_le_of_lt (Int.le_of_not_gt ha) hb : a.2 < b.2)

theorem compareRat_both_invalid (a b : Pair) (ha : ¬ rat_wf a) (hb : ¬ rat_wf b) :
    compareRat a b .lt ↔ a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1) := by
  by_cases he : a.2 = b.2
  · simp [compareRat, rat_cmp_keys, ha, hb, he]
  · have hnot : ¬ (a.2 = b.2) := he
    simp [compareRat, rat_cmp_keys, ha, hb, hnot]

/-- The witness may use any positive denominator, including an unreduced one. -/
def squareWitness (r x : Pair) : Prop := rat_eq (rat_mul r r) x

theorem squareWitness_iff (x : Pair) (hx : rat_wf x) :
    (∃ r, rat_wf r ∧ squareWitness r x) ↔ ∃ z : ℚ, z * z = value x := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨value r, (value_mul r r).symm.trans ((rat_eq_iff (wf_mul hr hr) hx).mp h)⟩
  · rintro ⟨z, hz⟩
    refine ⟨ofRat z, wf_ofRat z, (rat_eq_iff (wf_mul (wf_ofRat z) (wf_ofRat z)) hx).mpr ?_⟩
    simpa only [value_mul, value_ofRat] using hz

private def emitExactSqrt : MetaM Unit := do
  let witness (root : String) := withBody ``squareWitness [root, "self.view_rat()"] fun scope e => do
    return (← Numeric.translate scope e).code
  let candidate ← witness "(p, q)"
  let result ← witness "root.unwrap().view_rat()"
  LeanVerus.emit "num" "ExactRat" "exact_sqrt" "exec" (``squareWitness_iff).toString
    (String.intercalate "\n" [
      "pub(crate) fn exact_sqrt(&self) -> (root: Option<Self>)",
      "    requires self.wf(),",
      "    ensures",
      "        root.is_some() <==> (exists|p: int, q: int| q > 0 &&",
      "            #[trigger] " ++ candidate ++ "),",
      "        root.is_some() ==> root.unwrap().wf() &&",
      "            " ++ result ++ ","])

private def renderKeysApp : Extension := fun _ recur e => do
  if e.isAppOfArity ``rat_cmp_keys 2 then
    let args := e.getAppArgs
    requireType args[0]! pairType
    requireType args[1]! pairType
    return some ⟨"rat_cmp_keys(" ++ (← recur args[0]!).code ++ ", " ++
      (← recur args[1]!).code ++ ")", 100⟩
  return none

private partial def renderKeys (scope : Numeric.Scope) (depth : Nat) (e : Expr) : MetaM String := do
  requireType e pairType
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let condition := args[1]!
    requireType condition (mkSort .zero)
    let indent := String.ofList (List.replicate (4 * depth) ' ')
    let nextIndent := indent ++ "    "
    let alternative ← if args[4]!.isAppOfArity ``ite 5 then
      renderKeys scope depth args[4]!
    else do
      let no ← renderKeys scope (depth + 1) args[4]!
      pure ("{\n" ++ nextIndent ++ no ++ "\n" ++ indent ++ "}")
    return "if " ++ (← Numeric.translate scope condition).code ++ " {\n" ++ nextIndent ++
      (← renderKeys scope (depth + 1) args[3]!) ++ "\n" ++ indent ++ "} else " ++ alternative
  return (← Numeric.translate scope e).code

private def emitKeys : MetaM Unit := do
  let body ← withBody ``rat_cmp_keys ["a", "b"] fun scope e => renderKeys scope 1 e
  LeanVerus.emit "num" "" "rat_cmp_keys" "spec" (``rat_cmp_keys).toString
    ("pub open spec fn rat_cmp_keys(a: (int, int), b: (int, int)) -> (int, int) {\n    " ++ body ++ "\n}")

private def emitCompare : MetaM Unit := do
  let post ← orderingContract ``compareRat (mkConst ``Pair)
    ["self.view_rat()", "other.view_rat()"] (translateWith renderKeysApp)
  LeanVerus.emit "num" "ExactRat" "cmp_rat" "exec" (``compareRat).toString
    ("pub fn cmp_rat(&self, other: &Self) -> (o: Ordering)" ++ post)

run_cmd liftTermElabM do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``squareWitness_iff, ``compareRat_valid, ``compareRat_invalid_first, ``compareRat_both_invalid] do
    let extra := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do throwError "unexpected axioms in {decl}: {extra}"
  emitExactSqrt
  emitKeys
  emitCompare

end LeanVerus.Rational
