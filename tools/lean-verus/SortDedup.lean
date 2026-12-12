import CrvBlock3.SortedCells
import Emit
import NumericLower

/-! Lower the same sortDedup facts at the two numeric types used by the
sampling kernels. Values in the Lean lists are mathematical values. For
rationals the slice must represent valid fractions, and membership is by
cross-product equality, not by the representation of the retained copy. -/

namespace LeanVerus.SortDedup

open Lean Meta
open LeanVerus.Numeric

theorem sortFacts {α : Type} [LinearOrder α] (xs : List α) :
    (CRV.sortDedup xs).length ≤ xs.length ∧
    (CRV.sortDedup xs).Pairwise (· < ·) ∧
    (∀ x, x ∈ xs ↔ x ∈ CRV.sortDedup xs) :=
  ⟨CRV.sortDedup_length_le xs, CRV.sortDedup_pairwise xs, fun _ => CRV.mem_sortDedup.symm⟩

/-- Abstract comparison budget for balanced merge sort on n cells.
An internal split budgets one boundary comparison and at most n - 1
merge comparisons. The model counts comparisons of cells as unit operations. -/
def mergeBudget (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else mergeBudget (n / 2) + mergeBudget (n - n / 2) + n
termination_by n
decreasing_by all_goals omega

private theorem mergeBudget_height (n height : Nat) (h : n ≤ 2 ^ height) :
    mergeBudget n ≤ n * height := by
  induction height generalizing n with
  | zero =>
    simp only [pow_zero] at h
    rw [mergeBudget, ite_eq_left h]
    exact Nat.zero_le _
  | succ height ih =>
    rw [pow_succ] at h
    rw [mergeBudget]
    split
    · exact Nat.zero_le _
    · have hsum : n / 2 + (n - n / 2) = n := by omega
      calc
        _ ≤ n / 2 * height + (n - n / 2) * height + n :=
          Nat.add_le_add_right (Nat.add_le_add (ih _ (by omega)) (ih _ (by omega))) _
        _ = n * (height + 1) := by rw [← Nat.add_mul, hsum, Nat.mul_succ]

theorem mergeBudget_le (n : Nat) : mergeBudget n ≤ n * Nat.clog 2 n :=
  mergeBudget_height n _ (Nat.le_pow_clog (by decide) n)

/-- At most n comparisons each for the initial monotonicity check and the
final adjacent deduplication pass. This bounds the abstract comparison
count, independently of the cost of comparing the cell values. -/
theorem sortDedupComparisonBudget (n scan dedup : Nat) (hs : scan ≤ n) (hd : dedup ≤ n) :
    scan + mergeBudget n + dedup ≤ n * (Nat.clog 2 n + 2) := by
  calc
    _ ≤ n + n * Nat.clog 2 n + n := Nat.add_le_add (Nat.add_le_add hs (mergeBudget_le n)) hd
    _ = _ := by ring

private def expect (actual expected : Expr) : MetaM Unit := do
  unless ← isDefEq actual expected do
    throwError "unsupported sortDedup fact: {actual}, expected {expected}"

private def compileSort (rat : Bool) : MetaM Unit := do
  let (mod, name, input, ty, view, order) :=
    if rat then ("rqc", "sort_and_dedup_roots", "roots", "ExactRat", "rat", "strictly_increasing_spec")
    else ("lia_rqc", "sort_and_dedup_ints", "cuts", "ExactInt", "int", "strictly_increasing_int_spec")
  let α := mkConst (if rat then ``Rat else ``Int)
  withLocalDeclD `xs (mkApp (mkConst ``List [.zero]) α) fun xs => do
    let sorted ← mkAppM ``CRV.sortDedup #[xs]
    let facts ← inferType (← mkAppM ``sortFacts #[xs])
    unless facts.isAppOfArity ``And 2 && facts.appArg!.isAppOfArity ``And 2 do
      throwError "expected length, order and membership: {facts}"
    let bound := facts.getAppArgs[0]!
    let ordered := facts.appArg!.getAppArgs[0]!
    let members := facts.appArg!.appArg!
    expect bound (← mkLE (← mkAppM ``List.length #[sorted]) (← mkAppM ``List.length #[xs]))
    withLocalDeclD `a α fun a => withLocalDeclD `b α fun b => do
      let lt ← mkLambdaFVars #[a, b] (← mkLT a b)
      expect ordered (← mkAppM ``List.Pairwise #[lt, sorted])
    let src := input ++ "@"
    let coverage ← forallTelescope members fun args iff => do
      unless args.size == 1 && iff.isAppOfArity ``Iff 2 do
        throwError "expected membership equivalence: {members}"
      let x := args[0]!
      requireType x α
      let origin ← mkAppM ``Membership.mem #[xs, x]
      let result ← mkAppM ``Membership.mem #[sorted, x]
      let sides ← iff.getAppArgs.mapM fun side => do
        if ← isDefEq side origin then return src
        expect side result
        return "res@"
      unless sides[0]! != sides[1]! do throwError "missing sortDedup membership direction"
      let subset := fun (a b : String) =>
        "forall|i: int| 0 <= i < " ++ a ++ ".len() ==> contains_" ++ view ++ "_elem(" ++
        b ++ ", (#[trigger] " ++ a ++ "[i]).view_" ++ view ++ "())"
      return #[subset sides[0]! sides[1]!, subset sides[1]! sides[0]!]
    let pre := if rat then contract "requires"
        #["forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] roots@[i]).wf()"] else ""
    LeanVerus.emit mod "" name "exec" (``sortFacts).toString
      ("fn " ++ name ++ "(" ++ input ++ ": &[" ++ ty ++ "]) -> (res: Vec<" ++ ty ++ ">)" ++
       pre ++ contract "ensures" (#["res@.len() <= " ++ src ++ ".len()", order ++ "(res@)"] ++ coverage))

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``sortFacts, ``sortDedupComparisonBudget] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  compileSort false
  compileSort true

end LeanVerus.SortDedup
