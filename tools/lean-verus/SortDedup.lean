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

/-- The nondecreasing order on source positions induced by rational keys. -/
def rootIndexOrder (keys : List Rat) (a b : Nat) : Prop :=
  keys[a]! ≤ keys[b]!

instance (keys : List Rat) (a b : Nat) : Decidable (rootIndexOrder keys a b) :=
  inferInstanceAs (Decidable (keys[a]! ≤ keys[b]!))

def sortedRootIndices (keys : List Rat) : List Nat :=
  (List.range keys.length).mergeSort (fun a b => decide (rootIndexOrder keys a b))

theorem sortedRootIndicesFacts (keys : List Rat) :
    (sortedRootIndices keys).length = keys.length ∧
    (∀ i, i ∈ sortedRootIndices keys ↔ i < keys.length) ∧
    (sortedRootIndices keys).Pairwise (rootIndexOrder keys) := by
  let le (a b : Nat) := decide (rootIndexOrder keys a b)
  have trans : ∀ a b c, le a b → le b c → le a c := by
    intro a b c hab hbc
    have hab' : keys[a]! ≤ keys[b]! := by simpa [le, rootIndexOrder] using hab
    have hbc' : keys[b]! ≤ keys[c]! := by simpa [le, rootIndexOrder] using hbc
    simpa [le, rootIndexOrder] using le_trans hab' hbc'
  have total : ∀ a b, le a b || le b a := by
    intro a b
    simpa [le, rootIndexOrder, Bool.or_eq_true] using le_total keys[a]! keys[b]!
  refine ⟨by simp [sortedRootIndices], fun i => by simp [sortedRootIndices], ?_⟩
  exact (List.pairwise_mergeSort trans total (List.range keys.length)).imp (by
    intro a b hab
    simpa [le] using hab)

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
      ((if rat then "fn " else "pub(crate) fn ") ++ name ++ "(" ++ input ++ ": &[" ++ ty ++ "]) -> (res: Vec<" ++ ty ++ ">)" ++
       pre ++ contract "ensures" (#["res@.len() <= " ++ src ++ ".len()", order ++ "(res@)"] ++ coverage))

private def compileSortedRootIndices : MetaM Unit := do
  let rationalList := mkApp (mkConst ``List [.zero]) (mkConst ``Rat)
  withLocalDeclD `keys rationalList fun keys => do
    let sorted := mkApp (mkConst ``sortedRootIndices) keys
    let len ← mkAppM ``List.length #[keys]
    let facts ← inferType (mkApp (mkConst ``sortedRootIndicesFacts) keys)
    unless facts.isAppOfArity ``And 2 && facts.appArg!.isAppOfArity ``And 2 do
      throwError "expected length, index membership and rational order: {facts}"
    expect facts.getAppArgs[0]! (← mkEq (← mkAppM ``List.length #[sorted]) len)
    expect facts.appArg!.appArg! (← mkAppM ``List.Pairwise #[mkApp (mkConst ``rootIndexOrder) keys, sorted])
    forallTelescope facts.appArg!.getAppArgs[0]! fun xs membership => do
      unless xs.size == 1 && membership.isAppOfArity ``Iff 2 do
        throwError "expected original index membership: {membership}"
      expect membership.getAppArgs[0]! (← mkAppM ``Membership.mem #[sorted, xs[0]!])
      expect membership.getAppArgs[1]! (← mkLT xs[0]! len)
  LeanVerus.emit "rqc" "" "sorted_root_indices" "exec" (``sortedRootIndicesFacts).toString
    ("pub(crate) fn sorted_root_indices(roots: &[ExactRat]) -> (ids: Vec<usize>)" ++
      contract "requires" #["forall|p: int| 0 <= p < roots@.len() ==> (#[trigger] roots@[p]).wf()"] ++
      contract "ensures" #[
        "ids@.len() == roots@.len()",
        "forall|p: int| 0 <= p < ids@.len() ==> (#[trigger] ids@[p]) < roots@.len()",
        "forall|index: usize| index < roots@.len() ==> #[trigger] ids@.contains(index)",
        "forall|p: int, q: int| 0 <= p < q < ids@.len() ==>
" ++
          "            rat_le(roots@[(#[trigger] ids@[p]) as int].view_rat(), roots@[(#[trigger] ids@[q]) as int].view_rat())"])

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``sortFacts, ``sortDedupComparisonBudget, ``sortedRootIndicesFacts] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  compileSort false
  compileSort true
  compileSortedRootIndices

end LeanVerus.SortDedup
