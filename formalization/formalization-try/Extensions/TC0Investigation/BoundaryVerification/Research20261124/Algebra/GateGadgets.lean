module

public import Extensions.TC0Investigation.BoundaryVerification.CounterDynamics

@[expose] public section

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

def foldAbs (weights : List Int) (initial : Int) : Int :=
  weights.foldl (fun x a => |x - a|) initial

theorem spaced_and (w r : Int) (b c : Bool) (hr : 0 ≤ r) (hrw : r ≤ w) :
    foldAbs [w, 4*w, 3*w]
      (r + (if b then 2*w else 0) + (if c then 8*w else 0)) =
      r + (if b && c then 2*w else 0) := by
  cases b <;> cases c <;>
    simp only [foldAbs, List.foldl_cons, List.foldl_nil, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      abs_eq_max_neg] <;> omega

theorem spaced_or (w r : Int) (b c : Bool) (hr : 0 ≤ r) (hrw : r ≤ w) :
    foldAbs [3*w, 7*w, w, 3*w]
      (r + (if b then 2*w else 0) + (if c then 8*w else 0)) =
      r + (if b || c then 2*w else 0) := by
  cases b <;> cases c <;>
    simp only [foldAbs, List.foldl_cons, List.foldl_nil, Bool.false_or,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte,
      abs_eq_max_neg] <;> omega

theorem translate_by_two_reflections (x t d : Int)
    (hxt : x ≤ t) (hxd : 0 ≤ x + d) :
    foldAbs [t, t+d] x = x+d := by
  simp only [foldAbs, List.foldl_cons, List.foldl_nil, abs_eq_max_neg]
  omega

theorem fixed_budget_push (w r : Int) (b : Bool)
    (hr : 0 ≤ r) (hrw : r ≤ w) :
    foldAbs (if b then [3*w, 5*w] else [4*w, 4*w]) r =
      r + (if b then 2*w else 0) := by
  cases b <;> simp only [foldAbs, List.foldl_cons, List.foldl_nil,
    Bool.false_eq_true, ↓reduceIte, abs_eq_max_neg] <;> omega

theorem fixed_budget_push_sum (w : Int) (b : Bool) :
    (if b then [3*w, 5*w] else [4*w, 4*w]).sum = 8*w := by
  cases b <;> simp <;> omega

/-- Sticky failure predicate in absolute coordinates. -/
def noBadFold (initial : Int) : List Int → Prop
  | [] => True
  | a :: rest => initial ≠ a + 1 ∧ noBadFold |initial-a| rest

theorem spaced_and_noBad (w r : Int) (b c : Bool)
    (hr : 3 ≤ r) (hrw : r ≤ w - 3) :
    noBadFold (r + (if b then 2*w else 0) + (if c then 8*w else 0))
      [w, 4*w, 3*w] := by
  cases b <;> cases c <;>
    simp only [noBadFold, Bool.false_eq_true, ↓reduceIte,
      and_true, abs_eq_max_neg] <;> omega

theorem spaced_or_noBad (w r : Int) (b c : Bool)
    (hr : 3 ≤ r) (hrw : r ≤ w - 3) :
    noBadFold (r + (if b then 2*w else 0) + (if c then 8*w else 0))
      [3*w, 7*w, w, 3*w] := by
  cases b <;> cases c <;>
    simp only [noBadFold, Bool.false_eq_true, ↓reduceIte,
      and_true, abs_eq_max_neg] <;> omega

theorem fixed_budget_push_noBad (w r : Int) (b : Bool)
    (hr : 3 ≤ r) (hrw : r ≤ w - 3) :
    noBadFold r (if b then [3*w, 5*w] else [4*w, 4*w]) := by
  cases b <;> simp only [noBadFold, Bool.false_eq_true, ↓reduceIte,
    and_true, abs_eq_max_neg] <;> omega

end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
