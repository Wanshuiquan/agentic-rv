module

public import Extensions.TC0Investigation.BoundaryVerification.Contract

@[expose] public section

/-!
# Arithmetic of the candidate sequential boundary decoder

These are local identities, not a constant-depth circuit construction or a
proof that the complete signed-state decoder recognizes `NatStreamBoundary`.  Positive
state counts unary header bits; negative state counts remaining payload bits.
A separate sticky rejection flag is necessary: zero at state -1 is an invalid
last payload bit.  The accompanying exhaustive checker tests the proposed
connection to canonical fields; tests are not used as Lean proof evidence.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification

/-- Signed-state transition, before recording canonical-payload failure. -/
def counterStep (s : Int) (bit : Bool) : Int :=
  if bit then s + 1 else if 0 ≤ s then -s else s + 1

/-- A zero closing a nonempty payload violates canonical binary notation. -/
def badCounterStep (s : Int) (bit : Bool) : Prop :=
  bit = false ∧ s = -1

/-- Debt immediately after the next zero, after reading `r` ones. -/
def nextDebt (t r : Int) : Int :=
  if t ≤ r then r - t else t - r - 1

theorem counterStep_ones (s : Int) (r : Nat) :
    (List.replicate r true).foldl counterStep s = s + r := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    simp only [List.replicate_succ, List.foldl_cons, counterStep, ite_true]
    rw [ih]
    push_cast
    omega

theorem counterStep_run (t : Int) (r : Nat) :
    (List.replicate r true ++ [false]).foldl counterStep (-t) =
      -nextDebt t r := by
  rw [List.foldl_append, counterStep_ones]
  simp only [List.foldl_cons, List.foldl_nil, counterStep, Bool.false_eq_true,
    ↓reduceIte, nextDebt]
  split_ifs <;> omega

theorem nextDebt_nonneg (t r : Int) : 0 ≤ nextDebt t r := by
  unfold nextDebt
  split_ifs <;> omega

/-- Doubling the debt and adding one converts each run into an absolute
difference. Its repeated composition still has input-dependent length. -/
theorem nextDebt_absolute (t r : Int) :
    2 * nextDebt t r + 1 = |(2 * t + 1) - 2 * (r + 1)| := by
  by_cases h : t ≤ r
  · rw [nextDebt, ite_eq_left h, abs_of_nonpos (by omega)]
    omega
  · rw [nextDebt, ite_eq_right h, abs_of_nonneg (by omega)]
    omega

theorem badCounterStep_run_iff (t : Int) (r : Nat) :
    badCounterStep ((List.replicate r true).foldl counterStep (-t)) false ↔
      t = (r : Int) + 1 := by
  rw [counterStep_ones]
  simp only [badCounterStep, true_and]
  omega

theorem trailingRun_zero_iff (t : Int) (r : Nat) :
    (List.replicate r true).foldl counterStep (-t) = 0 ↔ t = (r : Int) := by
  rw [counterStep_ones]
  omega

end RV.Extensions.TC0Investigation.BoundaryVerification
