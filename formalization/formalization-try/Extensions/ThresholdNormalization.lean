module

public import Extensions.Targets

@[expose] public section

namespace RV.Extensions.ThresholdCircuit

/-- Counting true children never exceeds the gate arity. -/
theorem trueCount_le_arity {n m : Nat} (input : Fin n → Bool)
    (child : Fin m → ThresholdCircuit n) :
    (∑ i : Fin m, if eval input (child i) then 1 else 0) ≤ m := by
  calc
    (∑ i : Fin m, if eval input (child i) then 1 else 0) ≤
        ∑ _i : Fin m, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = m := by simp

/-- Oversized numeric threshold labels carry no additional computational
power: every cutoff can be capped at arity+1 without changing evaluation. -/
theorem eval_threshold_cap {n m : Nat} (input : Fin n → Bool) (cutoff : Nat)
    (child : Fin m → ThresholdCircuit n) :
    eval input (.threshold m cutoff child) =
      eval input (.threshold m (min cutoff (m + 1)) child) := by
  simp only [eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := trueCount_le_arity input child
  omega

end RV.Extensions.ThresholdCircuit
