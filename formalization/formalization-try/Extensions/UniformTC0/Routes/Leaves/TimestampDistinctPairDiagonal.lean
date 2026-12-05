module

public import Extensions.UniformTC0.Routes.Leaves.TimestampDistinctPair

/-! The diagonal timestamp-pair clause is true independently of its payload. -/

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampDistinctPairDiagonal

open RV.Extensions Structured Layout ThresholdCircuit
open RV.Extensions.UniformTC0.Routes

variable {σ : Vocabulary} {n k : Nat}

private theorem eval_or2_true {w : Nat} (bits : Fin w → Bool)
    (c : ThresholdCircuit w) :
    (or2 (.const true) c).eval bits = true := by
  simp [eval_or2, ThresholdCircuit.eval]

@[simp] theorem eval_diagonal
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (TimestampDistinctPair.source order i i).eval bits = true := by
  have hs : TimestampDistinctPair.source (n := n) order i i =
      or2 (.const true) (or2 (TimestampActivityGuards.source (n := n) order i i)
        (.neg (TimestampRationalEquality.source (n := n) order i i))) := by
    simp only [TimestampDistinctPair.source, decide_true, or2, orMany]
  rw [hs]
  exact eval_or2_true bits _

end RV.Extensions.UniformTC0.Routes.Leaves.TimestampDistinctPairDiagonal
