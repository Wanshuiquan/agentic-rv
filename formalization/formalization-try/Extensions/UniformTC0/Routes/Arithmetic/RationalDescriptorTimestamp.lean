module

public import Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptor
public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptorTimestamp

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.UniformTC0.Routes
open Arithmetic RationalDescriptor SignedRationalSource DyadicExplicitMultiplication

noncomputable section

/-- Physical normalized-layout coordinates for a pair of timestamp cells. -/
def inputs {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (Layout.capacity k)) : Inputs (Layout.width σ n k) k where
  leftSign := Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl i : RatCell σ n (operandWidth k)), .inl ()))))
  rightSign := Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl j : RatCell σ n (operandWidth k)), .inl ()))))
  leftMagnitude b := Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl i : RatCell σ n (operandWidth k)), .inr (.inl b)))))
  rightMagnitude b := Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl j : RatCell σ n (operandWidth k)), .inr (.inl b)))))
  leftDenominator b := Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl i : RatCell σ n (operandWidth k)), .inr (.inr b)))))
  rightDenominator b := Layout.rank (Layout.wireAddress order
    (.inr (.inl ((.inl j : RatCell σ n (operandWidth k)), .inr (.inr b)))))

@[simp] theorem leftBits_inputs {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (Layout.capacity k)) :
    leftBits (inputs order i j) =
      ofRatCell order (.inl i : RatCell σ n (operandWidth k)) := by
  rfl

@[simp] theorem rightBits_inputs {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (Layout.capacity k)) :
    rightBits (inputs order i j) =
      ofRatCell order (.inl j : RatCell σ n (operandWidth k)) := by
  rfl

/-- The rational descriptor root is exactly the normalized timestamp-cell
cross-product equality circuit. -/
theorem realize_root_eq_normalized {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (Layout.capacity k)) :
    realize (inputs order i j) .root =
      normalizedCellEquality order
        (.inl i : RatCell σ n (operandWidth k)) (.inl j) := by
  rw [RationalDescriptor.realize_root_eq]
  rfl

/-- Exact timestamp-value semantics under the normalized representation. -/
theorem eval_root_iff {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (Layout.capacity k))
    (x : FixedInput σ n (operandWidth k)) (hx : x.Valid)
    (bits : Fin (Layout.width σ n k) → Bool)
    (hrep : Layout.Represents order x bits) :
    (realize (inputs order i j) .root).eval bits = true ↔
      ((x.cell (.inl i)).value : ℝ) = ((x.cell (.inl j)).value : ℝ) := by
  rw [realize_root_eq_normalized]
  exact eval_normalizedCellEquality_iff order (.inl i) (.inl j) x hx bits hrep

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptorTimestamp
