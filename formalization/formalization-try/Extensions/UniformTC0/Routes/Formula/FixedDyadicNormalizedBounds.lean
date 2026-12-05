module

public import Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized
open Model
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- The radix is a fixed constant times a fixed power of the input width.
The exponent is independent of the normalized level. -/
theorem radix_eq_width_power
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    radix order φ k =
      2 ^ (Nat.log 2 ((bounds order φ).coefficient + 1) + 1 +
        (bounds order φ).exponent) *
      Layout.width σ n k ^ (bounds order φ).exponent := by
  rw [Model.Timed.width_eq_pow]
  simp only [radix, radixExponent, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- Explicit formula-fixed polynomial size for the complete normalized DAG,
including the validity check and all padding gates. -/
theorem circuit_gateCount_le_polynomial
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).gateCount ≤
      (2 ^ (Nat.log 2 ((bounds order φ).coefficient + 1) + 1 +
        (bounds order φ).exponent)) ^ ((bounds order φ).depth + 1) *
      (Layout.width σ n k + 1) ^
        ((bounds order φ).exponent * ((bounds order φ).depth + 1)) := by
  rw [circuit_gateCount, radix_eq_width_power, mul_pow]
  simp only [← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

/-- This checkpoint makes no uniformity assumption: it records the exact
normalized semantics together with fixed graph depth and polynomial size. -/
theorem normalized_fixed_layout_certificate
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k,
      (circuit order φ k).WellFormed ∧
      (circuit order φ k).DepthAtMost d ∧
      (circuit order φ k).gateCount ≤ c * (Layout.width σ n k + 1) ^ e ∧
      ∀ input, (circuit order φ k).Accepts input ↔
        NRA.NormalizedFOAccepts order φ k input := by
  refine ⟨(bounds order φ).depth,
    (bounds order φ).exponent * ((bounds order φ).depth + 1),
    (2 ^ (Nat.log 2 ((bounds order φ).coefficient + 1) + 1 +
      (bounds order φ).exponent)) ^ ((bounds order φ).depth + 1),
    pow_pos (pow_pos (by omega) _) _, ?_⟩
  intro k
  exact ⟨circuit_wellFormed order φ k, circuit_depthAtMost order φ k,
    circuit_gateCount_le_polynomial order φ k, circuit_accepts_iff order φ k⟩

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized
