module

public import Extensions.UniformTC0.LIA.FOCircuit
public import Extensions.UniformTC0.LIA.IntegerValidation
public import Extensions.Structured.Width

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured

noncomputable section

/-- A complete image validator for the all-integer input language. -/
theorem integerValidatorTC0 (σ : Vocabulary) (n : Nat) :
    WidthFamilyTC0 (fun N => Fintype.card (Wire σ n N))
      (fun N bits => ∃ x : FixedInput σ n N,
        IntegerInput.IntegerValid x ∧ x.wireBits = bits) := by
  obtain ⟨c,k,hbound⟩ := NRA.validatorSizeBudget_poly σ n
  refine ⟨1 + max NRA.validatorDepth 4, k + 2, 1 + c + 6, by omega, ?_⟩
  intro N
  refine ⟨integerValidator, depth_integerValidator_le, ?_,
    integerValidator_iff_valid_image⟩
  let W := Fintype.card (Wire σ n N)
  have hv : NRA.validatorSizeBudget σ n N ≤ c * (W + 1) ^ k :=
    (hbound N).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right (capacity_le_wire_card σ n N) 1) k))
  exact size_integerValidator_le.trans
    (combined_size_bound W k 2 c 6 (NRA.validatorSizeBudget σ n N)
      (6 * (W+1)^2) hv le_rfl)

/-- Totalize a concrete leaf family on the denominator-one encoding. -/
theorem integerTotal_of_leafFamily {σ : Vocabulary} {n : Nat}
    (ψ : EmbeddedFormula σ (Fin n)) (hψ : ψ.OnlyAdom)
    (F : FOLeafFamily ψ) : InNonuniformTC0 (IntegerEncodedLanguage ψ) := by
  have h := totalize (wire_card_injective σ n)
    (fun N (x : FixedInput σ n N) => x.wireBits)
    (fun _ x => IntegerInput.IntegerValid x)
    (fun _ x => EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
      (IntegerInput.intValuation x) ψ)
    (integerValidatorTC0 σ n) (promiseFamily_of_leafFamily ψ hψ F)
  exact h

/-- RQC changes the formula, preserving the original integer total language. -/
theorem integerEncodedLanguage_rqc {σ : Vocabulary} {n : Nat}
    {φ : EmbeddedFormula σ (Fin n)} (R : RQResult φ) :
    IntegerEncodedLanguage R.output = IntegerEncodedLanguage φ := by
  funext bits
  apply propext
  unfold IntegerEncodedLanguage
  apply exists_congr
  intro N
  apply exists_congr
  intro x
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  exact R.correct _ _

theorem integerTotal_of_rqc_leafFamily {σ : Vocabulary} {n : Nat}
    (φ : EmbeddedFormula σ (Fin n)) (R : RQResult φ)
    (F : FOLeafFamily R.output) : InNonuniformTC0 (IntegerEncodedLanguage φ) := by
  rw [← integerEncodedLanguage_rqc R]
  exact integerTotal_of_leafFamily R.output R.onlyAdom F

end
end RV.Extensions.UniformTC0.LIA
