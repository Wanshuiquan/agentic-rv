module

public import Extensions.UniformTC0.Totalization
public import Extensions.Structured.Completion
public import Extensions.Structured.Width
public import Extensions.UniformTC0.NRA.Bounds

@[expose] public section

namespace RV.Extensions.UniformTC0

open Structured

/-- Full real-arithmetic evaluation on the chosen fixed-slot encoding.
Ill-formed bit strings are outside this language. -/
def NRATotalLanguage {σ : Vocabulary} {n : Nat}
    (φ : MFOLTL σ (Fin n)) (bits : List Bool) : Prop :=
  ∃ (N : Nat) (x : FixedInput σ n N) (h : x.Valid),
    x.wireEncode = bits ∧
      TemporalFormula.sat (x.toEvent h) x.queryTime x.realValuation φ.val

/-- A precise intermediate obligation: a bounded concrete validator of the
valid encoding image.  Uniformity is a separate, stronger target. -/
def NRAValidatorTC0 (σ : Vocabulary) (n : Nat) : Prop :=
  WidthFamilyTC0 (fun N => Fintype.card (Wire σ n N))
    (fun N bits => ∃ x : FixedInput σ n N, x.Valid ∧ x.wireBits = bits)

/-- Existing unrestricted-real compilation plus an actual input validator
suffices to eliminate the well-formed-input promise for every formula. -/
theorem nraTotal_of_validator (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (n : Nat) (hvalidator : NRAValidatorTC0 σ n)
    (φ : MFOLTL σ (Fin n)) : InNonuniformTC0 (NRATotalLanguage φ) := by
  let X := fun N => {x : FixedInput σ n N // x.Valid}
  let encode := fun N (x : X N) => x.val.wireBits
  let valid := fun N (_ : X N) => True
  let accepts := fun N (x : X N) =>
    TemporalFormula.sat (x.val.toEvent x.property) x.val.queryTime
      x.val.realValuation φ.val
  have hv : WidthFamilyTC0 (fun N => Fintype.card (Wire σ n N))
      (fun N bits => ∃ x : X N, valid N x ∧ encode N x = bits) := by
    obtain ⟨d,k,c,hc,hfamily⟩ := hvalidator
    refine ⟨d,k,c,hc,?_⟩
    intro N
    obtain ⟨C,hd,hs,hcorrect⟩ := hfamily N
    refine ⟨C,hd,hs,?_⟩
    intro bits
    rw [hcorrect]
    constructor
    · rintro ⟨x,hx,hbits⟩
      exact ⟨⟨x,hx⟩,True.intro,hbits⟩
    · rintro ⟨⟨x,hx⟩,_,hbits⟩
      exact ⟨x,hx,hbits⟩
  have he : PromiseFamilyTC0 encode valid accepts := by
    obtain ⟨d,k,c,hc,hfamily⟩ := structuredDataTC0 order n φ
    refine ⟨d,k,c,hc,?_⟩
    intro N
    obtain ⟨C,hd,hs,hcorrect⟩ := hfamily N
    exact ⟨C,hd,hs,fun x _ => hcorrect x.val x.property⟩
  have ht := totalize (wire_card_injective σ n) encode valid accepts hv he
  have heq : EncodedLanguage encode valid accepts = NRATotalLanguage φ := by
    funext bits
    apply propext
    constructor
    · rintro ⟨N,⟨x,hx⟩,_,hbits,hsat⟩
      exact ⟨N,x,hx,hbits,hsat⟩
    · rintro ⟨N,x,hx,hbits,hsat⟩
      exact ⟨N,⟨x,hx⟩,True.intro,hbits,hsat⟩
  rw [heq] at ht
  exact ht


/-- The explicit validator satisfies the required image-recognition budget. -/
theorem nraValidatorTC0 (σ : Vocabulary) (n : Nat) : NRAValidatorTC0 σ n := by
  obtain ⟨c,k,hbound⟩ := NRA.validatorSizeBudget_poly σ n
  refine ⟨NRA.validatorDepth,k,c+1,by omega,?_⟩
  intro N
  refine ⟨NRA.validator, NRA.depth_validator_le, ?_, NRA.validator_iff_valid_image⟩
  calc
    (NRA.validator (σ := σ) (n := n) (N := N)).size ≤
        NRA.validatorSizeBudget σ n N := NRA.size_validator_le
    _ ≤ c * (N+1)^k := hbound N
    _ ≤ (c+1) * (Fintype.card (Wire σ n N)+1)^k :=
      Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (capacity_le_wire_card σ n N) 1) k)

/-- Full real-arithmetic fixed-formula TC0 with total malformed-input rejection.
This theorem remains NONUNIFORM; its uniform strengthening is a separate goal. -/
theorem nraTotalTC0 {σ : Vocabulary} {n : Nat}
    (φ : MFOLTL σ (Fin n)) : InNonuniformTC0 (NRATotalLanguage φ) :=
  nraTotal_of_validator σ (Fintype.equivFin σ.Rel).symm n (nraValidatorTC0 σ n) φ

end RV.Extensions.UniformTC0
