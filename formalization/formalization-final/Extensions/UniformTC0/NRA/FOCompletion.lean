module

public import Extensions.UniformTC0.NRACompletion
public import Extensions.RQC.Collapse

@[expose] public section

/-!
# Total nonuniform TC0 for arbitrary real first-order formulas

This closes the standalone FO corollary: unrestricted real quantifiers are
collapsed semantically before the existing active-domain FO circuits are
totalized by the exact fixed-input validator.
-/

namespace RV.Extensions.UniformTC0.NRA

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.UniformTC0

noncomputable section

/-- The fixed-layout promise evaluator for an arbitrary source FO formula.
The semantic real-quantifier collapse is chosen once for the fixed formula,
before the input capacity is introduced. -/
theorem foRealPromiseFamilyTC0 {σ : Vocabulary} {n : Nat}
    (φ : FOFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ N,
      ∃ C : ThresholdCircuit (Fintype.card (Wire σ n N)),
        C.depth ≤ d ∧
        C.size ≤ c * (Fintype.card (Wire σ n N) + 1) ^ e ∧
        ∀ (x : FixedInput σ n N) (hx : x.Valid),
          C.eval x.wireBits = true ↔
            FOFormula.sat (x.toEvent hx) 0 x.realValuation φ := by
  let lifted : FOFormula σ (Option (Fin n)) := φ.rename some
  obtain ⟨χ, hχ, hcollapse⟩ := RQC.foCollapse σ (Option (Fin n)) lifted
  obtain ⟨d, k, c, hc, hfamily⟩ :=
    structuredAdomFODataTC0 (Fintype.equivFin σ.Rel).symm n χ hχ
  refine ⟨d, k, c, hc, ?_⟩
  intro N
  obtain ⟨C, hd, hs, hcorrect⟩ := hfamily N
  refine ⟨C, hd, hs, ?_⟩
  intro x hx
  have hren := FOFormula.sat_rename
    (x.toEvent hx) 0 φ some (extend x.realValuation x.queryTime)
  exact (hcorrect x hx).trans
    ((hcollapse (x.toEvent hx)
      (extend x.realValuation x.queryTime)).symm.trans
        (by simpa using hren))

/-- The total dense fixed-layout language of an arbitrary real FO formula.
Malformed strings and strings at non-layout widths are rejected. -/
def FORealTotalLanguage {σ : Vocabulary} {n : Nat}
    (φ : FOFormula σ (Fin n)) (bits : List Bool) : Prop :=
  ∃ (N : Nat) (x : FixedInput σ n N) (h : x.Valid),
    x.wireEncode = bits ∧
      FOFormula.sat (x.toEvent h) 0 x.realValuation φ

/-- Total nonuniform TC0 evaluation for every fixed source FO formula over the
ordered real field, including unrestricted real quantifiers. -/
theorem foRealTotalTC0 {σ : Vocabulary} {n : Nat}
    (φ : FOFormula σ (Fin n)) :
    InNonuniformTC0 (FORealTotalLanguage φ) := by
  let X := fun N => {x : FixedInput σ n N // x.Valid}
  let encode := fun N (x : X N) => x.val.wireBits
  let valid := fun N (_ : X N) => True
  let accepts := fun N (x : X N) =>
    FOFormula.sat (x.val.toEvent x.property) 0 x.val.realValuation φ
  have hv : WidthFamilyTC0 (fun N => Fintype.card (Wire σ n N))
      (fun N bits => ∃ x : X N, valid N x ∧ encode N x = bits) := by
    obtain ⟨d, k, c, hc, hfamily⟩ := nraValidatorTC0 σ n
    refine ⟨d, k, c, hc, ?_⟩
    intro N
    obtain ⟨C, hd, hs, hcorrect⟩ := hfamily N
    refine ⟨C, hd, hs, ?_⟩
    intro bits
    rw [hcorrect]
    constructor
    · rintro ⟨x, hx, hbits⟩
      exact ⟨⟨x, hx⟩, True.intro, hbits⟩
    · rintro ⟨⟨x, hx⟩, _, hbits⟩
      exact ⟨x, hx, hbits⟩
  have he : PromiseFamilyTC0 encode valid accepts := by
    obtain ⟨d, e, c, hc, hfamily⟩ := foRealPromiseFamilyTC0 φ
    refine ⟨d, e, c, hc, ?_⟩
    intro N
    obtain ⟨C, hd, hs, hcorrect⟩ := hfamily N
    exact ⟨C, hd, hs, fun x _ => hcorrect x.val x.property⟩
  have ht := totalize (wire_card_injective σ n) encode valid accepts hv he
  have heq : EncodedLanguage encode valid accepts = FORealTotalLanguage φ := by
    funext bits
    apply propext
    constructor
    · rintro ⟨N, ⟨x, hx⟩, _, hbits, hsat⟩
      exact ⟨N, x, hx, hbits, hsat⟩
    · rintro ⟨N, x, hx, hbits, hsat⟩
      exact ⟨N, ⟨x, hx⟩, True.intro, hbits, hsat⟩
  rw [heq] at ht
  exact ht

end
end RV.Extensions.UniformTC0.NRA
