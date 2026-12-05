module
public import Extensions.UniformTC0.NormalizedTargets
public import Extensions.UniformTC0.Model.RandomAccess.StandardTC0

@[expose] public section
namespace RV.Extensions.UniformTC0

/-- The original normalized MFOLTL language with standard random-access
multitape DLOGTIME uniformity. Formula syntax and real quantification are unchanged. -/
def NormalizedNRAStandardUniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) (φ : MFOLTL σ (Fin n)),
    Model.RandomAccess.InStandardDLogTimeUniformTC0 (Layout.NormalizedNRALanguage order φ)

/-- The arbitrary real first-order language, including unrestricted real
quantifiers, under the normalized rectangular encoding. -/
def NormalizedFOStandardUniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) (φ : FOFormula σ (Fin n)),
    Model.RandomAccess.InStandardDLogTimeUniformTC0 (NRA.NormalizedFORealLanguage order φ)

/-- The original embedded all-integer LIA language under the normalized
rectangular encoding, with standard DLOGTIME uniformity. -/
def NormalizedLIAStandardUniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) (φ : LIA.EmbeddedFormula σ (Fin n)),
    Model.RandomAccess.InStandardDLogTimeUniformTC0 (LIA.NormalizedIntegerLanguage order φ)

end RV.Extensions.UniformTC0
