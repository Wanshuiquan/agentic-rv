module

public import Extensions.UniformTC0.StrongerTargets
public import Extensions.UniformTC0.Model.Unroll
public import Extensions.UniformTC0.Layout.SemanticTransport
public import Extensions.UniformTC0.NRA.FONormalized
public import Extensions.UniformTC0.LIA.Normalized

@[expose] public section

/-!
# Binary direct-connection targets for the normalized encodings

These statements use the canonical rectangular languages whose admissible
lengths are `Layout.width σ n k`.  They are deliberately separate from
`NRABinaryUniformTC0Statement` and `LIA.LIAUniformTC0Obligation`: those older
statements concern the dense `Fintype.equivFin` enumerations of `wireBits`,
namely `NRATotalLanguage` and `LIA.IntegerEncodedLanguage`.  A circuit family
for either dense language does not by itself supply a local-query generator
for the normalized coordinates (and conversely).

The dyadic-width DFA establishes that the normalized set of legal lengths is
decidable in the project's binary-query machine model.  It does not establish
the local direct-connection algorithms required below.  In particular, this
file only declares targets. The separately proved standard-machine connection
is in `Model.RandomAccess.Bridge`; `UniformCompletion` supplies the concrete
normalized-family instantiations.

The `...NonuniformTC0Statement` definitions record the already proved
forgetful endpoints.  The `..._forget` theorems expose the generic implication
obtained by discarding the timed direct-connection machine and unrolling its
bounded-depth indexed circuit.
-/

namespace RV.Extensions.UniformTC0

/-- Normalized NRA uniformity target for every fixed MFOLTL formula over `σ`. -/
def NormalizedNRABinaryUniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
      (n : Nat) (φ : MFOLTL σ (Fin n)),
    Model.InBinaryDirectConnectionUniformTC0
      (Layout.NormalizedNRALanguage order φ)

/-- Normalized real-arithmetic uniformity target for every fixed source FO
formula over `σ`, without routing the formula through MFOLTL syntax. -/
def NormalizedFOBinaryUniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
      (n : Nat) (φ : FOFormula σ (Fin n)),
    Model.InBinaryDirectConnectionUniformTC0
      (NRA.NormalizedFORealLanguage order φ)

/-- Normalized all-integer LIA uniformity target for every fixed embedded
formula over `σ`. -/
def NormalizedLIABinaryUniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
      (n : Nat) (φ : LIA.EmbeddedFormula σ (Fin n)),
    Model.InBinaryDirectConnectionUniformTC0
      (LIA.NormalizedIntegerLanguage order φ)

/-- The established nonuniform endpoint for normalized MFOLTL NRA. -/
def NormalizedNRANonuniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
      (n : Nat) (φ : MFOLTL σ (Fin n)),
    InNonuniformTC0 (Layout.NormalizedNRALanguage order φ)

/-- The established nonuniform endpoint for normalized arbitrary source FO. -/
def NormalizedFONonuniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
      (n : Nat) (φ : FOFormula σ (Fin n)),
    InNonuniformTC0 (NRA.NormalizedFORealLanguage order φ)

/-- The established nonuniform endpoint for normalized embedded LIA. -/
def NormalizedLIANonuniformTC0Statement (σ : Vocabulary) : Prop :=
  ∀ (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
      (n : Nat) (φ : LIA.EmbeddedFormula σ (Fin n)),
    InNonuniformTC0 (LIA.NormalizedIntegerLanguage order φ)

theorem normalizedNRABinaryUniform_forget {σ : Vocabulary}
    (h : NormalizedNRABinaryUniformTC0Statement σ) :
    NormalizedNRANonuniformTC0Statement σ := by
  intro order n φ
  exact (h order n φ).toNonuniform

theorem normalizedFOBinaryUniform_forget {σ : Vocabulary}
    (h : NormalizedFOBinaryUniformTC0Statement σ) :
    NormalizedFONonuniformTC0Statement σ := by
  intro order n φ
  exact (h order n φ).toNonuniform

theorem normalizedLIABinaryUniform_forget {σ : Vocabulary}
    (h : NormalizedLIABinaryUniformTC0Statement σ) :
    NormalizedLIANonuniformTC0Statement σ := by
  intro order n φ
  exact (h order n φ).toNonuniform

/-- The normalized MFOLTL NRA nonuniform statement is already discharged. -/
theorem normalizedNRANonuniformTC0_proved (σ : Vocabulary) :
    NormalizedNRANonuniformTC0Statement σ := by
  intro order n φ
  exact Layout.normalized_inNonuniformTC0 order φ

/-- The normalized arbitrary-FO nonuniform statement is already discharged. -/
theorem normalizedFONonuniformTC0_proved (σ : Vocabulary) :
    NormalizedFONonuniformTC0Statement σ := by
  intro order n φ
  exact NRA.normalizedFOReal_inNonuniformTC0 order φ

/-- The normalized embedded-LIA nonuniform statement is already discharged. -/
theorem normalizedLIANonuniformTC0_proved (σ : Vocabulary) :
    NormalizedLIANonuniformTC0Statement σ := by
  intro order n φ
  exact LIA.normalizedInteger_inNonuniformTC0 order φ

end RV.Extensions.UniformTC0
