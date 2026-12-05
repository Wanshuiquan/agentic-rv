module

public import Extensions.Targets

@[expose] public section

/-!
# Validity is a necessary part of the original-bit complexity target

Even a fixed tautology accepts precisely the valid encodings. Thus a theorem
only about promised well-formed inputs cannot supply the current total-language
TC0 target. These results give a necessary condition, not a lower bound or a
construction of a parser.
-/

namespace RV.Extensions.TC0Investigation

/-- The image of the exact original encoding, including all input invariants. -/
def ValidInputLanguage {σ : Vocabulary} (n : Nat)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (bits : List Bool) : Prop :=
  ∃ x : RationalInput σ n, x.encode order = bits

/-- A fixed tautology with no arithmetic computation or quantifiers. -/
def foTrue (σ : Vocabulary) (V : Type) : FOFormula σ V :=
  .atom (.eq (.const 0) (.const 0))

theorem foTrue_onlyAdom (σ : Vocabulary) (V : Type) :
    OnlyAdom (foTrue σ V) := .atom _

/-- Tautology evaluation is exactly validity, including rejection of malformed
strings. It does not merely coincide on promised valid inputs. -/
theorem foTrue_language_eq_valid {σ : Vocabulary} (n : Nat)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    FOEvaluationLanguage order (foTrue σ (Option (Fin n))) =
      ValidInputLanguage n order := by
  funext bits
  apply propext
  simp [FOEvaluationLanguage, ValidInputLanguage, foTrue,
    FOFormula.sat, ArithAtom.eval]

/-- The open FO circuit foundation already implies TC0 recognition of every
valid-input language. No parsing procedure is assumed in this deduction. -/
theorem validityTC0_of_adomFO {σ : Vocabulary}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (h : AdomFODataTC0Statement σ order) (n : Nat) :
    InNonuniformTC0 (ValidInputLanguage n order) := by
  rw [← foTrue_language_eq_valid n order]
  exact h n _ (foTrue_onlyAdom _ _)

/-- The corresponding fixed temporal tautology. -/
def temporalTrue (σ : Vocabulary) (V : Type) : MFOLTL σ V :=
  ⟨.atom (.eq (.const 0) (.const 0)), trivial⟩

theorem temporalTrue_language_eq_valid {σ : Vocabulary} (n : Nat)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    EvaluationLanguage order (temporalTrue σ (Fin n)) =
      ValidInputLanguage n order := by
  funext bits
  apply propext
  simp [EvaluationLanguage, ValidInputLanguage, temporalTrue,
    TemporalFormula.sat, ArithAtom.eval]

/-- Validity is necessary even for the original temporal target, independently
of the particular active-domain elimination proof. -/
theorem validityTC0_of_dataTC0 {σ : Vocabulary}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (h : DataTC0Statement σ order) (n : Nat) :
    InNonuniformTC0 (ValidInputLanguage n order) := by
  rw [← temporalTrue_language_eq_valid n order]
  exact h n _

end RV.Extensions.TC0Investigation
