module

public import Extensions.UniformTC0.Layout.Bridge
public import Extensions.UniformTC0.NRA.Bounds

@[expose] public section

/-!
# Canonical tuple-layout validation

This is a nonuniform conversion layer.  It recognizes zero padding and runs
the existing fixed-input validator after the explicit tuple projection.  No
claim about a timed generator is made here.
-/

namespace RV.Extensions.UniformTC0.Layout

open Structured ThresholdCircuit
open RV.Extensions.ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- A rectangular coordinate is semantic when it is the explicit address of
an old fixed-input wire. -/
def Used (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (a : Address σ n k) : Prop :=
  ∃ w : Wire σ n (capacity k), wireAddress order w = a

/-- Every nonsemantic coordinate is fixed to zero. -/
def CanonicalPadding (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) : Prop :=
  ∀ i, ¬ Used order (unrank i) → bits i = false

/-- One depth-two padding recognizer.  Semantic coordinates contribute true
constants; every other coordinate contributes the negation of its input bit. -/
def paddingCircuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) := by
  classical
  exact andMany fun i =>
    if Used order (unrank i) then .const true else .neg (.input i)

@[simp] theorem eval_paddingCircuit
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (paddingCircuit order).eval bits = true ↔ CanonicalPadding order bits := by
  classical
  simp only [paddingCircuit, eval_andMany]
  constructor
  · intro h i hi
    have hbit := h i
    simpa [hi, ThresholdCircuit.eval] using hbit
  · intro h i
    by_cases hi : Used order (unrank i)
    · simp [hi, ThresholdCircuit.eval]
    · simp [hi, h i hi, ThresholdCircuit.eval]

/-- Rename the old validator's input leaves to explicit tuple addresses. -/
def projectedValidator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  rename (fun i => rank (wireAddress order
    ((Fintype.equivFin (Wire σ n (capacity k))).symm i))) NRA.validator

@[simp] theorem eval_projectedValidator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (projectedValidator order).eval bits = true ↔
      ∃ x : FixedInput σ n (capacity k), x.Valid ∧ Represents order x bits := by
  rw [projectedValidator, eval_rename, NRA.validator_iff_valid_image]
  change (∃ x : FixedInput σ n (capacity k),
    x.Valid ∧ x.wireBits = project order bits) ↔ _
  simp only [Represents, eq_comm]
/-- Normalized validation is legacy semantic validation plus zero padding. -/
def validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) :=
  and2 (paddingCircuit order) (projectedValidator order)

def ValidImage (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) : Prop :=
  CanonicalPadding order bits ∧
    ∃ x : FixedInput σ n (capacity k), x.Valid ∧ Represents order x bits

@[simp] theorem validator_iff_validImage
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (validator order).eval bits = true ↔ ValidImage order bits := by
  simp [validator, ValidImage]

theorem depth_paddingCircuit_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (paddingCircuit (σ := σ) (n := n) (k := k) order).depth ≤ 2 := by
  classical
  rw [paddingCircuit, depth_andMany]
  have hsup : Finset.univ.sup
      (fun i : Fin (width σ n k) =>
        (if Used (σ := σ) (n := n) (k := k) order
            (unrank (σ := σ) (n := n) (k := k) i) then
          (ThresholdCircuit.const true : ThresholdCircuit (width σ n k))
        else (ThresholdCircuit.input i).neg).depth) ≤ 1 := by
    apply Finset.sup_le
    intro i _
    split <;> simp [ThresholdCircuit.depth]
  omega
theorem depth_projectedValidator_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (projectedValidator (σ := σ) (n := n) (k := k) order).depth ≤
      NRA.validatorDepth := by
  simpa [projectedValidator] using
    (NRA.depth_validator_le (σ := σ) (n := n) (N := capacity k))

theorem depth_validator_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (validator (σ := σ) (n := n) (k := k) order).depth ≤
      1 + max 2 NRA.validatorDepth := by
  exact (depth_and2_le _ _).trans (Nat.add_le_add_left
    (max_le_max (depth_paddingCircuit_le order)
      (depth_projectedValidator_le order)) 1)

theorem size_paddingCircuit_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (paddingCircuit (σ := σ) (n := n) (k := k) order).size ≤
      1 + 2 * width σ n k := by
  classical
  simp only [paddingCircuit, size_andMany]
  calc
    1 + ∑ i : Fin (width σ n k),
        (if Used order (unrank i) then ThresholdCircuit.const true
          else (ThresholdCircuit.input i).neg).size ≤
      1 + ∑ _i : Fin (width σ n k), 2 := by
        gcongr with i
        split <;> simp [ThresholdCircuit.size]
    _ = 1 + 2 * width σ n k := by simp [Nat.mul_comm]

theorem size_projectedValidator_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (projectedValidator (σ := σ) (n := n) (k := k) order).size ≤
      NRA.validatorSizeBudget σ n (capacity k) := by
  simpa [projectedValidator] using
    (NRA.size_validator_le (σ := σ) (n := n) (N := capacity k))

theorem size_validator_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (validator (σ := σ) (n := n) (k := k) order).size ≤
      2 + 2 * width σ n k + NRA.validatorSizeBudget σ n (capacity k) := by
  rw [validator, size_and2]
  have hp := size_paddingCircuit_le (σ := σ) (n := n) (k := k) order
  have hv := size_projectedValidator_le (σ := σ) (n := n) (k := k) order
  omega

/-- Total normalized NRA language.  Lengths outside the dyadic width image are
rejected before any semantic evaluation is exposed. -/
def NormalizedNRALanguage (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : MFOLTL σ (Fin n)) (bits : List Bool) : Prop :=
  ∃ (k : Nat) (input : Fin (width σ n k) → Bool)
      (x : FixedInput σ n (capacity k)) (hx : x.Valid),
    List.ofFn input = bits ∧ CanonicalPadding order input ∧
      Represents order x input ∧
      TemporalFormula.sat (x.toEvent hx) x.queryTime x.realValuation φ.val

theorem normalized_length
    {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel}
    {φ : MFOLTL σ (Fin n)} {bits : List Bool}
    (h : NormalizedNRALanguage order φ bits) :
    ∃ k, bits.length = width σ n k := by
  rcases h with ⟨k, input, x, hx, hbits, _⟩
  exact ⟨k, by rw [← hbits]; simp⟩

theorem normalized_rejects_nonwidth
    {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel}
    {φ : MFOLTL σ (Fin n)} {bits : List Bool}
    (h : ∀ k, bits.length ≠ width σ n k) :
    ¬ NormalizedNRALanguage order φ bits := by
  intro hlang
  obtain ⟨k, hk⟩ := normalized_length hlang
  exact h k hk
end

end RV.Extensions.UniformTC0.Layout
