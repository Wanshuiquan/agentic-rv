module

public import Extensions.UniformTC0.LIA.SamplingBoundary
public import Extensions.UniformTC0.Model.BinaryDirectConnection
public import Extensions.Structured.Wires

@[expose] public section

/-!
# Denominator-one fixed-slot LIA target

This reuses the project’s structured sign/magnitude rational layout and rejects
all cells whose denominator is not one.  Hence every decoded numeric cell,
including every timestamp, is an exact integer; no rational input is
reinterpreted by real semantics.  This is the pure all-integer variant, not the
current main temporal semantics with real timestamps and payloads.

The target uses `InBinaryDirectConnectionUniformTC0`, whose local binary-query
TM convention is explicit.  The bridge from that convention to a standard
random-access DLOGTIME definition remains a separate project-wide obligation.
-/

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions.Structured
open RV.Extensions.UniformTC0.Model

noncomputable section

namespace IntegerInput

variable {σ : Vocabulary} {n N : Nat}

/-- Every numeric cell in the rational layout denotes an integer literally,
with denominator one. -/
def DenominatorOne (x : Structured.FixedInput σ n N) : Prop :=
  (∀ i, (x.time i).denominator = 1) ∧
  (∀ i r j k, (x.row i r j k).denominator = 1) ∧
  (∀ v, (x.valuation v).denominator = 1)

/-- The exact validity promise for an integer fixed-slot instance. -/
def IntegerValid (x : Structured.FixedInput σ n N) : Prop :=
  x.Valid ∧ DenominatorOne x

def intTimes (x : Structured.FixedInput σ n N) : Finset Int :=
  (Finset.univ.filter fun i => x.timeActive i = true).image
    (fun i => (x.time i).numerator)

def intDataDomain (x : Structured.FixedInput σ n N) : Finset Int :=
  Finset.univ.biUnion fun i : Fin N =>
    Finset.univ.biUnion fun r : σ.Rel =>
      Finset.univ.biUnion fun j : Fin N =>
        if x.timeActive i = true ∧ x.rowActive i r j = true then
          Finset.univ.image fun k : Fin (σ.arity r) =>
            (x.row i r j k).numerator
        else ∅

def intHolds (x : Structured.FixedInput σ n N) (r : σ.Rel)
    (z : Int) (tuple : Fin (σ.arity r) → Int) : Prop :=
  ∃ i : Fin N, ∃ j : Fin N,
    x.timeActive i = true ∧ x.rowActive i r j = true ∧
      (x.time i).numerator = z ∧
      (fun k => (x.row i r j k).numerator) = tuple

/-- Decode the denominator-one view to the generalized finite integer model.
The definition is total; `IntegerValid` is checked by the total language. -/
def toIntDatabase (x : Structured.FixedInput σ n N) : IntEventDatabase σ where
  times := intTimes x
  dataDomain := intDataDomain x
  activeDomain := intTimes x ∪ intDataDomain x
  holds := intHolds x
  time_active := by
    intro z hz
    exact Finset.mem_union_left _ hz
  data_active := by
    intro z hz
    exact Finset.mem_union_right _ hz
  holds_active := by
    intro r z tuple h
    rcases h with ⟨i, j, hi, hj, hz, htuple⟩
    constructor
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hz⟩
    · intro k
      apply Finset.mem_union_right
      simp only [intDataDomain, Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ _, r, Finset.mem_univ _, j,
        Finset.mem_univ _, ?_⟩
      rw [if_pos ⟨hi, hj⟩]
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_univ _, congrFun htuple k⟩

def intValuation (x : Structured.FixedInput σ n N) : Fin n → Int :=
  fun v => (x.valuation v).numerator

end IntegerInput

/-- A total bit language for one fixed embedded LIA formula.  Bit
strings outside every valid denominator-one fixed layout are rejected. -/
def IntegerEncodedLanguage {σ : Vocabulary} {n : Nat}
    (φ : EmbeddedFormula σ (Fin n)) (bits : List Bool) : Prop :=
  ∃ (N : Nat) (x : Structured.FixedInput σ n N),
    IntegerInput.IntegerValid x ∧ x.wireEncode = bits ∧
      EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
        (IntegerInput.intValuation x) φ

/-- The strongest uniform target currently used by this development for a
fixed embedded LIA formula. -/
def IntegerFormulaUniformTC0 {σ : Vocabulary} {n : Nat}
    (φ : EmbeddedFormula σ (Fin n)) : Prop :=
  InBinaryDirectConnectionUniformTC0 (IntegerEncodedLanguage φ)

/-- Final LIA theorem obligation.  Its proof requires cut-and-residue RQC,
fixed-slot integer validation/evaluation circuits, Boolean composition, and a
timed local-query generator for the resulting indexed family. -/
def LIAUniformTC0Obligation : Prop :=
  ∀ {σ : Vocabulary} {n : Nat} (φ : EmbeddedFormula σ (Fin n)),
    IntegerFormulaUniformTC0 φ

end
end RV.Extensions.UniformTC0.LIA
