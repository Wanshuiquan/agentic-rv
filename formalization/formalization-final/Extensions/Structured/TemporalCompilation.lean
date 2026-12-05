module

public import Extensions.RQC.Collapse
public import Extensions.Structured.Occurrences
public import Extensions.Structured.Targets

@[expose] public section

/-!
# Temporal semantics to a fixed finite expansion

The checked RQC theorem first chooses an `OnlyAdom` formula from the temporal
formula alone.  This module then expands that formula over a fixed padded slot
layout.  The generated identifiers and formula tree remain independent of the
event sequence, slot values, and validity flags.

No arithmetic or relation circuit is assumed here.  Those obligations are the
indexed atomic leaves exposed by `FiniteExpansion.expand`.
-/

namespace RV.Extensions.Structured.TemporalCompilation

open RV.Extensions
open FiniteDomainFormula
open FiniteExpansion

variable {σ : Vocabulary} {V Ref : Type} {capacity : Nat}

/-- Compose any semantic final-core theorem with the fixed finite expansion.
The collapsed formula is selected before `M`, `value`, `active`, `ν`, and `t`.
The fixed layout (`slot` and `ρ`) contains only reference identifiers. -/
theorem of_finalCore
    (hcore : FinalCoreStatement σ) (φ : MFOLTL σ V)
    (slot : Fin capacity → Ref) (ρ : Option V → Ref) :
    ∃ (χ : FOFormula σ (Option V)), ∃ (hχ : OnlyAdom χ),
      logicalDepth (expand slot χ ρ) ≤ expansionDepth χ ∧
      sizeBudget (expand slot χ ρ) ≤
        (capacity + 4) ^ (expansionDepth χ + 1) ∧
      ∀ (M : EventSequence σ) (value : Ref → ℝ)
        (active : Fin capacity → Prop) (ν : V → ℝ) (t : ℝ),
        CoversActiveDomain M value slot active →
        (∀ v, value (ρ v) = extend ν t v) →
        t ∈ M.times →
        (FiniteDomainFormula.Holds (IndexedAtom.Holds M value active)
          (expand slot χ ρ) ↔
          TemporalFormula.sat M t ν φ.val) := by
  obtain ⟨χ, hχ, hsem⟩ := hcore V φ
  refine ⟨χ, hχ, logicalDepth_expand_le slot hχ ρ,
    sizeBudget_expand_le slot hχ ρ, ?_⟩
  intro M value active ν t hcover href ht
  have href' : (fun v => value (ρ v)) = extend ν t := funext href
  calc
    FiniteDomainFormula.Holds (IndexedAtom.Holds M value active)
        (expand slot χ ρ) ↔
        FOFormula.sat M 0 (fun v => value (ρ v)) χ :=
      expand_correct M value slot active hcover hχ ρ
    _ ↔ FOFormula.sat M 0 (extend ν t) χ := by rw [href']
    _ ↔ TemporalFormula.sat M t ν φ.val := (hsem M ν t ht).symm

/-- Unconditional semantic package using the checked real-field RQC compiler. -/
theorem compile
    (φ : MFOLTL σ V) (slot : Fin capacity → Ref) (ρ : Option V → Ref) :
    ∃ (χ : FOFormula σ (Option V)), ∃ (hχ : OnlyAdom χ),
      logicalDepth (expand slot χ ρ) ≤ expansionDepth χ ∧
      sizeBudget (expand slot χ ρ) ≤
        (capacity + 4) ^ (expansionDepth χ + 1) ∧
      ∀ (M : EventSequence σ) (value : Ref → ℝ)
        (active : Fin capacity → Prop) (ν : V → ℝ) (t : ℝ),
        CoversActiveDomain M value slot active →
        (∀ v, value (ρ v) = extend ν t v) →
        t ∈ M.times →
        (FiniteDomainFormula.Holds (IndexedAtom.Holds M value active)
          (expand slot χ ρ) ↔
          TemporalFormula.sat M t ν φ.val) :=
  of_finalCore (RQC.finalCore σ) φ slot ρ

/-- Specialize the semantic compiler to the actual fixed-position input
layout.  The generated finite formula and all its atom identifiers depend on
`N`, the vocabulary, and the source syntax, but never on an input value or
activity mask. -/
theorem compileFixed (φ : MFOLTL σ (Fin n)) (N : Nat) :
    ∃ (χ : FOFormula σ (Option (Fin n))), ∃ (hχ : OnlyAdom χ),
      logicalDepth
          (expand (occurrenceSlot (σ := σ) (n := n) (N := N)) χ
            (environmentRef (σ := σ) (N := N))) ≤
        expansionDepth χ ∧
      sizeBudget
          (expand (occurrenceSlot (σ := σ) (n := n) (N := N)) χ
            (environmentRef (σ := σ) (N := N))) ≤
        (occurrenceCapacity σ N + 4) ^ (expansionDepth χ + 1) ∧
      ∀ (x : FixedInput σ n N) (hx : x.Valid),
        FiniteDomainFormula.Holds
            (IndexedAtom.Holds (x.toEvent hx) x.refValue
              (occurrenceSlotActive x))
            (expand (occurrenceSlot (σ := σ) (n := n) (N := N)) χ
              (environmentRef (σ := σ) (N := N))) ↔
          TemporalFormula.sat (x.toEvent hx) x.queryTime
            x.realValuation φ.val := by
  obtain ⟨χ, hχ, hdepth, hsize, hsem⟩ :=
    TemporalCompilation.compile φ
      (occurrenceSlot (σ := σ) (n := n) (N := N))
      (environmentRef (σ := σ) (N := N))
  refine ⟨χ, hχ, hdepth, hsize, ?_⟩
  intro x hx
  exact hsem (x.toEvent hx) x.refValue (occurrenceSlotActive x)
    x.realValuation x.queryTime (x.coversActiveDomain hx)
    (fun v => x.refValue_environmentRef v) (x.queryTime_mem_times hx)

/-- The manuscript-level structured temporal bound follows from the checked
semantic core and exactly the active-domain FO circuit obligation.  Correctness
is required only for typed valid inputs, matching `StructuredDataTC0Statement`;
no malformed-string recognizer is introduced here. -/
theorem structuredDataTC0_of_core_and_adomFO
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (hcore : FinalCoreStatement σ)
    (hcircuit : StructuredAdomFODataTC0Statement σ order) :
    StructuredDataTC0Statement σ order := by
  intro n φ
  obtain ⟨ψ, hψ, heq⟩ := hcore (Fin n) φ
  obtain ⟨d, k, c, hc, family⟩ := hcircuit n ψ hψ
  refine ⟨d, k, c, hc, ?_⟩
  intro N
  obtain ⟨C, hdepth, hsize, hcorrect⟩ := family N
  refine ⟨C, hdepth, hsize, ?_⟩
  intro x hx
  exact (hcorrect x hx).trans
    (heq (x.toEvent hx) x.realValuation x.queryTime
      (x.queryTime_mem_times hx)).symm

/-- Final structured data-complexity composition.  The only remaining premise
is the explicit valid-input circuit construction for active-domain FO. -/
theorem structuredDataTC0_of_adomFO
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (hcircuit : StructuredAdomFODataTC0Statement σ order) :
    StructuredDataTC0Statement σ order :=
  structuredDataTC0_of_core_and_adomFO order (RQC.finalCore σ) hcircuit

end RV.Extensions.Structured.TemporalCompilation
