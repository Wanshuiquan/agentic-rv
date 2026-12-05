module

public import Extensions.Structured.FiniteExpansion
public import Extensions.Structured.Wires

@[expose] public section

/-!
# Fixed occurrence slots for the structured encoding

The active domain of a decoded input consists exactly of active timestamp
cells and coordinates of active relation rows.  This file gives that finite
family a static type, embeds it into `ValueRef`, and proves the coverage
hypothesis required by `FiniteExpansion`.

Free-variable cells are deliberately absent: a supplied valuation need not
belong to the active domain.  The dynamic query reference is absent as well;
validity makes it an alias of an already active timestamp cell.
-/

namespace RV.Extensions.Structured

open RV.Extensions

/-- Static timestamp and active-row-coordinate occurrences. -/
abbrev Occurrence (σ : Vocabulary) (N : Nat) :=
  Fin N ⊕ (Σ r : σ.Rel, Fin N × Fin N × Fin (σ.arity r))

/-- The physical numeric cell denoted by an occurrence. -/
def occurrenceRef {σ : Vocabulary} {n N : Nat} :
    Occurrence σ N → ValueRef σ n N
  | .inl i => .inl (.inl i)
  | .inr p => .inl (.inr (.inl p))

/-- References for the free valuation and the distinguished query-time
variable used by the collapsed formula. -/
def environmentRef {σ : Vocabulary} {n N : Nat} :
    Option (Fin n) → ValueRef σ n N
  | none => .inr ()
  | some v => .inl (.inr (.inr v))

namespace FixedInput

variable {σ : Vocabulary} {n N : Nat}

/-- Padding activity for an occurrence.  Coordinates additionally require
their owning timestamp to be active, even before `Valid.rowOwner` is used. -/
def occurrenceActive (x : FixedInput σ n N) : Occurrence σ N → Prop
  | .inl i => x.timeActive i = true
  | .inr ⟨r, i, j, _k⟩ =>
      x.timeActive i = true ∧ x.rowActive i r j = true

@[simp] theorem refValue_occurrenceRef_time
    (x : FixedInput σ n N) (i : Fin N) :
    x.refValue (occurrenceRef (n := n) (Sum.inl i)) = (x.time i).value := by
  rfl

@[simp] theorem refValue_occurrenceRef_row
    (x : FixedInput σ n N) (r : σ.Rel) (i j : Fin N)
    (k : Fin (σ.arity r)) :
    x.refValue (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩)) =
      (x.row i r j k).value := by
  rfl

@[simp] theorem occurrenceActive_time
    (x : FixedInput σ n N) (i : Fin N) :
    x.occurrenceActive (Sum.inl i) ↔ x.timeActive i = true := by
  rfl

@[simp] theorem occurrenceActive_row
    (x : FixedInput σ n N) (r : σ.Rel) (i j : Fin N)
    (k : Fin (σ.arity r)) :
    x.occurrenceActive (Sum.inr ⟨r, i, j, k⟩) ↔
      x.timeActive i = true ∧ x.rowActive i r j = true := by
  rfl

@[simp] theorem refValue_environmentRef
    (x : FixedInput σ n N) (v : Option (Fin n)) :
    x.refValue (environmentRef (σ := σ) (N := N) v) =
      extend x.realValuation x.queryTime v := by
  cases v <;> rfl

/-- Membership in the decoded timestamp set, stated directly in terms of a
fixed timestamp cell. -/
theorem mem_times_iff (x : FixedInput σ n N) (z : ℝ) :
    z ∈ x.times ↔
      ∃ i : Fin N, x.timeActive i = true ∧ (x.time i).value = z := by
  simp [times]

/-- Membership in one decoded relation is witnessed by a fixed active row
slot at an active timestamp cell. -/
theorem mem_facts_iff (x : FixedInput σ n N) (t : ℝ) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) :
    a ∈ x.facts t r ↔
      ∃ i : Fin N, x.timeActive i = true ∧ (x.time i).value = t ∧
        ∃ j : Fin N, x.rowActive i r j = true ∧
          a = (fun k => ((x.row i r j k).value : ℝ)) := by
  simp [facts, and_assoc]

/-- Exact occurrence description of the decoded active domain. -/
theorem mem_toEvent_activeDomain_iff (x : FixedInput σ n N) (h : x.Valid)
    (z : ℝ) :
    z ∈ (x.toEvent h).activeDomain ↔
      ∃ o : Occurrence σ N,
        x.occurrenceActive o ∧ x.refValue (occurrenceRef (n := n) o) = z := by
  rw [mem_activeDomain]
  constructor
  · rintro (ht | hd)
    · obtain ⟨i, hi, hz⟩ := (mem_times_iff x z).mp ht
      exact ⟨.inl i, hi, hz⟩
    · rw [mem_dataDomain] at hd
      obtain ⟨t, ht, r, a, ha, k, hk⟩ := hd
      obtain ⟨i, hi, hit, j, hj, hrow⟩ := (mem_facts_iff x t r a).mp ha
      refine ⟨.inr ⟨r, i, j, k⟩, ⟨hi, hj⟩, ?_⟩
      calc
        x.refValue (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩)) =
            ((x.row i r j k).value : ℝ) :=
          refValue_occurrenceRef_row x r i j k
        _ = a k := (congrFun hrow k).symm
        _ = z := hk
  · rintro ⟨o, ho, hz⟩
    cases o with
    | inl i =>
        left
        exact (mem_times_iff x z).mpr ⟨i, ho, hz⟩
    | inr p =>
        obtain ⟨r, i, j, k⟩ := p
        right
        rw [mem_dataDomain]
        refine ⟨(x.time i).value, ?_, r,
          (fun l => ((x.row i r j l).value : ℝ)), ?_, k, hz⟩
        · exact (mem_times_iff x _).mpr ⟨i, ho.1, rfl⟩
        · exact (mem_facts_iff x _ r _).mpr
            ⟨i, ho.1, rfl, j, ho.2, rfl⟩

end FixedInput

/-- Number of statically available occurrence slots. -/
abbrev occurrenceCapacity (σ : Vocabulary) (N : Nat) : Nat :=
  Fintype.card (Occurrence σ N)

/-- Exact slot count: one timestamp occurrence per time cell and one
occurrence per coordinate of every rectangular row cell. -/
theorem occurrenceCapacity_eq (σ : Vocabulary) (N : Nat) :
    occurrenceCapacity σ N =
      N + ∑ r : σ.Rel, N * N * σ.arity r := by
  simp [occurrenceCapacity, Occurrence]
  ring

/-- Fixed enumeration of occurrence references by a finite slot index. -/
noncomputable def occurrenceSlot {σ : Vocabulary} {n N : Nat} :
    Fin (occurrenceCapacity σ N) → ValueRef σ n N :=
  fun i => occurrenceRef ((Fintype.equivFin (Occurrence σ N)).symm i)

/-- Input-dependent activity predicate on the fixed occurrence indices. -/
noncomputable def occurrenceSlotActive {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) : Fin (occurrenceCapacity σ N) → Prop :=
  fun i => x.occurrenceActive ((Fintype.equivFin (Occurrence σ N)).symm i)

/-- The fixed occurrence enumeration supplies exactly the active domain of
the decoded event sequence.  Duplicated real values are harmless. -/
theorem FixedInput.coversActiveDomain
    (x : FixedInput σ n N) (h : x.Valid) :
    FiniteExpansion.CoversActiveDomain (x.toEvent h) x.refValue
      (occurrenceSlot (σ := σ) (n := n) (N := N))
      (occurrenceSlotActive x) := by
  intro z
  rw [x.mem_toEvent_activeDomain_iff h z]
  constructor
  · rintro ⟨o, ho, hz⟩
    let i : Fin (occurrenceCapacity σ N) :=
      Fintype.equivFin (Occurrence σ N) o
    exact ⟨i, by simpa [i, occurrenceSlotActive],
      by simpa [i, occurrenceSlot] using hz⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨(Fintype.equivFin (Occurrence σ N)).symm i,
      by simpa [occurrenceSlotActive] using hi,
      by simpa [occurrenceSlot] using hz⟩

end RV.Extensions.Structured
