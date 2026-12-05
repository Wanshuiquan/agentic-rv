module

public import Extensions.UniformTC0.LIA.FiniteExpansion
public import Extensions.UniformTC0.LIA.FixedInputTarget
public import Extensions.Structured.Occurrences

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

/-- Physical cells enumerating timestamps and payload occurrences only. -/
def occurrenceCell : Occurrence σ N → RatCell σ n N
  | .inl i => .inl i
  | .inr p => .inr (.inl p)

def occurrenceCellSlot : Fin (occurrenceCapacity σ N) → RatCell σ n N :=
  fun i => occurrenceCell ((Fintype.equivFin (Occurrence σ N)).symm i)

theorem mem_intTimes_iff (x : FixedInput σ n N) (z : Int) :
    z ∈ IntegerInput.intTimes x ↔
      ∃ i : Fin N, x.timeActive i = true ∧ (x.time i).numerator = z := by
  simp [IntegerInput.intTimes]

theorem mem_intDataDomain_iff (x : FixedInput σ n N) (z : Int) :
    z ∈ IntegerInput.intDataDomain x ↔
      ∃ (r : σ.Rel) (i j : Fin N) (k : Fin (σ.arity r)),
        x.timeActive i = true ∧ x.rowActive i r j = true ∧
          (x.row i r j k).numerator = z := by
  simp only [IntegerInput.intDataDomain, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, r, j, hz⟩
    split_ifs at hz with h
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hz
      exact ⟨r, i, j, k, h.1, h.2, hk⟩
    · simp at hz
  · rintro ⟨r, i, j, k, hi, hj, hk⟩
    refine ⟨i, r, j, ?_⟩
    rw [if_pos ⟨hi, hj⟩]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩

theorem mem_intActiveDomain_iff (x : FixedInput σ n N) (z : Int) :
    z ∈ (IntegerInput.toIntDatabase x).activeDomain ↔
      ∃ o : Occurrence σ N, x.occurrenceActive o ∧
        (x.cell (occurrenceCell o)).numerator = z := by
  change z ∈ IntegerInput.intTimes x ∪ IntegerInput.intDataDomain x ↔ _
  rw [Finset.mem_union, mem_intTimes_iff, mem_intDataDomain_iff]
  constructor
  · rintro (⟨i, hi, hz⟩ | ⟨r, i, j, k, hi, hj, hz⟩)
    · exact ⟨.inl i, hi, hz⟩
    · exact ⟨.inr ⟨r,i,j,k⟩, ⟨hi,hj⟩, hz⟩
  · rintro ⟨o, ho, hz⟩
    rcases o with i | ⟨r,i,j,k⟩
    · exact Or.inl ⟨i, ho, hz⟩
    · exact Or.inr ⟨r,i,j,k,ho.1,ho.2,hz⟩

/-- Coverage holds even before validity; activity bits choose the exact
integer database occurrences and never add free-valuation cells. -/
theorem coversIntegerActiveDomain (x : FixedInput σ n N) :
    FiniteExpansion.CoversActiveDomain (IntegerInput.toIntDatabase x)
      (fun c => (x.cell c).numerator)
      (occurrenceCellSlot (σ := σ) (n := n) (N := N))
      (occurrenceSlotActive x) := by
  intro z
  rw [mem_intActiveDomain_iff]
  constructor
  · rintro ⟨o, ho, hz⟩
    refine ⟨(Fintype.equivFin (Occurrence σ N)) o, ?_, ?_⟩
    · simpa [occurrenceSlotActive] using ho
    · simpa [occurrenceCellSlot] using hz
  · rintro ⟨i, hi, hz⟩
    exact ⟨(Fintype.equivFin (Occurrence σ N)).symm i, hi, hz⟩

end
end RV.Extensions.UniformTC0.LIA
