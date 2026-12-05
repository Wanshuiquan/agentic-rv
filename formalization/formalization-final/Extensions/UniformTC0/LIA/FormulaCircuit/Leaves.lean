module

public import Extensions.UniformTC0.LIA.AtomCircuit
public import Extensions.UniformTC0.LIA.Occurrences
public import Extensions.Structured.Completion

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

theorem refValue_occurrenceCell_of_integerValid
    (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (o : Occurrence σ N) :
    x.refValue (occurrenceRef o) =
      (cellInt x (occurrenceCell o) : Real) := by
  cases o with
  | inl i =>
      simpa [occurrenceRef, occurrenceCell] using
        refValue_cell_of_integerValid x h (.inl i)
  | inr p =>
      simpa [occurrenceRef, occurrenceCell] using
        refValue_cell_of_integerValid x h (.inr (.inl p))

theorem refValue_occurrenceCellSlot_of_integerValid
    (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (s : Fin (occurrenceCapacity σ N)) :
    x.refValue (occurrenceSlot s) =
      (cellInt x (occurrenceCellSlot s) : Real) := by
  exact refValue_occurrenceCell_of_integerValid x h
    ((Fintype.equivFin (Occurrence σ N)).symm s)

theorem mem_intDataDomain_slot_iff (x : FixedInput σ n N) (z : Int) :
    z ∈ IntegerInput.intDataDomain x ↔
      ∃ s : Fin (occurrenceCapacity σ N),
        dataSlotActive x s ∧ cellInt x (occurrenceCellSlot s) = z := by
  rw [mem_intDataDomain_iff]
  constructor
  · rintro ⟨r, i, j, k, hi, hj, hz⟩
    let o : Occurrence σ N := .inr ⟨r, i, j, k⟩
    let s : Fin (occurrenceCapacity σ N) := Fintype.equivFin (Occurrence σ N) o
    refine ⟨s, ?_, ?_⟩
    · simp [s, o, dataSlotActive, dataOccurrenceActive, hi, hj]
    · have hso : (Fintype.equivFin (Occurrence σ N)).symm s = o := by
        simp [s]
      unfold cellInt occurrenceCellSlot
      rw [hso]
      simpa [o, occurrenceCell, FixedInput.cell] using hz
  · rintro ⟨s, hs, hz⟩
    generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o at hs hz
    cases o with
    | inl i => simp [dataSlotActive, dataOccurrenceActive, ho] at hs
    | inr p =>
        obtain ⟨r, i, j, k⟩ := p
        simp only [dataSlotActive, ho, dataOccurrenceActive] at hs
        unfold cellInt occurrenceCellSlot at hz
        rw [ho] at hz
        change (x.row i r j k).numerator = z at hz
        exact ⟨r, i, j, k, hs.1, hs.2, hz⟩

theorem eval_integerTimeLeaf
    (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (q : RatCell σ n N) :
    (timeLeaf rationalEquality (.inl q)).eval x.wireBits = true ↔
      cellInt x q ∈ IntegerInput.intTimes x := by
  rw [eval_timeLeaf rationalEquality rationalEquality_spec x h.1 (.inl q)]
  rw [x.refValue_mem_times_iff h.1 (.inl q), mem_intTimes_iff]
  apply exists_congr
  intro i
  apply and_congr Iff.rfl
  rw [refValue_occurrenceCell_of_integerValid x h (.inl i),
    refValue_cell_of_integerValid x h q]
  norm_cast

theorem eval_integerDataLeaf
    (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (q : RatCell σ n N) :
    (dataLeaf rationalEquality (.inl q)).eval x.wireBits = true ↔
      cellInt x q ∈ IntegerInput.intDataDomain x := by
  rw [eval_dataLeaf rationalEquality rationalEquality_spec x h.1 (.inl q)]
  rw [x.refValue_mem_dataDomain_iff h.1 (.inl q),
    mem_intDataDomain_slot_iff]
  apply exists_congr
  intro s
  apply and_congr Iff.rfl
  rw [refValue_occurrenceCellSlot_of_integerValid x h s,
    refValue_cell_of_integerValid x h q]
  norm_cast

theorem eval_integerRelationLeaf
    (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (r : σ.Rel) (z : RatCell σ n N)
    (xs : Fin (σ.arity r) → RatCell σ n N) :
    (relationLeaf rationalEquality r (.inl z) (fun k => .inl (xs k))).eval
        x.wireBits = true ↔
      IntegerInput.intHolds x r (cellInt x z) (fun k => cellInt x (xs k)) := by
  rw [eval_relationLeaf rationalEquality rationalEquality_spec x h.1 r
    (.inl z) (fun k => .inl (xs k))]
  rw [x.holds_refValue_iff h.1 r (.inl z) (fun k => .inl (xs k))]
  unfold IntegerInput.intHolds
  constructor
  · rintro ⟨i, hi, hiz, j, hj, hrow⟩
    refine ⟨i, j, hi, hj, ?_, ?_⟩
    · have := hiz
      rw [refValue_occurrenceCell_of_integerValid x h (.inl i),
        refValue_cell_of_integerValid x h z] at this
      exact_mod_cast this
    · funext k
      have hk := hrow k
      rw [refValue_occurrenceCell_of_integerValid x h (.inr ⟨r, i, j, k⟩),
        refValue_cell_of_integerValid x h (xs k)] at hk
      exact_mod_cast hk
  · rintro ⟨i, j, hi, hj, hiz, hrow⟩
    refine ⟨i, hi, ?_, j, hj, ?_⟩
    · rw [refValue_occurrenceCell_of_integerValid x h (.inl i),
        refValue_cell_of_integerValid x h z]
      exact_mod_cast hiz
    · intro k
      rw [refValue_occurrenceCell_of_integerValid x h (.inr ⟨r, i, j, k⟩),
        refValue_cell_of_integerValid x h (xs k)]
      exact_mod_cast congrFun hrow k

/-- Concrete integer leaf dispatcher consumed by finite expansion. -/
noncomputable def integerLeaf :
    IndexedAtom σ (RatCell σ n N) (occurrenceCapacity σ N) →
      StructuredCircuit σ n N
  | .arith a => cellAtomCircuitOfFintype a id
  | .rel r z xs => relationLeaf rationalEquality r (.inl z) (fun k => .inl (xs k))
  | .time q => timeLeaf rationalEquality (.inl q)
  | .data q => dataLeaf rationalEquality (.inl q)
  | .active i => occurrenceActiveCircuit i

theorem eval_integerLeaf
    (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (a : IndexedAtom σ (RatCell σ n N) (occurrenceCapacity σ N)) :
    (integerLeaf a).eval x.wireBits = true ↔
      IndexedAtom.Holds (IntegerInput.toIntDatabase x) (cellInt x)
        (occurrenceSlotActive x) a := by
  cases a with
  | arith a =>
      simpa [integerLeaf, IndexedAtom.Holds] using
        (cellAtomCircuitOfFintype_correct a id x h)
  | rel r z xs =>
      simpa [integerLeaf, IndexedAtom.Holds, IntegerInput.toIntDatabase] using
        (eval_integerRelationLeaf x h r z xs)
  | time q =>
      simpa [integerLeaf, IndexedAtom.Holds, IntegerInput.toIntDatabase] using eval_integerTimeLeaf x h q
  | data q =>
      simpa [integerLeaf, IndexedAtom.Holds, IntegerInput.toIntDatabase] using eval_integerDataLeaf x h q
  | active i =>
      simpa [integerLeaf, IndexedAtom.Holds] using
        (eval_occurrenceActiveCircuit (x := x) i)

end
end RV.Extensions.UniformTC0.LIA

