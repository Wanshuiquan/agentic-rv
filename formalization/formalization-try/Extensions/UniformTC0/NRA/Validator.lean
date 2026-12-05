module

public import Extensions.UniformTC0.NRA.Arithmetic

@[expose] public section

namespace RV.Extensions.UniformTC0.NRA

open RV.Extensions Structured Structured.Arithmetic ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

/-- Complete concrete well-formedness conditions for a raw fixed-capacity
assignment.  Timestamp distinctness compares rational values, so unreduced
representations of the same rational are correctly rejected when both slots
are active. -/
structure WellFormed (bits : RawBits σ n N) : Prop where
  cellCanonical : ∀ c, CellCanonical bits c
  uniqueQuery : UniqueQuery bits
  nonempty : ∃ i : Fin N, atWire bits (.inl i) = true
  rowOwner : ∀ (r : σ.Rel) (i j : Fin N),
    atWire bits (.inr (.inr (.inl ⟨r, i, j⟩))) = true →
      atWire bits (.inl i) = true
  queryActive : atWire bits (.inl (selectedQuery bits uniqueQuery)) = true
  timeDistinct :
    let x := decode bits cellCanonical uniqueQuery
    ∀ i j, x.timeActive i = true → x.timeActive j = true →
      (x.time i).value = (x.time j).value → i = j

theorem decoded_valid (bits : RawBits σ n N) (h : WellFormed bits) :
    (decode bits h.cellCanonical h.uniqueQuery).Valid := by
  let x := decode bits h.cellCanonical h.uniqueQuery
  refine {
    nonempty := h.nonempty
    timeFits := ?_
    timeDistinct := h.timeDistinct
    rowOwner := by
      intro i r j hij
      exact h.rowOwner r i j hij
    rowFits := ?_
    queryActive := h.queryActive
    valuationFits := ?_ }
  · intro i
    exact decode_cell_fits bits h.cellCanonical h.uniqueQuery (.inl i)
  · intro i r j k
    exact decode_cell_fits bits h.cellCanonical h.uniqueQuery
      (.inr (.inl ⟨r, i, j, k⟩))
  · intro v
    exact decode_cell_fits bits h.cellCanonical h.uniqueQuery (.inr (.inr v))

def inputAt (w : Wire σ n N) : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  .input (Fintype.equivFin (Wire σ n N) w)

def denominatorPositiveCircuit (c : RatCell σ n N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  orMany fun k : Fin N => inputAt (.inr (.inl (c, .inr (.inr k))))

def canonicalSignCircuit (c : RatCell σ n N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  or2 (.neg (inputAt (.inr (.inl (c, .inl ())))))
    (orMany fun k : Fin N => inputAt (.inr (.inl (c, .inr (.inl k)))))

def cellCanonicalCircuit (c : RatCell σ n N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  and2 (denominatorPositiveCircuit c) (canonicalSignCircuit c)

def allCellsCanonicalCircuit :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  andMany fun k : Fin (Fintype.card (RatCell σ n N)) =>
    cellCanonicalCircuit ((Fintype.equivFin (RatCell σ n N)).symm k)

def uniqueQueryCircuit : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  and2
    (.threshold N 1 fun i => inputAt (.inr (.inr (.inr i))))
    (.neg (.threshold N 2 fun i => inputAt (.inr (.inr (.inr i)))))

def nonemptyCircuit : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  orMany fun i : Fin N => inputAt (.inl i)

abbrev RowSlot (σ : Vocabulary) (N : Nat) := Σ r : σ.Rel, Fin N × Fin N

def rowOwnerCircuit : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  andMany fun k : Fin (Fintype.card (RowSlot σ N)) =>
    let p := (Fintype.equivFin (RowSlot σ N)).symm k
    or2 (.neg (inputAt (.inr (.inr (.inl p))))) (inputAt (.inl p.2.1))

def queryActiveCircuit : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  orMany fun i : Fin N =>
    and2 (inputAt (.inr (.inr (.inr i)))) (inputAt (.inl i))

def timestampDistinctPairCircuit (i j : Fin N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  if i = j then .const true
  else orMany ![.neg (inputAt (.inl i)), .neg (inputAt (.inl j)),
    .neg (timestampEquality (σ := σ) (n := n) i j)]

def timestampsDistinctCircuit : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  andMany fun k : Fin (Fintype.card (Fin N × Fin N)) =>
    let p := (Fintype.equivFin (Fin N × Fin N)).symm k
    timestampDistinctPairCircuit p.1 p.2

/-- A fixed six-way conjunction of the concrete local and arithmetic checks. -/
def validator : ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  andMany ![allCellsCanonicalCircuit, uniqueQueryCircuit, nonemptyCircuit,
    rowOwnerCircuit, queryActiveCircuit, timestampsDistinctCircuit]

@[simp] theorem eval_inputAt (bits : RawBits σ n N) (w : Wire σ n N) :
    (inputAt w).eval bits = atWire bits w := rfl

theorem binaryValue_eq_zero_iff {b : Nat} (f : Fin b → Bool) :
    binaryValue f = 0 ↔ ∀ k, f k = false := by
  constructor
  · intro h k
    have hf : f = fun _ => false := by
      apply binaryValue_injective b
      simpa [binaryValue] using h
    exact congrFun hf k
  · intro h
    simp [binaryValue, h]

theorem binaryValue_pos_iff {b : Nat} (f : Fin b → Bool) :
    0 < binaryValue f ↔ ∃ k, f k = true := by
  constructor
  · intro hp
    by_contra h
    push_neg at h
    have hz := (binaryValue_eq_zero_iff f).mpr
      (fun k => Bool.eq_false_of_not_eq_true (h k))
    omega
  · rintro ⟨k, hk⟩
    by_contra h
    have hz : binaryValue f = 0 := by omega
    have hall := (binaryValue_eq_zero_iff f).mp hz k
    simp_all

theorem eval_cellCanonicalCircuit (bits : RawBits σ n N) (c : RatCell σ n N) :
    (cellCanonicalCircuit c).eval bits = true ↔ CellCanonical bits c := by
  simp only [cellCanonicalCircuit, eval_and2, denominatorPositiveCircuit,
    eval_orMany, canonicalSignCircuit, eval_or2, ThresholdCircuit.eval,
    Bool.not_eq_true_eq_eq_false, eval_inputAt]
  change (∃ k, cellDenominatorBit bits c k = true) ∧
      (cellSign bits c = false ∨ ∃ k, cellNumeratorBit bits c k = true) ↔
    CellCanonical bits c
  rw [← binaryValue_pos_iff (cellDenominatorBit bits c)]
  constructor
  · rintro ⟨hden, hsign | hnum⟩
    · exact ⟨hden, fun _ => hsign⟩
    · refine ⟨hden, ?_⟩
      intro hz
      exfalso
      rw [cellNumeratorMagnitude, binaryValue_eq_zero_iff] at hz
      obtain ⟨k, hk⟩ := hnum
      simp [hz k] at hk
  · rintro ⟨hden, hzero⟩
    refine ⟨hden, ?_⟩
    by_cases hs : cellSign bits c = false
    · exact Or.inl hs
    · right
      rw [← binaryValue_pos_iff (cellNumeratorBit bits c)]
      by_contra hn
      have hz : binaryValue (cellNumeratorBit bits c) = 0 := by omega
      exact hs (hzero (by simpa [cellNumeratorMagnitude] using hz))

theorem eval_allCellsCanonicalCircuit (bits : RawBits σ n N) :
    allCellsCanonicalCircuit.eval bits = true ↔ ∀ c, CellCanonical bits c := by
  simp only [allCellsCanonicalCircuit, eval_andMany, eval_cellCanonicalCircuit]
  constructor
  · intro h c
    simpa using h (Fintype.equivFin (RatCell σ n N) c)
  · intro h k
    exact h _

theorem eval_uniqueQueryCircuit (bits : RawBits σ n N) :
    uniqueQueryCircuit.eval bits = true ↔ UniqueQuery bits := by
  simp only [uniqueQueryCircuit, eval_and2, ThresholdCircuit.eval,
    Bool.not_eq_true_eq_eq_false, decide_eq_true_eq, decide_eq_false_iff_not]
  change (1 ≤ ∑ i, if queryBit bits i then 1 else 0) ∧
      ¬(2 ≤ ∑ i, if queryBit bits i then 1 else 0) ↔ ∃! i, queryBit bits i = true
  simp only [Finset.sum_boole]
  let S := Finset.univ.filter fun i => queryBit bits i = true
  change (1 ≤ S.card ∧ ¬ 2 ≤ S.card) ↔ ∃! i, queryBit bits i = true
  constructor
  · rintro ⟨hone, htwo⟩
    have hc : S.card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    have hiq : queryBit bits i = true := by
      have : i ∈ S := by simp [hi]
      simpa [S] using this
    refine ⟨i, hiq, ?_⟩
    intro j hj
    have hjmem : j ∈ S := by simp [S, hj]
    rw [hi] at hjmem
    simpa using hjmem
  · rintro ⟨i, hi, hu⟩
    have hS : S = {i} := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨hu j, fun hji => hji ▸ hi⟩
    simp [hS]

theorem eval_nonemptyCircuit (bits : RawBits σ n N) :
    nonemptyCircuit.eval bits = true ↔ ∃ i, atWire bits (.inl i) = true := by
  simp [nonemptyCircuit]

theorem eval_rowOwnerCircuit (bits : RawBits σ n N) :
    rowOwnerCircuit.eval bits = true ↔
      ∀ (r : σ.Rel) (i j : Fin N),
        atWire bits (.inr (.inr (.inl ⟨r, i, j⟩))) = true →
          atWire bits (.inl i) = true := by
  simp only [rowOwnerCircuit, eval_andMany, eval_or2, ThresholdCircuit.eval,
    Bool.not_eq_true_eq_eq_false, eval_inputAt]
  constructor
  · intro h r i j hij
    have hp := h (Fintype.equivFin (RowSlot σ N) ⟨r, i, j⟩)
    simp [hij] at hp
    exact hp
  · intro h k
    rcases (Fintype.equivFin (RowSlot σ N)).symm k with ⟨r, i, j⟩
    by_cases hij : atWire bits (.inr (.inr (.inl ⟨r, i, j⟩))) = true
    · exact Or.inr (h r i j hij)
    · left
      exact Bool.eq_false_of_not_eq_true hij

theorem eval_queryActiveCircuit (bits : RawBits σ n N) (hq : UniqueQuery bits) :
    queryActiveCircuit.eval bits = true ↔
      atWire bits (.inl (selectedQuery bits hq)) = true := by
  simp only [queryActiveCircuit, eval_orMany, eval_and2, eval_inputAt]
  constructor
  · rintro ⟨i, hiq, hia⟩
    have hisel := (queryBit_iff_selected bits hq i).mp hiq
    subst i
    exact hia
  · intro ha
    exact ⟨selectedQuery bits hq, queryBit_selectedQuery bits hq, ha⟩

theorem eval_timestampDistinctPairCircuit (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits) (i j : Fin N) :
    (timestampDistinctPairCircuit (σ := σ) (n := n) i j).eval bits = true ↔
      (decode bits hcell hq).timeActive i = true →
      (decode bits hcell hq).timeActive j = true →
      ((decode bits hcell hq).time i).value =
        ((decode bits hcell hq).time j).value → i = j := by
  by_cases hij : i = j
  · subst j
    simp [timestampDistinctPairCircuit, ThresholdCircuit.eval]
  · rw [timestampDistinctPairCircuit, if_neg hij]
    simp only [eval_orMany]
    constructor
    · rintro ⟨k, hk⟩ hai haj heq
      change atWire bits (.inl i) = true at hai
      change atWire bits (.inl j) = true at haj
      fin_cases k
      · have : atWire bits (.inl i) = false := by
          simpa [inputAt, atWire, ThresholdCircuit.eval] using hk
        simp_all
      · have : atWire bits (.inl j) = false := by
          simpa [inputAt, atWire, ThresholdCircuit.eval] using hk
        simp_all
      · have heval := (timestampEquality_decode_correct bits hcell hq i j).mpr heq
        simp [ThresholdCircuit.eval, heval] at hk
    · intro himp
      by_cases hai : atWire bits (.inl i) = true
      · by_cases haj : atWire bits (.inl j) = true
        · have hne : ¬ ((decode bits hcell hq).time i).value =
              ((decode bits hcell hq).time j).value := by
            intro heq
            exact hij (himp hai haj heq)
          refine ⟨2, ?_⟩
          have hfalse :
              (timestampEquality (σ := σ) (n := n) i j).eval bits ≠ true := by
            intro ht
            exact hne ((timestampEquality_decode_correct bits hcell hq i j).mp ht)
          simp [ThresholdCircuit.eval, hfalse]
        · refine ⟨1, ?_⟩
          simpa [inputAt, atWire, ThresholdCircuit.eval] using
            Bool.eq_false_of_not_eq_true haj
      · refine ⟨0, ?_⟩
        simpa [inputAt, atWire, ThresholdCircuit.eval] using
          Bool.eq_false_of_not_eq_true hai

theorem eval_timestampsDistinctCircuit (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits) :
    timestampsDistinctCircuit.eval bits = true ↔
      let x := decode bits hcell hq
      ∀ i j, x.timeActive i = true → x.timeActive j = true →
        (x.time i).value = (x.time j).value → i = j := by
  simp only [timestampsDistinctCircuit, eval_andMany]
  constructor
  · intro h i j
    apply (eval_timestampDistinctPairCircuit bits hcell hq i j).mp
    simpa using h (Fintype.equivFin (Fin N × Fin N) (i, j))
  · intro h k
    let p := (Fintype.equivFin (Fin N × Fin N)).symm k
    exact (eval_timestampDistinctPairCircuit bits hcell hq p.1 p.2).mpr
      (h p.1 p.2)

/-- Exact validator specification on every bit assignment, including `N = 0`.
Thus invalid widths/capacities reject automatically because no unique query
selector can exist. -/
theorem validator_correct (bits : RawBits σ n N) :
    validator.eval bits = true ↔ WellFormed bits := by
  simp only [validator, eval_andMany, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · intro h
    have hc := (eval_allCellsCanonicalCircuit bits).mp (h 0)
    have hq := (eval_uniqueQueryCircuit bits).mp (h 1)
    refine {
      cellCanonical := hc
      uniqueQuery := hq
      nonempty := (eval_nonemptyCircuit bits).mp (h 2)
      rowOwner := (eval_rowOwnerCircuit bits).mp (h 3)
      queryActive := (eval_queryActiveCircuit bits hq).mp (h 4)
      timeDistinct := (eval_timestampsDistinctCircuit bits hc hq).mp (h 5) }
  · intro h
    intro k
    fin_cases k
    · exact (eval_allCellsCanonicalCircuit bits).mpr h.cellCanonical
    · exact (eval_uniqueQueryCircuit bits).mpr h.uniqueQuery
    · exact (eval_nonemptyCircuit bits).mpr h.nonempty
    · exact (eval_rowOwnerCircuit bits).mpr h.rowOwner
    · exact (eval_queryActiveCircuit bits h.uniqueQuery).mpr h.queryActive
    · exact (eval_timestampsDistinctCircuit bits h.cellCanonical h.uniqueQuery).mpr
        h.timeDistinct

end

end RV.Extensions.UniformTC0.NRA
