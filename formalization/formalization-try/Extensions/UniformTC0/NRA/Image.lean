module

public import Extensions.UniformTC0.NRA.Validator

@[expose] public section

namespace RV.Extensions.UniformTC0.NRA

open RV.Extensions Structured Structured.Arithmetic ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

@[simp] theorem atWire_wireBits (x : FixedInput σ n N) (w : Wire σ n N) :
    atWire x.wireBits w = x.wireValue w := by
  simp [atWire]

theorem cellNumeratorMagnitude_wireBits (x : FixedInput σ n N)
    (c : RatCell σ n N) (hf : Fits N (x.cell c)) :
    cellNumeratorMagnitude x.wireBits c = (x.cell c).numerator.natAbs := by
  have hbits : cellNumeratorBit x.wireBits c =
      fun k => rationalBit (x.cell c) (.inr (.inl k)) := by
    funext k
    simp [cellNumeratorBit, atWire, FixedInput.wireBits, FixedInput.wireValue]
  rw [cellNumeratorMagnitude, hbits]
  exact binaryValue_rationalBit_num (x.cell c) hf

theorem cellDenominator_wireBits (x : FixedInput σ n N)
    (c : RatCell σ n N) (hf : Fits N (x.cell c)) :
    cellDenominator x.wireBits c = (x.cell c).denominator := by
  have hbits : cellDenominatorBit x.wireBits c =
      fun k => rationalBit (x.cell c) (.inr (.inr k)) := by
    funext k
    simp [cellDenominatorBit, atWire, FixedInput.wireBits, FixedInput.wireValue]
  rw [cellDenominator, hbits]
  exact binaryValue_rationalBit_den (x.cell c) hf

theorem cellCanonical_wireBits (x : FixedInput σ n N)
    (c : RatCell σ n N) (hf : Fits N (x.cell c)) :
    CellCanonical x.wireBits c := by
  refine ⟨?_, ?_⟩
  · rw [cellDenominator_wireBits x c hf]
    exact (x.cell c).positive
  · intro hz
    rw [cellNumeratorMagnitude_wireBits x c hf] at hz
    have hn : (x.cell c).numerator = 0 := Int.natAbs_eq_zero.mp hz
    simp [cellSign, atWire, FixedInput.wireBits, FixedInput.wireValue,
      rationalBit, hn]

theorem uniqueQuery_wireBits (x : FixedInput σ n N) : UniqueQuery x.wireBits := by
  refine ⟨x.query, ?_, ?_⟩
  · simp [queryBit, atWire, FixedInput.wireBits, FixedInput.wireValue]
  · intro i hi
    simpa [queryBit, atWire, FixedInput.wireBits, FixedInput.wireValue] using hi

theorem selectedQuery_wireBits (x : FixedInput σ n N) :
    selectedQuery x.wireBits (uniqueQuery_wireBits x) = x.query := by
  exact ((Classical.choose_spec (uniqueQuery_wireBits x)).2 x.query (by
    simp [queryBit, atWire, FixedInput.wireBits, FixedInput.wireValue])).symm

theorem binaryRat_eq_of_fields {p q : BinaryRat}
    (hn : p.numerator = q.numerator) (hd : p.denominator = q.denominator) :
    p = q := by
  cases p
  cases q
  simp_all

theorem decodeCell_wireBits (x : FixedInput σ n N) (c : RatCell σ n N)
    (hf : Fits N (x.cell c)) :
    decodeCell x.wireBits c (cellCanonical_wireBits x c hf).1 = x.cell c := by
  apply binaryRat_eq_of_fields
  · simp only [decodeCell, cellNumerator]
    rw [cellNumeratorMagnitude_wireBits x c hf]
    cases hn : (x.cell c).numerator with
    | ofNat a =>
      simp [cellSign, atWire, FixedInput.wireBits, FixedInput.wireValue,
        rationalBit, hn]
    | negSucc a =>
      simp [cellSign, atWire, FixedInput.wireBits, FixedInput.wireValue,
        rationalBit, hn]
      omega
  · exact cellDenominator_wireBits x c hf

theorem fixedInput_eq_of_fields {a b : FixedInput σ n N}
    (hta : a.timeActive = b.timeActive) (ht : a.time = b.time)
    (hra : a.rowActive = b.rowActive) (hr : a.row = b.row)
    (hq : a.query = b.query) (hv : a.valuation = b.valuation) : a = b := by
  cases a
  cases b
  simp_all

theorem decode_wireBits_eq (x : FixedInput σ n N) (h : x.Valid) :
    decode x.wireBits (fun c => cellCanonical_wireBits x c (x.cell_fits h c))
      (uniqueQuery_wireBits x) = x := by
  apply fixedInput_eq_of_fields
  · funext i
    simp [decode, atWire, FixedInput.wireBits, FixedInput.wireValue]
  · funext i
    exact decodeCell_wireBits x (.inl i) (h.timeFits i)
  · funext i r j
    simp [decode, atWire, FixedInput.wireBits, FixedInput.wireValue]
  · funext i r j k
    exact decodeCell_wireBits x (.inr (.inl ⟨r, i, j, k⟩)) (h.rowFits i r j k)
  · exact selectedQuery_wireBits x
  · funext v
    exact decodeCell_wireBits x (.inr (.inr v)) (h.valuationFits v)

theorem wellFormed_wireBits (x : FixedInput σ n N) (h : x.Valid) :
    WellFormed x.wireBits := by
  let hc : ∀ c, CellCanonical x.wireBits c :=
    fun c => cellCanonical_wireBits x c (x.cell_fits h c)
  let hq : UniqueQuery x.wireBits := uniqueQuery_wireBits x
  have hdecode : decode x.wireBits hc hq = x := by
    simpa [hc, hq] using decode_wireBits_eq x h
  refine {
    cellCanonical := hc
    uniqueQuery := hq
    nonempty := ?_
    rowOwner := ?_
    queryActive := ?_
    timeDistinct := ?_ }
  · obtain ⟨i, hi⟩ := h.nonempty
    exact ⟨i, by simpa [atWire, FixedInput.wireBits, FixedInput.wireValue] using hi⟩
  · intro r i j hij
    have hr : x.rowActive i r j = true := by
      simpa [atWire, FixedInput.wireBits, FixedInput.wireValue] using hij
    have ha := h.rowOwner i r j hr
    simpa [atWire, FixedInput.wireBits, FixedInput.wireValue] using ha
  · rw [selectedQuery_wireBits]
    simpa [atWire, FixedInput.wireBits, FixedInput.wireValue] using h.queryActive
  · rw [hdecode]
    exact h.timeDistinct

/-- Exact characterization by a semantic image, derived from the concrete
validator rather than assumed as an oracle. -/
theorem validator_iff_valid_image (bits : RawBits σ n N) :
    validator.eval bits = true ↔
      ∃ x : FixedInput σ n N, x.Valid ∧ x.wireBits = bits := by
  constructor
  · intro hv
    let h := (validator_correct bits).mp hv
    let x := decode bits h.cellCanonical h.uniqueQuery
    exact ⟨x, decoded_valid bits h, decode_wireBits bits h.cellCanonical h.uniqueQuery⟩
  · rintro ⟨x, hx, rfl⟩
    exact (validator_correct x.wireBits).mpr (wellFormed_wireBits x hx)

end

end RV.Extensions.UniformTC0.NRA
