module

public import Extensions.Structured.NumericWires

@[expose] public section

/-!
# Total decoding of the fixed-capacity NRA layout

This decoder operates on every assignment to the public tagged wire type.  Its
side conditions are elementary properties of those bits: positive
denominators, canonical signs for zero, and a unique query selector.  No
semantic answer bit and no lowest-terms test occurs here.
-/

namespace RV.Extensions.UniformTC0.NRA

open RV.Extensions Structured Structured.Arithmetic

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

abbrev RawBits (σ : Vocabulary) (n N : Nat) :=
  Fin (Fintype.card (Structured.Wire σ n N)) → Bool

def atWire (bits : RawBits σ n N) (w : Structured.Wire σ n N) : Bool :=
  bits (Fintype.equivFin (Structured.Wire σ n N) w)

def cellSign (bits : RawBits σ n N) (c : Structured.RatCell σ n N) : Bool :=
  atWire bits (.inr (.inl (c, .inl ())))

def cellNumeratorBit (bits : RawBits σ n N) (c : Structured.RatCell σ n N)
    (k : Fin N) : Bool :=
  atWire bits (.inr (.inl (c, .inr (.inl k))))

def cellDenominatorBit (bits : RawBits σ n N) (c : Structured.RatCell σ n N)
    (k : Fin N) : Bool :=
  atWire bits (.inr (.inl (c, .inr (.inr k))))

def cellNumeratorMagnitude (bits : RawBits σ n N)
    (c : Structured.RatCell σ n N) : Nat :=
  binaryValue (cellNumeratorBit bits c)

def cellDenominator (bits : RawBits σ n N)
    (c : Structured.RatCell σ n N) : Nat :=
  binaryValue (cellDenominatorBit bits c)

def cellNumerator (bits : RawBits σ n N)
    (c : Structured.RatCell σ n N) : Int :=
  if cellSign bits c then -Int.ofNat (cellNumeratorMagnitude bits c)
  else Int.ofNat (cellNumeratorMagnitude bits c)

/-- The two genuinely malformed rational-cell cases.  Fractions need not be
reduced. -/
def CellCanonical (bits : RawBits σ n N) (c : Structured.RatCell σ n N) : Prop :=
  0 < cellDenominator bits c ∧
    (cellNumeratorMagnitude bits c = 0 → cellSign bits c = false)

def decodeCell (bits : RawBits σ n N) (c : Structured.RatCell σ n N)
    (hden : 0 < cellDenominator bits c) : BinaryRat where
  numerator := cellNumerator bits c
  denominator := cellDenominator bits c
  positive := hden

theorem testBit_binaryValue {b : Nat} (f : Fin b → Bool) :
    (fun k : Fin b => (binaryValue f).testBit k.val) = f := by
  apply binaryValue_injective b
  rw [binaryValue_testBit b (binaryValue f) (binaryValue_lt f)]

@[simp] theorem decodeCell_denominator (bits : RawBits σ n N)
    (c : Structured.RatCell σ n N) (hden) :
    (decodeCell bits c hden).denominator = cellDenominator bits c := rfl

@[simp] theorem decodeCell_numerator_natAbs (bits : RawBits σ n N)
    (c : Structured.RatCell σ n N) (hden) :
    (decodeCell bits c hden).numerator.natAbs = cellNumeratorMagnitude bits c := by
  simp only [decodeCell, cellNumerator]
  split <;> simp

theorem decodeCell_fits (bits : RawBits σ n N)
    (c : Structured.RatCell σ n N) (hden) :
    Structured.Fits N (decodeCell bits c hden) := by
  constructor
  · rw [decodeCell_numerator_natAbs, cellNumeratorMagnitude,
      Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (binaryValue_lt (cellNumeratorBit bits c))
  · rw [decodeCell_denominator, cellDenominator, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (binaryValue_lt (cellDenominatorBit bits c))

theorem rationalBit_decodeCell (bits : RawBits σ n N)
    (c : Structured.RatCell σ n N) (h : CellCanonical bits c)
    (b : Structured.RatWire N) :
    Structured.rationalBit (decodeCell bits c h.1) b =
      atWire bits (.inr (.inl (c, b))) := by
  rcases b with u | (k | k)
  · rcases u with ⟨⟩
    change decide (cellNumerator bits c < 0) = cellSign bits c
    by_cases hs : cellSign bits c = true
    · have hm : cellNumeratorMagnitude bits c ≠ 0 := by
        intro hz
        have := h.2 hz
        simp_all
      have hmpos : 0 < cellNumeratorMagnitude bits c := Nat.pos_of_ne_zero hm
      simp [cellNumerator, hs, hmpos]
    · have hs' : cellSign bits c = false := Bool.eq_false_of_not_eq_true hs
      simp [cellNumerator, hs']
  · simp only [Structured.rationalBit, decodeCell_numerator_natAbs,
      cellNumeratorMagnitude]
    have hb := congrFun (testBit_binaryValue (cellNumeratorBit bits c)) k
    simpa [cellNumeratorBit] using hb
  · simp only [Structured.rationalBit, decodeCell_denominator, cellDenominator]
    have hb := congrFun (testBit_binaryValue (cellDenominatorBit bits c)) k
    simpa [cellDenominatorBit] using hb

def queryBit (bits : RawBits σ n N) (i : Fin N) : Bool :=
  atWire bits (.inr (.inr (.inr i)))

def UniqueQuery (bits : RawBits σ n N) : Prop :=
  ∃! i : Fin N, queryBit bits i = true

def selectedQuery (bits : RawBits σ n N) (hq : UniqueQuery bits) : Fin N :=
  Classical.choose hq

@[simp] theorem queryBit_selectedQuery (bits : RawBits σ n N)
    (hq : UniqueQuery bits) : queryBit bits (selectedQuery bits hq) = true :=
  (Classical.choose_spec hq).1

theorem queryBit_iff_selected (bits : RawBits σ n N)
    (hq : UniqueQuery bits) (i : Fin N) :
    queryBit bits i = true ↔ i = selectedQuery bits hq := by
  constructor
  · intro hi
    exact (Classical.choose_spec hq).2 i hi
  · rintro rfl
    exact queryBit_selectedQuery bits hq

/-- Decode every fixed-position field.  The proof arguments carry no data and
only certify that the resulting `BinaryRat` denominators and query index exist.
-/
def decode (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits) :
    Structured.FixedInput σ n N where
  timeActive i := atWire bits (.inl i)
  time i := decodeCell bits (.inl i) (hcell (.inl i)).1
  rowActive i r j := atWire bits (.inr (.inr (.inl ⟨r, i, j⟩)))
  row i r j k := decodeCell bits (.inr (.inl ⟨r, i, j, k⟩))
    (hcell (.inr (.inl ⟨r, i, j, k⟩))).1
  query := selectedQuery bits hq
  valuation v := decodeCell bits (.inr (.inr v)) (hcell (.inr (.inr v))).1

@[simp] theorem decode_cell (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits)
    (c : Structured.RatCell σ n N) :
    (decode bits hcell hq).cell c = decodeCell bits c (hcell c).1 := by
  rcases c with i | (⟨r, i, j, k⟩ | v) <;> rfl

theorem decode_cell_fits (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits)
    (c : Structured.RatCell σ n N) :
    Structured.Fits N ((decode bits hcell hq).cell c) := by
  rw [decode_cell]
  exact decodeCell_fits bits c _

/-- Exact round trip on all raw assignments passing the local rational and
one-hot checks. -/
theorem decode_wireValue (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits)
    (w : Structured.Wire σ n N) :
    (decode bits hcell hq).wireValue w = atWire bits w := by
  rcases w with i | w
  · rfl
  · rcases w with cb | w
    · rcases cb with ⟨c, b⟩
      change Structured.rationalBit ((decode bits hcell hq).cell c) b =
        atWire bits (.inr (.inl (c, b)))
      rw [decode_cell]
      exact rationalBit_decodeCell bits c (hcell c) b
    · rcases w with p | i
      · rcases p with ⟨r, i, j⟩
        rfl
      · change decide (i = selectedQuery bits hq) =
          atWire bits (.inr (.inr (.inr i)))
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        change (i = selectedQuery bits hq) ↔ queryBit bits i = true
        exact (queryBit_iff_selected bits hq i).symm

theorem decode_wireBits (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits) :
    (decode bits hcell hq).wireBits = bits := by
  funext i
  let w := (Fintype.equivFin (Structured.Wire σ n N)).symm i
  have h := decode_wireValue bits hcell hq w
  simpa [Structured.FixedInput.wireBits, atWire, w] using h

end

end RV.Extensions.UniformTC0.NRA
