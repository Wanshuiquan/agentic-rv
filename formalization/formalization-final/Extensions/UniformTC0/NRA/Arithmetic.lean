module

public import Extensions.UniformTC0.NRA.Decoder
public import Extensions.Structured.RationalEquality

@[expose] public section

namespace RV.Extensions.UniformTC0.NRA

open RV.Extensions Structured Structured.Arithmetic ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n m N : Nat}

private theorem eval_and2_bool {w : Nat} (input : Fin w → Bool)
    (a b : ThresholdCircuit w) :
    (and2 a b).eval input = (a.eval input && b.eval input) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem componentBitCircuit_value_of_fits
    (x : FixedInput σ n N) (r : ValueRef σ n N) (c : NumericComponent)
    (hf : Fits N (x.refRat r)) :
    binaryValue (fun k => (componentBitCircuit r c k).eval x.wireBits) =
      componentValue (x.refRat r) c := by
  cases c with
  | positive =>
    by_cases hs : (x.refRat r).numerator < 0
    · simp [componentBitCircuit, componentValue, eval_and2, ThresholdCircuit.eval,
        rationalBit, hs, binaryValue]
    · simpa [componentBitCircuit, componentValue, eval_and2_bool,
        ThresholdCircuit.eval, rationalBit, hs] using
          binaryValue_rationalBit_num (x.refRat r) hf
  | negative =>
    by_cases hs : (x.refRat r).numerator < 0
    · simpa [componentBitCircuit, componentValue, eval_and2_bool,
        ThresholdCircuit.eval, rationalBit, hs] using
          binaryValue_rationalBit_num (x.refRat r) hf
    · simp [componentBitCircuit, componentValue, eval_and2, ThresholdCircuit.eval,
        rationalBit, hs, binaryValue]
  | denominator =>
    simpa [componentBitCircuit, componentValue] using
      binaryValue_rationalBit_den (x.refRat r) hf

theorem inputNat_numericFeed_of_fits
    (x : FixedInput σ n N) (ρ : Fin m → ValueRef σ n N)
    (hfit : ∀ v, Fits N (x.refRat (ρ v)))
    (v : Fin m) (c : NumericComponent) :
    inputNat (fun i => (numericFeed ρ i).eval x.wireBits) (numericVariable (v,c)) =
      componentValue (x.refRat (ρ v)) c := by
  simp only [inputNat, numericFeed_at]
  exact componentBitCircuit_value_of_fits x (ρ v) c (hfit v)

/-- Arithmetic correctness factored through the exact hypothesis it uses:
every referenced fixed-width rational fits.  In particular it can be used by
the timestamp-distinctness validator before full `FixedInput.Valid` is known.
-/
theorem compileAtom_correct_of_fits
    (a : ArithAtom (Fin m)) (ρ : Fin m → ValueRef σ n N)
    (x : FixedInput σ n N) (hfit : ∀ v, Fits N (x.refRat (ρ v))) :
    (compileAtom a ρ).eval x.wireBits = true ↔
      ArithAtom.eval (fun v => x.refValue (ρ v)) a := by
  rw [compileAtom, eval_subst, (atomFamily a).correct]
  have hc := atomFamily_correct a (fun v => NatRat.ofBinaryRat (x.refRat (ρ v)))
    (inputNat (fun i => (numericFeed ρ i).eval x.wireBits)) (by
      intro v c
      rw [inputNat_numericFeed_of_fits x ρ hfit]
      cases c <;> rfl)
  simpa only [NatRat.value_ofBinaryRat, FixedInput.refValue] using hc

theorem decode_refRat_fits (bits : RawBits σ n N)
    (hcell : ∀ c, CellCanonical bits c) (hq : UniqueQuery bits)
    (r : ValueRef σ n N) :
    Fits N ((decode bits hcell hq).refRat r) := by
  cases r with
  | inl c => exact decode_cell_fits bits hcell hq c
  | inr u =>
    exact decode_cell_fits bits hcell hq (.inl (selectedQuery bits hq))

def timestampEquality (i j : Fin N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  compileAtom equalityAtom ![(Sum.inl (.inl i)), (Sum.inl (.inl j))]

theorem timestampEquality_decode_correct
    (bits : RawBits σ n N) (hcell : ∀ c, CellCanonical bits c)
    (hq : UniqueQuery bits) (i j : Fin N) :
    (timestampEquality (σ := σ) (n := n) i j).eval bits = true ↔
      ((decode bits hcell hq).time i).value =
        ((decode bits hcell hq).time j).value := by
  let x := decode bits hcell hq
  have heval : (timestampEquality (σ := σ) (n := n) i j).eval bits =
      (timestampEquality (σ := σ) (n := n) i j).eval x.wireBits := by
    apply congrArg (fun input => (timestampEquality (σ := σ) (n := n) i j).eval input)
    exact (decode_wireBits bits hcell hq).symm
  rw [heval]
  have hfit : ∀ v : Fin 2,
      Fits N (x.refRat (![Sum.inl (.inl i), Sum.inl (.inl j)] v)) := by
    intro v
    exact decode_refRat_fits bits hcell hq _
  simpa [timestampEquality, equalityAtom, ArithAtom.eval, Poly.eval,
    FixedInput.refValue, FixedInput.refRat, FixedInput.cell, x] using
    (compileAtom_correct_of_fits equalityAtom
      ![(Sum.inl (.inl i)), (Sum.inl (.inl j))] x hfit)

end

end RV.Extensions.UniformTC0.NRA
