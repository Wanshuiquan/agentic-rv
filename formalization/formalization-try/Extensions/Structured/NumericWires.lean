module

public import Extensions.Structured.Wires
public import Extensions.Structured.Arithmetic.BinaryRows

@[expose] public section

namespace RV.Extensions.Structured

open Arithmetic ThresholdCircuit

namespace FixedInput

variable {σ : Vocabulary} {n N : Nat}

theorem cell_fits (x : FixedInput σ n N) (h : x.Valid) (c : RatCell σ n N) :
    Fits N (x.cell c) := by
  rcases c with i | (⟨r,i,j,k⟩ | v)
  · exact h.timeFits i
  · exact h.rowFits i r j k
  · exact h.valuationFits v

theorem refRat_fits (x : FixedInput σ n N) (h : x.Valid) (r : ValueRef σ n N) :
    Fits N (x.refRat r) := by
  cases r with
  | inl c => exact x.cell_fits h c
  | inr u => exact h.timeFits x.query

end FixedInput

/-- Decoding fixed-width magnitude bits loses no information under `Fits`. -/
theorem binaryValue_rationalBit_num {N : Nat} (q : BinaryRat) (h : Fits N q) :
    binaryValue (fun k : Fin N => rationalBit q (.inr (.inl k))) = q.numerator.natAbs := by
  apply binaryValue_testBit
  exact Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using h.1)

theorem binaryValue_rationalBit_den {N : Nat} (q : BinaryRat) (h : Fits N q) :
    binaryValue (fun k : Fin N => rationalBit q (.inr (.inr k))) = q.denominator := by
  apply binaryValue_testBit
  exact Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using h.2)

/-- A natural magnitude component of a signed numerator or a denominator. -/
inductive NumericComponent where
  | positive | negative | denominator
  deriving DecidableEq

def componentValue (q : BinaryRat) : NumericComponent → Nat
  | .positive => if q.numerator < 0 then 0 else q.numerator.natAbs
  | .negative => if q.numerator < 0 then q.numerator.natAbs else 0
  | .denominator => q.denominator

noncomputable def componentBitCircuit {σ : Vocabulary} {n N : Nat}
    (r : ValueRef σ n N) (c : NumericComponent) (k : Fin N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  match c with
  | .positive => and2 (.neg (refBitCircuit r (.inl ())))
      (refBitCircuit r (.inr (.inl k)))
  | .negative => and2 (refBitCircuit r (.inl ()))
      (refBitCircuit r (.inr (.inl k)))
  | .denominator => refBitCircuit r (.inr (.inr k))

@[simp] theorem eval_refBitCircuit_eq {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) (r : ValueRef σ n N) (b : RatWire N) :
    (refBitCircuit r b).eval x.wireBits = rationalBit (x.refRat r) b := by
  exact Bool.eq_iff_iff.mpr (eval_refBitCircuit x r b)

private theorem eval_and2_bool {n : Nat} (x : Fin n → Bool) (a b : ThresholdCircuit n) :
    (and2 a b).eval x = (a.eval x && b.eval x) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem componentBitCircuit_value {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) (h : x.Valid) (r : ValueRef σ n N) (c : NumericComponent) :
    binaryValue (fun k => (componentBitCircuit r c k).eval x.wireBits) =
      componentValue (x.refRat r) c := by
  have hf := x.refRat_fits h r
  cases c with
  | positive =>
    by_cases hs : (x.refRat r).numerator < 0
    · simp [componentBitCircuit, componentValue, eval_and2, ThresholdCircuit.eval,
        rationalBit, hs, binaryValue]
    · simpa [componentBitCircuit, componentValue, eval_and2_bool, ThresholdCircuit.eval,
        rationalBit, hs] using binaryValue_rationalBit_num (x.refRat r) hf
  | negative =>
    by_cases hs : (x.refRat r).numerator < 0
    · simpa [componentBitCircuit, componentValue, eval_and2_bool, ThresholdCircuit.eval,
        rationalBit, hs] using binaryValue_rationalBit_num (x.refRat r) hf
    · simp [componentBitCircuit, componentValue, eval_and2_bool, ThresholdCircuit.eval,
        rationalBit, hs, binaryValue]
  | denominator =>
    simpa [componentBitCircuit, componentValue] using binaryValue_rationalBit_den (x.refRat r) hf

theorem depth_componentBitCircuit_le {σ : Vocabulary} {n N : Nat}
    (r : ValueRef σ n N) (c : NumericComponent) (k : Fin N) :
    (componentBitCircuit r c k).depth ≤ 4 := by
  have hs := depth_refBitCircuit_le r (.inl ())
  have hn := depth_refBitCircuit_le r (.inr (.inl k))
  have hd := depth_refBitCircuit_le r (.inr (.inr k))
  cases c with
  | positive => exact (depth_and2_le _ _).trans (by simp only [ThresholdCircuit.depth]; omega)
  | negative => exact (depth_and2_le _ _).trans (by omega)
  | denominator => exact hd.trans (by omega)

theorem size_componentBitCircuit_le {σ : Vocabulary} {n N : Nat}
    (r : ValueRef σ n N) (c : NumericComponent) (k : Fin N) :
    (componentBitCircuit r c k).size ≤ 4 + 6*N := by
  have hs := size_refBitCircuit_le r (.inl ())
  have hn := size_refBitCircuit_le r (.inr (.inl k))
  have hd := size_refBitCircuit_le r (.inr (.inr k))
  cases c <;> simp only [componentBitCircuit, size_and2, ThresholdCircuit.size] <;> omega

end RV.Extensions.Structured
