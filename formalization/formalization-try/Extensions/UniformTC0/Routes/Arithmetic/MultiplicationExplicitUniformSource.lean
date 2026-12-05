module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitPaddedAddition

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic
open ExplicitBinaryRows
open ExplicitReplication

namespace ExplicitBinaryRows

 theorem columnWeight_le_base (m t b j : Nat) (i : Fin (m * (t * b))) :
    columnWeight m t b j i ≤ 2 ^ b := by
  simp only [columnWeight]
  split
  · exact (Nat.pow_le_pow_right (by omega : 0 < 2) (position i).2.2.isLt.le)
  · exact Nat.zero_le _

/-- Explicit-replication replacement for `rowsOutputBitAt`. -/
def paddedRowsOutputBitAt (m t b j bit : Nat) : ThresholdCircuit (m * (t * b)) :=
  paddedOutputBit (2 ^ b) (2 ^ b) (columnWeight m t b) j bit

@[simp] theorem eval_paddedRowsOutputBitAt (m t b j bit : Nat) (hm : m ≤ 2 ^ b)
    (x : Fin (m * (t * b)) → Bool) :
    (paddedRowsOutputBitAt m t b j bit).eval x =
      (blockDigit (2 ^ b) (fun h => weightedSum (columnWeight m t b h) x) j).testBit bit := by
  apply Bool.eq_iff_iff.mpr
  exact eval_paddedOutputBit (2 ^ b) (2 ^ b) (columnWeight m t b) j bit
    (Nat.two_pow_pos _) (columnWeight_le_base m t b) x (columnWeight_small_of hm x)

end ExplicitBinaryRows

namespace DyadicExplicitMultiplication

/-- Fully explicit multiplication source: every weighted leaf has rectangular
`(input,copy)` addressing and the multiplication feed has explicit dyadic
row/column/bit addressing. -/
noncomputable def uniformBit (k : Nat) (q : Fin (outputWidth k)) :
    ThresholdCircuit (columnSlots k) :=
  let p : Fin (columnSlots k + 1) × Fin (bitSlots k) := finProdFinEquiv.symm q
  subst (feed k)
    (paddedRowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k) p.1.val p.2.val)

@[simp] theorem eval_uniformBit (k : Nat) (q : Fin (outputWidth k))
    (x : Fin (columnSlots k) → Bool) :
    (uniformBit k q).eval x = (bit k q).eval x := by
  let p : Fin (columnSlots k + 1) × Fin (bitSlots k) := finProdFinEquiv.symm q
  simp only [uniformBit, bit, p, eval_subst]
  have hm : rowSlots k ≤ 2 ^ bitSlots k :=
    ((binaryBlockBase_bounds (rowSlots k)).1.trans_le
      (pow_le_pow_right' (by omega : 1 ≤ (2 : Nat)) (requiredWidth_le_bitSlots k))).le
  have hp := eval_paddedRowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k)
    (finProdFinEquiv.symm q).1.val (finProdFinEquiv.symm q).2.val
    hm (fun i => (feed k i).eval x)
  have ho := eval_rowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k)
    (finProdFinEquiv.symm q).1.val (finProdFinEquiv.symm q).2.val
    hm (fun i => (feed k i).eval x)
  rw [hp, ho]


/-- The fully explicit output word still denotes exact unsigned multiplication. -/
theorem uniformBit_value (k : Nat) (x : Fin (columnSlots k) → Bool) :
    binaryValue (fun q : Fin (outputWidth k) => (uniformBit k q).eval x) =
      binaryValue (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.castAdd (operandWidth k)))) *
      binaryValue (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.natAdd (operandWidth k)))) := by
  simpa only [eval_uniformBit] using bit_value k x

end DyadicExplicitMultiplication
end RV.Extensions.UniformTC0.Routes.Arithmetic
