module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitRows
public import Extensions.Structured.Arithmetic.Multiplication

@[expose] public section

/-! Multiplication whose source-tree input numbering is completely explicit. -/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitMultiplication

open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitBinaryRows

abbrev rowCount (a b : Nat) := a * b
abbrev columnCount (a b : Nat) := a + b
abbrev bitCount (a b : Nat) := binaryBlockWidth (a * b)
abbrev sourceWidth (a b : Nat) := rowCount a b * (columnCount a b * bitCount a b)

/-- The fully decoded source slot.  All three projections are quotient/remainder
operations through `finProdFinEquiv`. -/
def sourcePosition (a b : Nat) (i : Fin (sourceWidth a b)) :
    Position (rowCount a b) (columnCount a b) (bitCount a b) := position i

/-- Exact closed rank equation consumed by the local-query implementation. -/
theorem source_rank_val (a b : Nat)
    (p : Position (rowCount a b) (columnCount a b) (bitCount a b)) :
    (positionEquiv _ _ _ p).val =
      (p.1.val * columnCount a b + p.2.1.val) * bitCount a b + p.2.2.val :=
  positionEquiv_val p

/-- Semantic partial-product rows in the explicit source address space. -/
def rows (a b : Nat) (x : Fin (a + b) → Bool) (i : Fin (sourceWidth a b)) : Bool :=
  let p := sourcePosition a b i
  let r : Fin a × Fin b := finProdFinEquiv.symm p.1
  binaryPartialRow (multiplication_row_width a b)
    (fun k : Fin a => x (k.castAdd b)) (fun k : Fin b => x (k.natAdd a))
    r.1 r.2 (finProdFinEquiv p.2)

/-- Each explicit row slot is a constant or one input AND. -/
def feed (a b : Nat) (i : Fin (sourceWidth a b)) : ThresholdCircuit (a + b) :=
  let p := sourcePosition a b i
  let r : Fin a × Fin b := finProdFinEquiv.symm p.1
  if (finProdFinEquiv p.2).val = r.1.val + r.2.val then
    and2 (.input (r.1.castAdd b)) (.input (r.2.natAdd a))
  else .const false

/-- The source predicate is a closed quotient/remainder equation. -/
theorem feed_selected_iff (a b : Nat) (i : Fin (sourceWidth a b)) :
    let p := sourcePosition a b i
    (finProdFinEquiv p.2).val =
        (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val ↔
      p.2.1.val * bitCount a b + p.2.2.val = p.1.val / b + p.1.val % b := by
  dsimp
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Fully flattened form of the selected-partial-product test. -/
theorem feed_selected_flat_iff (a b : Nat) (i : Fin (sourceWidth a b)) :
    let p := sourcePosition a b i
    (finProdFinEquiv p.2).val =
        (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val ↔
      ((i.val % ((a + b) * bitCount a b)) / bitCount a b) * bitCount a b +
          ((i.val % ((a + b) * bitCount a b)) % bitCount a b) =
        (i.val / ((a + b) * bitCount a b)) / b +
          (i.val / ((a + b) * bitCount a b)) % b := by
  have h := feed_selected_iff a b i
  simpa only [sourcePosition, position_column_val, position_bit_val, position_row_val] using h

@[simp] theorem eval_feed (a b : Nat) (x : Fin (a + b) → Bool)
    (i : Fin (sourceWidth a b)) : (feed a b i).eval x = rows a b x i := by
  apply Bool.eq_iff_iff.mpr
  simp only [feed, rows, binaryPartialRow]
  split <;> simp_all [Fin.ext_iff, eval_and2, ThresholdCircuit.eval]

theorem size_feed_le (a b : Nat) (i : Fin (sourceWidth a b)) :
    (feed a b i).size ≤ 3 := by
  dsimp only [feed]
  split <;> simp [ThresholdCircuit.size]

theorem depth_feed_le (a b : Nat) (i : Fin (sourceWidth a b)) :
    (feed a b i).depth ≤ 1 := by
  dsimp only [feed]
  split
  · exact depth_and2_le _ _
  · simp [ThresholdCircuit.depth]

/-- One ordinary output bit, before the final indexed-DAG compiler. -/
noncomputable def bit (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    ThresholdCircuit (a + b) :=
  let p : Fin (a + b + 1) × Fin (bitCount a b) := finProdFinEquiv.symm k
  subst (feed a b) (rowsOutputBit (rowCount a b) (columnCount a b) p.1.val p.2.val)

theorem depth_bit_le (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (bit a b k).depth ≤ 12 := by
  unfold bit
  exact (depth_subst_le _ _ 1 (depth_feed_le a b)).trans
    (Nat.add_le_add_right (depth_outputBitCircuit_le _ _ _ _) 1)

private theorem outputZeroBudget_mono {B B' W W' : Nat}
    (hB : B ≤ B') (hW : W ≤ W') : outputZeroBudget B W ≤ outputZeroBudget B' W' := by
  unfold outputZeroBudget smallBound
  gcongr

private theorem outputBitBudget_mono {B B' W W' j j' : Nat}
    (hB : B ≤ B') (hW : W ≤ W') (hj : j ≤ j') :
    outputBitBudget B W j ≤ outputBitBudget B' W' j' := by
  unfold outputBitBudget localTableBudget smallBound
  gcongr

theorem size_bit_le (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (bit a b k).size ≤ multiplicationBudget a b := by
  let p : Fin (a + b + 1) × Fin (bitCount a b) := finProdFinEquiv.symm k
  have hB := (binaryBlockBase_bounds (a * b)).2
  have hW : a * b * (binaryBlockBase (a * b) - 1) ≤
      a * b * (2 * (a * b + 1)) := by
    gcongr
    omega
  have hout : (rowsOutputBit (a * b) (a + b) p.1.val p.2.val).size ≤
      outputZeroBudget (2 * (a * b + 1)) (a * b * (2 * (a * b + 1))) +
      outputBitBudget (2 * (a * b + 1)) (a * b * (2 * (a * b + 1))) (a + b) := by
    cases hj : p.1.val with
    | zero =>
        have hzero := size_outputBitZero_le (binaryBlockBase (a * b))
          (a * b * (binaryBlockBase (a * b) - 1))
          (columnWeight (a * b) (a + b) (bitCount a b))
          (columnWeight_sum_le (a * b) (a + b) (bitCount a b)) p.2.val
        exact (hzero.trans (outputZeroBudget_mono hB hW)).trans (Nat.le_add_right _ _)
    | succ j =>
        have hjle : j ≤ a + b := by have := p.1.isLt; omega
        have hs : (rowsOutputBit (a * b) (a + b) (j + 1) p.2.val).size ≤
            outputBitBudget (binaryBlockBase (a * b))
              (a * b * (binaryBlockBase (a * b) - 1)) j := by
          apply size_outputBitSucc_le
          intro q
          exact columnWeight_sum_le (a * b) (a + b) (bitCount a b) q
        exact (hs.trans (outputBitBudget_mono hB hW hjle)).trans (Nat.le_add_left _ _)
  have hs := size_subst_le (feed a b)
    (rowsOutputBit (a * b) (a + b) p.1.val p.2.val) 3 (by omega) (size_feed_le a b)
  change (subst (feed a b)
    (rowsOutputBit (a * b) (a + b) p.1.val p.2.val)).size ≤ _
  have hp : 0 < 2 * (a * b + 1) := by omega
  have hb : 1 ≤ (2 * (a * b + 1)) * (2 * (a * b + 1)) := Nat.mul_pos hp hp
  have heq : smallBound (2 * (a * b + 1)) + 1 =
      (2 * (a * b + 1)) * (2 * (a * b + 1)) := Nat.sub_add_cancel hb
  have hpoly :
      (outputZeroBudget (2 * (a * b + 1)) (a * b * (2 * (a * b + 1))) +
       outputBitBudget (2 * (a * b + 1)) (a * b * (2 * (a * b + 1))) (a + b)) * 3 =
        multiplicationBudget a b := by
    simp only [outputZeroBudget, outputBitBudget, localTableBudget, heq, multiplicationBudget]
    ring
  exact hs.trans (hpoly ▸ Nat.mul_le_mul_right 3 hout)

private theorem row_value (a b : Nat) (x : Fin (a + b) → Bool) (r : Fin (a * b)) :
    (∑ j ∈ Finset.range (a + b),
      rowDigit (rows a b x) r j * (binaryBlockBase (a * b)) ^ j) =
      binaryValue (binaryPartialRow (multiplication_row_width a b)
        (fun k : Fin a => x (k.castAdd b)) (fun k : Fin b => x (k.natAdd a))
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) := by
  rw [← Fin.sum_univ_eq_sum_range, binaryValue_blockGrouping]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold rowDigit
  rw [dif_pos j.isLt]
  congr 1
  funext k
  simp [rows, sourcePosition, position]

/-- The explicit source enumerates every ordinary partial product exactly once. -/
theorem rows_value (a b : Nat) (x : Fin (a + b) → Bool) :
    (∑ r, ∑ j ∈ Finset.range (a + b),
      rowDigit (rows a b x) r j * (binaryBlockBase (a * b)) ^ j) =
      binaryValue (fun k : Fin a => x (k.castAdd b)) *
        binaryValue (fun k : Fin b => x (k.natAdd a)) := by
  simp_rw [row_value]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simpa only [Equiv.symm_apply_apply] using
    binaryPartialRows_sum (multiplication_row_width a b)
      (fun k : Fin a => x (k.castAdd b)) (fun k : Fin b => x (k.natAdd a))

/-- Exact unsigned multiplication semantics, now with no arbitrary source equivalence. -/
theorem bit_value (a b : Nat) (x : Fin (a + b) → Bool) :
    binaryValue (fun k : Fin (multiplicationWidth a b) => (bit a b k).eval x) =
      binaryValue (fun k : Fin a => x (k.castAdd b)) *
        binaryValue (fun k : Fin b => x (k.natAdd a)) := by
  change binaryValue (fun k : Fin ((a + b + 1) * bitCount a b) =>
    (bit a b k).eval x) = _
  rw [binaryValue_blockGrouping]
  simp only [bit, Equiv.symm_apply_apply, eval_subst, eval_rowsOutputBit]
  have hfeed : (fun i => (feed a b i).eval x) = rows a b x := by
    funext i
    exact eval_feed a b x i
  rw [hfeed]
  change (∑ j : Fin (a + b + 1),
    binaryValue (fun k : Fin (bitCount a b) =>
      (blockDigit (binaryBlockBase (a * b))
        (fun h => weightedSum
          (columnWeight (a * b) (a + b) (bitCount a b) h) (rows a b x)) j.val).testBit
          k.val) * (binaryBlockBase (a * b)) ^ j.val) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j => binaryValue (fun k : Fin (bitCount a b) =>
      (blockDigit (binaryBlockBase (a * b))
        (fun h => weightedSum
          (columnWeight (a * b) (a + b) (bitCount a b) h) (rows a b x)) j).testBit
          k.val) * (binaryBlockBase (a * b)) ^ j) (a + b + 1),
    ← rows_output_reconstruct, rows_value]

end RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitMultiplication
