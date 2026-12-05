module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicit

@[expose] public section

/-! A balanced multiplication source whose row, column, and block-bit radices
are all powers of two. -/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication

open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitBinaryRows

/-- Width of each unsigned operand. -/
abbrev operandWidth (k : Nat) := 2 ^ k
/-- There is one row per input-bit pair. -/
abbrev rowSlots (k : Nat) := operandWidth k * operandWidth k
/-- Partial rows have exactly this many ordinary bit columns. -/
abbrev columnSlots (k : Nat) := operandWidth k + operandWidth k
/-- Exponent of the next power of two above the necessary block width. -/
abbrev bitSlotExponent (k : Nat) := (2 * k + 2).log2 + 1
/-- Padded block width.  This is itself a power of two. -/
abbrev bitSlots (k : Nat) := 2 ^ bitSlotExponent k

abbrev sourceWidth (k : Nat) := rowSlots k * (columnSlots k * bitSlots k)
abbrev outputWidth (k : Nat) := (columnSlots k + 1) * bitSlots k

@[simp] theorem rowSlots_eq (k : Nat) :
    rowSlots k = operandWidth k * operandWidth k := by rfl

@[simp] theorem columnSlots_eq (k : Nat) :
    columnSlots k = operandWidth k + operandWidth k := by rfl

private theorem width_le_two_pow (q : Nat) : q ≤ 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ]; have := Nat.two_pow_pos q; omega

/-- The padded bit radix contains the ordinary logarithmic block width. -/
theorem requiredWidth_le_bitSlots (k : Nat) :
    binaryBlockWidth (rowSlots k) ≤ bitSlots k := by
  have hn : 2 ^ (2 * k) + 1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_succ _)
  have hlog : (2 ^ (2 * k) + 1).log2 < 2 * k + 2 := by
    rw [Nat.log2_lt hn]
    rw [show 2 * k + 2 = 2 * k + 2 by rfl, pow_add]
    have hp := Nat.two_pow_pos (2 * k)
    norm_num
    omega
  have hsq : operandWidth k * operandWidth k = 2 ^ (2 * k) := by
    simp only [operandWidth, ← pow_add]
    congr 1
    omega
  have hneed : binaryBlockWidth (rowSlots k) ≤ 2 * k + 2 := by
    rw [rowSlots, hsq]
    simp only [binaryBlockWidth]
    omega
  have hpad : 2 * k + 2 < bitSlots k := by
    exact Nat.lt_log2_self
  exact hneed.trans hpad.le

/-- Padding stays within twice the required simple upper bound. -/
theorem bitSlots_le (k : Nat) : bitSlots k ≤ 2 * (2 * k + 2) := by
  have h := Nat.log2_self_le (n := 2 * k + 2) (by omega)
  simp only [bitSlots, bitSlotExponent, pow_succ]
  omega

/-- Although padded to a power-of-two bit count, the resulting block base
remains polynomial in the operand width. -/
theorem blockBase_le (k : Nat) :
    2 ^ bitSlots k ≤ 16 * (operandWidth k) ^ 4 := by
  calc
    2 ^ bitSlots k ≤ 2 ^ (4 * k + 4) := by
      apply pow_le_pow_right' (by omega : 1 ≤ (2 : Nat))
      exact (bitSlots_le k).trans_eq (by omega)
    _ = 16 * (operandWidth k) ^ 4 := by
      simp only [operandWidth, pow_add]
      rw [show (2 : Nat) ^ 4 = 16 by norm_num, ← pow_mul]
      rw [Nat.mul_comm]
      rw [show k * 4 = 4 * k by omega]

/-- The complete source address is one dyadic word. -/
theorem sourceWidth_eq_two_pow (k : Nat) :
    sourceWidth k = 2 ^ (2 * k + (k + 1) + bitSlotExponent k) := by
  simp [sourceWidth, rowSlots, columnSlots, operandWidth, bitSlots, pow_add]
  ring

/-- Its rank is concatenation of the row, column, and bit fields. -/
theorem source_rank_val (k : Nat)
    (p : Position (rowSlots k) (columnSlots k) (bitSlots k)) :
    (positionEquiv _ _ _ p).val =
      (p.1.val * columnSlots k + p.2.1.val) * bitSlots k + p.2.2.val :=
  positionEquiv_val p

theorem partial_width (k : Nat) :
    columnSlots k ≤ columnSlots k * bitSlots k := by
  have hp : 1 ≤ bitSlots k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  simpa using Nat.mul_le_mul_left (columnSlots k) hp

/-- Balanced partial products in the fully dyadic source space. -/
def rows (k : Nat) (x : Fin (columnSlots k) → Bool)
    (i : Fin (sourceWidth k)) : Bool :=
  let p := position i
  let r : Fin (operandWidth k) × Fin (operandWidth k) := finProdFinEquiv.symm p.1
  binaryPartialRow (partial_width k)
    (fun q : Fin (operandWidth k) => x (q.castAdd (operandWidth k)))
    (fun q : Fin (operandWidth k) => x (q.natAdd (operandWidth k)))
    r.1 r.2 (finProdFinEquiv p.2)

/-- Dyadic leaf local table: false or a single partial-product AND. -/
def feed (k : Nat) (i : Fin (sourceWidth k)) : ThresholdCircuit (columnSlots k) :=
  let p := position i
  let r : Fin (operandWidth k) × Fin (operandWidth k) := finProdFinEquiv.symm p.1
  if (finProdFinEquiv p.2).val = r.1.val + r.2.val then
    and2 (.input (Fin.cast (columnSlots_eq k).symm (r.1.castAdd (operandWidth k))))
      (.input (Fin.cast (columnSlots_eq k).symm (r.2.natAdd (operandWidth k))))
  else .const false

@[simp] theorem eval_feed (k : Nat) (x : Fin (columnSlots k) → Bool)
    (i : Fin (sourceWidth k)) : (feed k i).eval x = rows k x i := by
  apply Bool.eq_iff_iff.mpr
  simp only [feed, rows, binaryPartialRow]
  split <;> simp_all [Fin.ext_iff, eval_and2, ThresholdCircuit.eval]

/-- One padded product output bit. -/
noncomputable def bit (k : Nat) (q : Fin (outputWidth k)) :
    ThresholdCircuit (columnSlots k) :=
  let p : Fin (columnSlots k + 1) × Fin (bitSlots k) := finProdFinEquiv.symm q
  subst (feed k) (rowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k) p.1.val p.2.val)

private theorem row_value (k : Nat) (x : Fin (columnSlots k) → Bool)
    (r : Fin (rowSlots k)) :
    (∑ j ∈ Finset.range (columnSlots k),
      rowDigit (rows k x) r j * (2 ^ bitSlots k) ^ j) =
      binaryValue (binaryPartialRow (partial_width k)
        (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
          (q.castAdd (operandWidth k))))
        (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
          (q.natAdd (operandWidth k))))
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) := by
  rw [← Fin.sum_univ_eq_sum_range, binaryValue_blockGrouping]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold rowDigit
  rw [dif_pos j.isLt]
  congr 1
  funext q
  simp [rows, position]

 theorem rows_value (k : Nat) (x : Fin (columnSlots k) → Bool) :
    (∑ r, ∑ j ∈ Finset.range (columnSlots k),
      rowDigit (rows k x) r j * (2 ^ bitSlots k) ^ j) =
      binaryValue (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.castAdd (operandWidth k)))) *
      binaryValue (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.natAdd (operandWidth k)))) := by
  simp_rw [row_value]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simpa only [Equiv.symm_apply_apply] using
    binaryPartialRows_sum (partial_width k)
      (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.castAdd (operandWidth k))))
      (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.natAdd (operandWidth k))))

/-- The dyadically padded word still decodes to the exact unsigned product. -/
theorem bit_value (k : Nat) (x : Fin (columnSlots k) → Bool) :
    binaryValue (fun q : Fin (outputWidth k) => (bit k q).eval x) =
      binaryValue (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.castAdd (operandWidth k)))) *
      binaryValue (fun q : Fin (operandWidth k) => x (Fin.cast (columnSlots_eq k).symm
        (q.natAdd (operandWidth k)))) := by
  change binaryValue (fun q : Fin ((columnSlots k + 1) * bitSlots k) =>
    (bit k q).eval x) = _
  rw [binaryValue_blockGrouping]
  simp only [bit, Equiv.symm_apply_apply, eval_subst]
  have hmlt : rowSlots k < 2 ^ bitSlots k :=
    (binaryBlockBase_bounds (rowSlots k)).1.trans_le
      (pow_le_pow_right' (by omega : 1 ≤ (2 : Nat)) (requiredWidth_le_bitSlots k))
  have hm : rowSlots k ≤ 2 ^ bitSlots k := hmlt.le
  have hf : (fun i => (feed k i).eval x) = rows k x := by
    funext i
    exact eval_feed k x i
  rw [hf]
  simp_rw [eval_rowsOutputBitAt (hm := hm)]
  change (∑ j : Fin (columnSlots k + 1),
    binaryValue (fun q : Fin (bitSlots k) =>
      (blockDigit (2 ^ bitSlots k)
        (fun h => weightedSum (columnWeight (rowSlots k) (columnSlots k) (bitSlots k) h)
          (rows k x)) j.val).testBit q.val) * (2 ^ bitSlots k) ^ j.val) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j => binaryValue (fun q : Fin (bitSlots k) =>
      (blockDigit (2 ^ bitSlots k)
        (fun h => weightedSum (columnWeight (rowSlots k) (columnSlots k) (bitSlots k) h)
          (rows k x)) j).testBit q.val) * (2 ^ bitSlots k) ^ j) (columnSlots k + 1),
    ← rows_output_reconstructAt hmlt, rows_value]

/-- Closed flattened local-table predicate; all three radices are powers of two. -/
theorem feed_selected_flat_iff (k : Nat) (i : Fin (sourceWidth k)) :
    let p := position i
    (finProdFinEquiv p.2).val =
        (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val ↔
      ((i.val % (columnSlots k * bitSlots k)) / bitSlots k) * bitSlots k +
          ((i.val % (columnSlots k * bitSlots k)) % bitSlots k) =
        (i.val / (columnSlots k * bitSlots k)) / operandWidth k +
          (i.val / (columnSlots k * bitSlots k)) % operandWidth k := by
  dsimp
  simp [position, positionEquiv, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

theorem size_feed_le (k : Nat) (i : Fin (sourceWidth k)) : (feed k i).size ≤ 3 := by
  dsimp only [feed]
  split <;> simp [ThresholdCircuit.size]

theorem depth_feed_le (k : Nat) (i : Fin (sourceWidth k)) : (feed k i).depth ≤ 1 := by
  dsimp only [feed]
  split
  · exact depth_and2_le _ _
  · simp [ThresholdCircuit.depth]

def sourceBudget (k : Nat) : Nat :=
  3 * (outputZeroBudget (2 ^ bitSlots k) (rowSlots k * (2 ^ bitSlots k - 1)) +
    outputBitBudget (2 ^ bitSlots k) (rowSlots k * (2 ^ bitSlots k - 1))
      (columnSlots k))

/-- Closed polynomial majorant in the ordinary operand width. -/
def sourcePolynomial (n : Nat) : Nat :=
  let B := 16 * n ^ 4
  let W := 16 * n ^ 6
  let t := 2 * n
  let R := 10 + (B + 1) * (B + 1) * (10 + 4 * W)
  let Q := 10 + (B + 1) * (B + 1) * R
  3 * (Q + (6 + 2 * Q + 2 * t * (1 + (t + 1) * Q)))

theorem sourceBudget_le_polynomial (k : Nat) :
    sourceBudget k ≤ sourcePolynomial (operandWidth k) := by
  have hB : 2 ^ bitSlots k ≤ 16 * operandWidth k ^ 4 := blockBase_le k
  have hW : rowSlots k * (2 ^ bitSlots k - 1) ≤
      16 * operandWidth k ^ 6 := by
    rw [rowSlots]
    calc
      operandWidth k * operandWidth k * (2 ^ bitSlots k - 1) ≤
          operandWidth k * operandWidth k * (16 * operandWidth k ^ 4) := by
            gcongr
            exact (Nat.sub_le _ _).trans hB
      _ = 16 * operandWidth k ^ 6 := by ring
  have ht : columnSlots k = 2 * operandWidth k := by
    rw [columnSlots]
    omega
  have hbase : 1 ≤ (2 ^ bitSlots k) * (2 ^ bitSlots k) := by
    have : 1 ≤ 2 ^ bitSlots k :=
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    nlinarith
  have hsmall : smallBound (2 ^ bitSlots k) + 1 =
      (2 ^ bitSlots k) * (2 ^ bitSlots k) := Nat.sub_add_cancel hbase
  simp only [sourceBudget, outputZeroBudget, outputBitBudget, localTableBudget, hsmall]
  unfold sourcePolynomial
  dsimp only
  rw [ht]
  have hBB : (2 ^ bitSlots k) * (2 ^ bitSlots k) ≤
      (16 * operandWidth k ^ 4 + 1) * (16 * operandWidth k ^ 4 + 1) := by
    gcongr <;> omega
  let R := 10 + (16 * operandWidth k ^ 4 + 1) *
    (16 * operandWidth k ^ 4 + 1) * (10 + 4 * (16 * operandWidth k ^ 6))
  let Q := 10 + (16 * operandWidth k ^ 4 + 1) *
    (16 * operandWidth k ^ 4 + 1) * R
  have hRpos : 1 ≤ R := by dsimp only [R]; omega
  have hRQ : R ≤ Q := by
    dsimp only [R, Q]
    have hp : 1 ≤ (16 * operandWidth k ^ 4 + 1) *
        (16 * operandWidth k ^ 4 + 1) := by omega
    calc
      R = 1 * R := by omega
      _ ≤ ((16 * operandWidth k ^ 4 + 1) *
          (16 * operandWidth k ^ 4 + 1)) * R := Nat.mul_le_mul_right R hp
      _ ≤ Q := by dsimp only [Q]; omega
  have hzero : 1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
      (4 + 2 * (rowSlots k * (2 ^ bitSlots k - 1))) ≤ Q := by
    apply le_trans ?_ hRQ
    dsimp only [R]
    gcongr <;> omega
  have hlocal : 1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
      (9 + 4 * (rowSlots k * (2 ^ bitSlots k - 1))) ≤ R := by
    dsimp only [R]
    gcongr <;> omega
  have houter : 1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
      (1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
        (9 + 4 * (rowSlots k * (2 ^ bitSlots k - 1)))) ≤ Q := by
    dsimp only [Q]
    gcongr <;> omega
  have hmono (z l q t : Nat) (hz : z ≤ q) (hl : l ≤ q) :
      3 * (z + (6 + 2 * l + 2 * t * (1 + (t + 1) * l))) ≤
      3 * (q + (6 + 2 * q + 2 * t * (1 + (t + 1) * q))) := by
    gcongr
  exact hmono _ _ _ _ hzero houter

theorem size_bit_le (k : Nat) (q : Fin (outputWidth k)) :
    (bit k q).size ≤ sourceBudget k := by
  let p : Fin (columnSlots k + 1) × Fin (bitSlots k) := finProdFinEquiv.symm q
  have hout : (rowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k) p.1.val p.2.val).size ≤
      outputZeroBudget (2 ^ bitSlots k) (rowSlots k * (2 ^ bitSlots k - 1)) +
      outputBitBudget (2 ^ bitSlots k) (rowSlots k * (2 ^ bitSlots k - 1))
        (columnSlots k) := by
    cases hj : p.1.val with
    | zero =>
        have hz := size_outputBitZero_le (2 ^ bitSlots k)
          (rowSlots k * (2 ^ bitSlots k - 1))
          (columnWeight (rowSlots k) (columnSlots k) (bitSlots k))
          (columnWeight_sum_le (rowSlots k) (columnSlots k) (bitSlots k)) p.2.val
        exact hz.trans (Nat.le_add_right _ _)
    | succ j =>
        have hjle : j ≤ columnSlots k := by have := p.1.isLt; omega
        have hs : (rowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k)
            (j + 1) p.2.val).size ≤
            outputBitBudget (2 ^ bitSlots k) (rowSlots k * (2 ^ bitSlots k - 1)) j := by
          apply size_outputBitSucc_le
          intro h
          exact columnWeight_sum_le (rowSlots k) (columnSlots k) (bitSlots k) h
        have hmono : outputBitBudget (2 ^ bitSlots k)
            (rowSlots k * (2 ^ bitSlots k - 1)) j ≤
            outputBitBudget (2 ^ bitSlots k)
              (rowSlots k * (2 ^ bitSlots k - 1)) (columnSlots k) := by
          unfold outputBitBudget localTableBudget
          gcongr
        exact hs.trans (hmono.trans (Nat.le_add_left _ _))
  have hs := size_subst_le (feed k)
    (rowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k) p.1.val p.2.val)
      3 (by omega) (size_feed_le k)
  change (subst (feed k)
    (rowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k) p.1.val p.2.val)).size ≤ _
  exact hs.trans (by simpa [sourceBudget, Nat.mul_comm] using Nat.mul_le_mul_left 3 hout)

theorem depth_bit_le (k : Nat) (q : Fin (outputWidth k)) : (bit k q).depth ≤ 12 := by
  unfold bit
  exact (depth_subst_le _ _ 1 (depth_feed_le k)).trans
    (Nat.add_le_add_right (depth_outputBitCircuit_le _ _ _ _) 1)

end RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
