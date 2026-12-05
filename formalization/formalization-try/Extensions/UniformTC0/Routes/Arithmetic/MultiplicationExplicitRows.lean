module

public import Extensions.Structured.Arithmetic.IteratedAddition

@[expose] public section

/-! Binary-row addition with a concrete mixed-radix input address.

This is deliberately separate from `Structured.Arithmetic.BinaryRows`: that
file uses `Fintype.equivFin` to flatten its three input coordinates.  Local
uniformity needs the actual quotient/remainder map, so the definitions below
use only `finProdFinEquiv` and expose its rank formula.
-/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitBinaryRows

open RV.Extensions
open RV.Extensions.Structured.Arithmetic

abbrev Position (m t b : Nat) := Fin m × Fin t × Fin b

def positionEquiv (m t b : Nat) : Position m t b ≃ Fin (m * (t * b)) :=
  ((Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans
    finProdFinEquiv)

def position {m t b : Nat} (i : Fin (m * (t * b))) : Position m t b :=
  (positionEquiv m t b).symm i

@[simp] theorem positionEquiv_position {m t b : Nat} (i : Fin (m * (t * b))) :
    positionEquiv m t b (position i) = i := by
  simp [position]

@[simp] theorem position_positionEquiv {m t b : Nat} (p : Position m t b) :
    position (positionEquiv m t b p) = p := by
  simp [position]

theorem positionEquiv_val {m t b : Nat} (p : Position m t b) :
    (positionEquiv m t b p).val = (p.1.val * t + p.2.1.val) * b + p.2.2.val := by
  simp [positionEquiv, finProdFinEquiv]
  ring


theorem position_row_val {m t b : Nat} (i : Fin (m * (t * b))) :
    (position i).1.val = i.val / (t * b) := by
  rfl

theorem position_column_val {m t b : Nat} (i : Fin (m * (t * b))) :
    (position i).2.1.val = (i.val % (t * b)) / b := by
  rfl

theorem position_bit_val {m t b : Nat} (i : Fin (m * (t * b))) :
    (position i).2.2.val = (i.val % (t * b)) % b := by
  rfl

def columnWeight (m t b j : Nat) (i : Fin (m * (t * b))) : Nat :=
  let p := position i
  if p.2.1.val = j then 2 ^ p.2.2.val else 0

def rowDigit {m t b : Nat} (x : Fin (m * (t * b)) → Bool)
    (r : Fin m) (j : Nat) : Nat :=
  if hj : j < t then
    binaryValue (fun k : Fin b => x (positionEquiv m t b (r, ⟨j, hj⟩, k)))
  else 0

theorem rowDigit_lt {m t b : Nat} (x : Fin (m * (t * b)) → Bool)
    (r : Fin m) (j : Nat) : rowDigit x r j < 2 ^ b := by
  unfold rowDigit
  split
  · exact binaryValue_lt _
  · exact Nat.two_pow_pos _

theorem weightedSum_columnWeight {m t b : Nat}
    (x : Fin (m * (t * b)) → Bool) (j : Nat) :
    weightedSum (columnWeight m t b j) x = ∑ r, rowDigit x r j := by
  unfold weightedSum
  rw [← Equiv.sum_comp (positionEquiv m t b)]
  simp only [columnWeight, position_positionEquiv]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  by_cases hj : j < t
  · let jj : Fin t := ⟨j, hj⟩
    simp only [rowDigit, dif_pos hj, binaryValue]
    have hindex : ∀ c : Fin t, c.val = j ↔ c = jj := by
      intro c
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [Finset.sum_eq_single jj]
    · simp [jj]
    · intro c _ hc
      have hv : c.val ≠ j := fun h => hc ((hindex c).mp h)
      simp [hv]
    · simp
  · have hindex : ∀ c : Fin t, c.val ≠ j := by
      intro c h
      have := c.isLt
      omega
    simp [rowDigit, hj, hindex]

theorem columnWeight_sum_le (m t b j : Nat) :
    (∑ i, columnWeight m t b j i) ≤ m * (2 ^ b - 1) := by
  have h := weightedSum_columnWeight (m := m) (t := t) (b := b)
    (fun _ => true) j
  simp only [weightedSum, ite_true] at h
  rw [h]
  exact matrix_column_le (2 ^ b) (rowDigit (fun _ => true))
    (rowDigit_lt (fun _ => true)) j

theorem columnWeight_small_of {m t b : Nat} (hm : m ≤ 2 ^ b)
    (x : Fin (m * (t * b)) → Bool) (j : Nat) :
    weightedSum (columnWeight m t b j) x < (2 ^ b) * (2 ^ b) := by
  rw [weightedSum_columnWeight]
  apply column_lt_square (2 ^ b) m (fun q => ∑ r, rowDigit x r q)
  · exact Nat.two_pow_pos _
  · exact hm
  · intro q
    exact matrix_column_le _ (rowDigit x) (rowDigit_lt x) q

theorem columnWeight_small {m t : Nat}
    (x : Fin (m * (t * binaryBlockWidth m)) → Bool) (j : Nat) :
    weightedSum (columnWeight m t (binaryBlockWidth m) j) x <
      binaryBlockBase m * binaryBlockBase m := by
  rw [weightedSum_columnWeight]
  apply column_lt_square (binaryBlockBase m) m
    (fun k => ∑ r, rowDigit x r k)
  · exact Nat.two_pow_pos _
  · exact (binaryBlockBase_bounds m).1.le
  · intro k
    exact matrix_column_le _ (rowDigit x) (rowDigit_lt x) k

theorem rows_reconstruct {m t b : Nat} (x : Fin (m * (t * b)) → Bool) :
    (∑ r, ∑ j ∈ Finset.range t, rowDigit x r j * (2 ^ b) ^ j) =
      (∑ j ∈ Finset.range t,
        blockDigit (2 ^ b) (fun k => weightedSum (columnWeight m t b k) x) j *
          (2 ^ b) ^ j) +
        blockCarry (2 ^ b) (fun k => weightedSum (columnWeight m t b k) x) t *
          (2 ^ b) ^ t := by
  simp_rw [weightedSum_columnWeight]
  exact matrix_digits_reconstruct (2 ^ b) t (rowDigit x)

theorem rows_carry_le {m t b : Nat} (x : Fin (m * (t * b)) → Bool) (j : Nat) :
    blockCarry (2 ^ b) (fun k => weightedSum (columnWeight m t b k) x) j ≤ m := by
  induction j with
  | zero => simp [blockCarry]
  | succ j ih =>
      rw [blockCarry]
      apply Nat.div_le_of_le_mul
      have hs := matrix_column_le (2 ^ b) (rowDigit x) (rowDigit_lt x) j
      rw [← weightedSum_columnWeight] at hs
      have hp := Nat.two_pow_pos b
      have hb : 2 ^ b - 1 + 1 = 2 ^ b := by omega
      nlinarith

theorem rows_final_digit_of {m t b : Nat} (hm : m < 2 ^ b)
    (x : Fin (m * (t * b)) → Bool) :
    blockDigit (2 ^ b) (fun k => weightedSum (columnWeight m t b k) x) t =
      blockCarry (2 ^ b) (fun k => weightedSum (columnWeight m t b k) x) t := by
  have hz : weightedSum (columnWeight m t b t) x = 0 := by
    rw [weightedSum_columnWeight]
    simp [rowDigit]
  change (weightedSum (columnWeight m t b t) x +
    blockCarry (2 ^ b) (fun k => weightedSum (columnWeight m t b k) x) t) %
      (2 ^ b) = _
  rw [hz, Nat.zero_add, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (rows_carry_le x t) hm

theorem rows_output_reconstructAt {m t b : Nat} (hm : m < 2 ^ b)
    (x : Fin (m * (t * b)) → Bool) :
    (∑ r, ∑ j ∈ Finset.range t, rowDigit x r j * (2 ^ b) ^ j) =
    ∑ j ∈ Finset.range (t + 1),
      binaryValue (fun k : Fin b =>
        (blockDigit (2 ^ b) (fun h => weightedSum (columnWeight m t b h) x) j).testBit k.val) *
          (2 ^ b) ^ j := by
  have hdecode (j : Nat) :
      binaryValue (fun k : Fin b =>
        (blockDigit (2 ^ b) (fun h => weightedSum (columnWeight m t b h) x) j).testBit k.val) =
        blockDigit (2 ^ b) (fun h => weightedSum (columnWeight m t b h) x) j := by
    apply binaryValue_testBit
    exact blockDigit_lt _ _ (Nat.two_pow_pos _) _
  simp_rw [hdecode]
  rw [Finset.sum_range_succ, rows_final_digit_of hm]
  exact rows_reconstruct x

theorem rows_final_digit {m t : Nat}
    (x : Fin (m * (t * binaryBlockWidth m)) → Bool) :
    blockDigit (binaryBlockBase m)
        (fun k => weightedSum (columnWeight m t (binaryBlockWidth m) k) x) t =
      blockCarry (binaryBlockBase m)
        (fun k => weightedSum (columnWeight m t (binaryBlockWidth m) k) x) t := by
  have hz : weightedSum (columnWeight m t (binaryBlockWidth m) t) x = 0 := by
    rw [weightedSum_columnWeight]
    simp [rowDigit]
  change (weightedSum (columnWeight m t (binaryBlockWidth m) t) x +
    blockCarry (binaryBlockBase m)
      (fun k => weightedSum (columnWeight m t (binaryBlockWidth m) k) x) t) %
    binaryBlockBase m = _
  rw [hz, Nat.zero_add, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (rows_carry_le x t) (binaryBlockBase_bounds m).1

theorem rows_output_reconstruct {m t : Nat}
    (x : Fin (m * (t * binaryBlockWidth m)) → Bool) :
    (∑ r, ∑ j ∈ Finset.range t,
      rowDigit x r j * (binaryBlockBase m) ^ j) =
    ∑ j ∈ Finset.range (t + 1),
      binaryValue (fun k : Fin (binaryBlockWidth m) =>
        (blockDigit (binaryBlockBase m)
          (fun h => weightedSum (columnWeight m t (binaryBlockWidth m) h) x) j).testBit
            k.val) * (binaryBlockBase m) ^ j := by
  have hdecode (j : Nat) :
      binaryValue (fun k : Fin (binaryBlockWidth m) =>
        (blockDigit (binaryBlockBase m)
          (fun h => weightedSum (columnWeight m t (binaryBlockWidth m) h) x) j).testBit
            k.val) =
        blockDigit (binaryBlockBase m)
          (fun h => weightedSum (columnWeight m t (binaryBlockWidth m) h) x) j := by
    apply binaryValue_testBit
    exact blockDigit_lt _ _ (Nat.two_pow_pos _) _
  simp_rw [hdecode]
  rw [Finset.sum_range_succ, rows_final_digit]
  exact rows_reconstruct x

noncomputable def rowsOutputBitAt (m t b j bit : Nat) :
    ThresholdCircuit (m * (t * b)) :=
  outputBitCircuit (2 ^ b) (columnWeight m t b) j bit

@[simp] theorem eval_rowsOutputBitAt (m t b j bit : Nat) (hm : m ≤ 2 ^ b)
    (x : Fin (m * (t * b)) → Bool) :
    (rowsOutputBitAt m t b j bit).eval x =
      (blockDigit (2 ^ b) (fun h => weightedSum (columnWeight m t b h) x) j).testBit bit := by
  apply Bool.eq_iff_iff.mpr
  exact eval_outputBitCircuit (2 ^ b) (columnWeight m t b) x (Nat.two_pow_pos _)
    (columnWeight_small_of hm x) j bit

noncomputable def rowsOutputBit (m t j bit : Nat) :
    ThresholdCircuit (m * (t * binaryBlockWidth m)) :=
  outputBitCircuit (binaryBlockBase m)
    (columnWeight m t (binaryBlockWidth m)) j bit

@[simp] theorem eval_rowsOutputBit (m t j bit : Nat)
    (x : Fin (m * (t * binaryBlockWidth m)) → Bool) :
    (rowsOutputBit m t j bit).eval x =
      (blockDigit (binaryBlockBase m)
        (fun h => weightedSum (columnWeight m t (binaryBlockWidth m) h) x) j).testBit bit := by
  apply Bool.eq_iff_iff.mpr
  exact eval_outputBitCircuit (binaryBlockBase m)
    (columnWeight m t (binaryBlockWidth m)) x (Nat.two_pow_pos _)
    (columnWeight_small x) j bit

end RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitBinaryRows
