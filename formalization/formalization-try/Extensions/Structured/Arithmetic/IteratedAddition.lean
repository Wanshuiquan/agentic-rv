module

public import Extensions.Structured.Arithmetic.SmallRange
public import Extensions.Structured.Arithmetic.BinaryRows

@[expose] public section

/-!
# Constant-depth iterated addition from small block sums

The input interface is a family of natural weight functions, one per base-B
column.  Each column sum is below `B²`.  Local generate/propagate predicates
are finite two-variable truth tables, and the Boolean carry is their explicit
quadratic DNF.  Thus every output bit is an ordinary unweighted threshold
formula of constant depth and polynomial size.
-/

namespace RV.Extensions.Structured.Arithmetic

open RV.Extensions
open RV.Extensions.ThresholdCircuit

variable {n : Nat}

noncomputable section

/-- The numeric column sum selected by one weight function. -/
def columnSum (weight : Nat → Fin n → Nat) (x : Fin n → Bool) (j : Nat) : Nat :=
  weightedSum (weight j) x

def smallBound (B : Nat) : Nat := B * B - 1

/-- Local generate, tabulated from two neighboring column sums. -/
def generateCircuit (B : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    ThresholdCircuit n :=
  truthTable2 (weight j) (weight (j - 1)) (smallBound B) (smallBound B)
    (fun s prev => decide (B ≤ s % B + prev / B))

/-- Local propagate, tabulated from two neighboring column sums. -/
def propagateCircuit (B : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    ThresholdCircuit n :=
  truthTable2 (weight j) (weight (j - 1)) (smallBound B) (smallBound B)
    (fun s prev => decide (s % B + prev / B = B - 1))

@[simp] theorem eval_generateCircuit (B : Nat) (weight : Nat → Fin n → Nat)
    (x : Fin n → Bool) (hB : 0 < B)
    (hsmall : ∀ j, columnSum weight x j < B * B) (j : Nat) :
    (generateCircuit B weight j).eval x = true ↔
      blockGenerate B (columnSum weight x) j = true := by
  simp only [generateCircuit]
  rw [eval_truthTable2]
  · rfl
  · exact Nat.le_sub_one_of_lt (hsmall j)
  · exact Nat.le_sub_one_of_lt (hsmall (j - 1))

@[simp] theorem eval_propagateCircuit (B : Nat) (weight : Nat → Fin n → Nat)
    (x : Fin n → Bool) (hB : 0 < B)
    (hsmall : ∀ j, columnSum weight x j < B * B) (j : Nat) :
    (propagateCircuit B weight j).eval x = true ↔
      blockPropagate B (columnSum weight x) j = true := by
  simp only [propagateCircuit]
  rw [eval_truthTable2]
  · rfl
  · exact Nat.le_sub_one_of_lt (hsmall j)
  · exact Nat.le_sub_one_of_lt (hsmall (j - 1))

/-- One DNF term: generate at `i`, then propagate at every boundary through
`j`.  Slot zero holds the generate gate; slots `1..j` hold the needed
propagates or harmless true constants. -/
def carryTerm (B : Nat) (weight : Nat → Fin n → Nat) (j : Nat) (i : Fin j) :
    ThresholdCircuit n :=
  andMany fun slot : Fin (j + 1) =>
    if slot.val = 0 then generateCircuit B weight (i.val + 1)
    else if i.val + 1 < slot.val then propagateCircuit B weight slot.val
    else .const true

/-- Closed carry DNF, with one term for each possible generating boundary. -/
def carryCircuit (B : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    ThresholdCircuit n :=
  orMany fun i : Fin j => carryTerm B weight j i

theorem eval_carryCircuit (B : Nat) (weight : Nat → Fin n → Nat)
    (x : Fin n → Bool) (hB : 0 < B)
    (hsmall : ∀ j, columnSum weight x j < B * B) (j : Nat) :
    (carryCircuit B weight j).eval x = true ↔
      ripple (blockGenerate B (columnSum weight x))
        (blockPropagate B (columnSum weight x)) j = true := by
  rw [ripple_true_iff]
  simp only [carryCircuit, eval_orMany, carryTerm, eval_andMany]
  constructor
  · rintro ⟨i, hi⟩
    have hgen := hi ⟨0, by omega⟩
    simp only [Fin.isValue, ↓reduceIte] at hgen
    have hgen' := (eval_generateCircuit B weight x hB hsmall (i.val + 1)).mp hgen
    refine ⟨i.val + 1, by omega, by omega, hgen', ?_⟩
    intro h hih hhj
    have hhpos : h ≠ 0 := by omega
    have hslot := hi ⟨h, by omega⟩
    simp only [hhpos, ↓reduceIte, hih, eval_propagateCircuit B weight x hB hsmall,
      ite_true] at hslot
    exact hslot
  · rintro ⟨i, hi0, hij, hgen, hprop⟩
    let ii : Fin j := ⟨i - 1, by omega⟩
    refine ⟨ii, ?_⟩
    intro slot
    by_cases hzero : slot.val = 0
    · rw [if_pos hzero]
      have hii : ii.val + 1 = i := by dsimp [ii]; omega
      simpa [hii] using (eval_generateCircuit B weight x hB hsmall i).mpr hgen
    · simp only [hzero, ↓reduceIte]
      by_cases hafter : ii.val + 1 < slot.val
      · simp only [hafter, ite_true]
        apply (eval_propagateCircuit B weight x hB hsmall slot.val).mpr
        exact hprop slot.val (by dsimp [ii] at hafter ⊢; omega) (by omega)
      · rw [if_neg hafter]
        simp [ThresholdCircuit.eval]

/-- Equality form of `eval_carryCircuit`, convenient for circuit composition. -/
theorem eval_carryCircuit_eq (B : Nat) (weight : Nat → Fin n → Nat)
    (x : Fin n → Bool) (hB : 0 < B)
    (hsmall : ∀ j, columnSum weight x j < B * B) (j : Nat) :
    (carryCircuit B weight j).eval x =
      ripple (blockGenerate B (columnSum weight x))
        (blockPropagate B (columnSum weight x)) j := by
  apply Bool.eq_iff_iff.mpr
  exact eval_carryCircuit B weight x hB hsmall j

/-- Select `whenFalse` or `whenTrue` with an ordinary Boolean circuit. -/
def selectCircuit (selector whenFalse whenTrue : ThresholdCircuit n) :
    ThresholdCircuit n :=
  or2 (and2 (.neg selector) whenFalse) (and2 selector whenTrue)

@[simp] theorem eval_selectCircuit (selector whenFalse whenTrue : ThresholdCircuit n)
    (x : Fin n → Bool) :
    (selectCircuit selector whenFalse whenTrue).eval x =
      if selector.eval x then whenTrue.eval x else whenFalse.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [selectCircuit]
  rw [eval_or2, eval_and2, eval_and2]
  cases hs : selector.eval x <;> simp [ThresholdCircuit.eval, hs]

/-- One output bit of block zero. -/
def outputBitZero (B : Nat) (weight : Nat → Fin n → Nat) (bit : Nat) :
    ThresholdCircuit n :=
  truthTable1 (weight 0) (smallBound B)
    (fun s => (s % B).testBit bit)

/-- One output bit of a successor block. -/
def outputBitSucc (B : Nat) (weight : Nat → Fin n → Nat) (j bit : Nat) :
    ThresholdCircuit n :=
  selectCircuit (carryCircuit B weight j)
    (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
      (fun s prev => (blockOutput B s prev false).testBit bit))
    (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
      (fun s prev => (blockOutput B s prev true).testBit bit))

/-- One output bit of the iterated sum's requested base-B block. -/
def outputBitCircuit (B : Nat) (weight : Nat → Fin n → Nat) (j bit : Nat) :
    ThresholdCircuit n :=
  match j with
  | 0 => outputBitZero B weight bit
  | j + 1 => outputBitSucc B weight j bit

theorem eval_outputBitCircuit (B : Nat) (weight : Nat → Fin n → Nat)
    (x : Fin n → Bool) (hB : 0 < B)
    (hsmall : ∀ j, columnSum weight x j < B * B) (j bit : Nat) :
    (outputBitCircuit B weight j bit).eval x = true ↔
      (blockDigit B (columnSum weight x) j).testBit bit = true := by
  cases j with
  | zero =>
      simp only [outputBitCircuit, outputBitZero]
      rw [eval_truthTable1]
      · rw [blockDigit_zero]
        rfl
      · exact Nat.le_sub_one_of_lt (hsmall 0)
  | succ j =>
      simp only [outputBitCircuit, outputBitSucc, eval_selectCircuit]
      rw [eval_carryCircuit_eq B weight x hB hsmall j]
      have hcur : columnSum weight x (j + 1) ≤ smallBound B :=
        Nat.le_sub_one_of_lt (hsmall (j + 1))
      have hprev : columnSum weight x j ≤ smallBound B :=
        Nat.le_sub_one_of_lt (hsmall j)
      rw [blockDigit_succ_testBit B (columnSum weight x) hB hsmall j bit]
      cases hr : ripple (blockGenerate B (columnSum weight x))
          (blockPropagate B (columnSum weight x)) j
      · simp only [hr, Bool.false_eq_true, if_false]
        exact eval_truthTable2 _ _ _ _ _ x hcur hprev
      · simp only [hr, if_true]
        exact eval_truthTable2 _ _ _ _ _ x hcur hprev

/-! ### Uniform constant-depth and polynomial size bounds -/

/-- A common budget for any local two-column truth table. -/
def localTableBudget (B wireBudget : Nat) : Nat :=
  1 + (smallBound B + 1) *
    (1 + (smallBound B + 1) * (9 + 4 * wireBudget))

/-- A quadratic DNF budget for the carry through `j` boundaries. -/
def carryBudget (B wireBudget j : Nat) : Nat :=
  1 + j * (1 + (j + 1) * localTableBudget B wireBudget)

/-- Budget for one selected output bit of successor block `j+1`. -/
def outputBitBudget (B wireBudget j : Nat) : Nat :=
  6 + 2 * localTableBudget B wireBudget +
    2 * j * (1 + (j + 1) * localTableBudget B wireBudget)

/-- Budget for one bit in block zero. -/
def outputZeroBudget (B wireBudget : Nat) : Nat :=
  1 + (smallBound B + 1) * (4 + 2 * wireBudget)

private theorem local_table_size_le (B wireBudget : Nat)
    (weight : Nat → Fin n → Nat)
    (hweight : ∀ j, (∑ i, weight j i) ≤ wireBudget) (j : Nat)
    (f : Nat → Nat → Bool) :
    (truthTable2 (weight j) (weight (j - 1)) (smallBound B) (smallBound B) f).size ≤
      localTableBudget B wireBudget := by
  refine (size_truthTable2_le _ _ _ _ _).trans ?_
  simp only [localTableBudget]
  have h₁ := hweight j
  have h₂ := hweight (j - 1)
  have hcoef :
      9 + 2 * ((∑ i, weight j i) + ∑ i, weight (j - 1) i) ≤
        9 + 4 * wireBudget := by omega
  have hinner :
      1 + (smallBound B + 1) *
          (9 + 2 * ((∑ i, weight j i) + ∑ i, weight (j - 1) i)) ≤
        1 + (smallBound B + 1) * (9 + 4 * wireBudget) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hcoef) 1
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hinner) 1

private theorem atom_size_le (B wireBudget : Nat)
    (weight : Nat → Fin n → Nat)
    (hweight : ∀ j, (∑ i, weight j i) ≤ wireBudget) (j : Nat) :
    (generateCircuit B weight j).size ≤ localTableBudget B wireBudget ∧
    (propagateCircuit B weight j).size ≤ localTableBudget B wireBudget := by
  constructor
  · simpa [generateCircuit] using
      local_table_size_le B wireBudget weight hweight j
        (fun s prev => decide (B ≤ s % B + prev / B))
  · simpa [propagateCircuit] using
      local_table_size_le B wireBudget weight hweight j
        (fun s prev => decide (s % B + prev / B = B - 1))

theorem size_carryCircuit_le (B wireBudget : Nat)
    (weight : Nat → Fin n → Nat)
    (hweight : ∀ j, (∑ i, weight j i) ≤ wireBudget) (j : Nat) :
    (carryCircuit B weight j).size ≤ carryBudget B wireBudget j := by
  simp only [carryCircuit, size_orMany, carryBudget]
  apply Nat.add_le_add_left
  calc
    (∑ i : Fin j, (carryTerm B weight j i).size) ≤
      ∑ _i : Fin j, (1 + (j + 1) * localTableBudget B wireBudget) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [carryTerm, size_andMany]
        apply Nat.add_le_add_left
        calc
          (∑ slot : Fin (j + 1),
            (if slot.val = 0 then generateCircuit B weight (i.val + 1)
            else if i.val + 1 < slot.val then propagateCircuit B weight slot.val
            else .const true).size) ≤
            ∑ _slot : Fin (j + 1), localTableBudget B wireBudget := by
              apply Finset.sum_le_sum
              intro slot _
              split
              · exact (atom_size_le B wireBudget weight hweight (i.val + 1)).1
              · split
                · exact (atom_size_le B wireBudget weight hweight slot.val).2
                · simp only [ThresholdCircuit.size, localTableBudget]
                  omega
            _ = (j + 1) * localTableBudget B wireBudget := by simp
    _ = j * (1 + (j + 1) * localTableBudget B wireBudget) := by simp

theorem depth_carryCircuit_le (B : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    (carryCircuit B weight j).depth ≤ 8 := by
  simp only [carryCircuit, depth_orMany]
  have hsup : Finset.univ.sup (fun i : Fin j => (carryTerm B weight j i).depth) ≤ 7 := by
    apply Finset.sup_le
    intro i _
    simp only [carryTerm, depth_andMany]
    have hinner : Finset.univ.sup (fun slot : Fin (j + 1) =>
        (if slot.val = 0 then generateCircuit B weight (i.val + 1)
        else if i.val + 1 < slot.val then propagateCircuit B weight slot.val
        else .const true).depth) ≤ 6 := by
      apply Finset.sup_le
      intro slot _
      split
      · exact depth_truthTable2_le _ _ _ _ _
      · split
        · exact depth_truthTable2_le _ _ _ _ _
        · simp [ThresholdCircuit.depth]
    omega
  omega

theorem size_outputBitZero_le (B wireBudget : Nat)
    (weight : Nat → Fin n → Nat)
    (hweight : ∀ j, (∑ i, weight j i) ≤ wireBudget) (bit : Nat) :
    (outputBitZero B weight bit).size ≤ outputZeroBudget B wireBudget := by
  refine (size_truthTable1_le _ _ _).trans ?_
  simp only [outputZeroBudget]
  have hw := hweight 0
  nlinarith

theorem size_selectCircuit (selector whenFalse whenTrue : ThresholdCircuit n) :
    (selectCircuit selector whenFalse whenTrue).size =
      4 + 2 * selector.size + whenFalse.size + whenTrue.size := by
  simp only [selectCircuit, size_or2, size_and2, ThresholdCircuit.size]
  omega

theorem size_outputBitSucc_le (B wireBudget : Nat)
    (weight : Nat → Fin n → Nat)
    (hweight : ∀ j, (∑ i, weight j i) ≤ wireBudget) (j bit : Nat) :
    (outputBitSucc B weight j bit).size ≤ outputBitBudget B wireBudget j := by
  rw [outputBitSucc, size_selectCircuit]
  have hc := size_carryCircuit_le B wireBudget weight hweight j
  have hf := local_table_size_le B wireBudget weight hweight (j + 1)
    (fun s prev => (blockOutput B s prev false).testBit bit)
  have ht := local_table_size_le B wireBudget weight hweight (j + 1)
    (fun s prev => (blockOutput B s prev true).testBit bit)
  simp only [Nat.add_sub_cancel] at hf ht
  calc
    4 + 2 * (carryCircuit B weight j).size +
        (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
          (fun s prev => (blockOutput B s prev false).testBit bit)).size +
        (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
          (fun s prev => (blockOutput B s prev true).testBit bit)).size ≤
      4 + 2 * carryBudget B wireBudget j + 2 * localTableBudget B wireBudget := by omega
    _ = outputBitBudget B wireBudget j := by
      simp [carryBudget, outputBitBudget]
      ring

/-! ### Concrete iterated addition of ordinary binary rows -/

/-- Output bit `bit` of block `j` for `m` ordinary binary input rows. -/
noncomputable def binaryRowsOutputBit (m t j bit : Nat) :
    ThresholdCircuit (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) :=
  outputBitCircuit (binaryBlockBase m)
    (binaryColumnWeight m t (binaryBlockWidth m)) j bit

theorem eval_binaryRowsOutputBit {m t : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) → Bool)
    (j bit : Nat) :
    (binaryRowsOutputBit m t j bit).eval x = true ↔
      (blockDigit (binaryBlockBase m)
        (fun k => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) k) x) j).testBit bit =
          true := by
  apply eval_outputBitCircuit
  · exact Nat.two_pow_pos _
  · exact binaryColumnWeight_small x

/-- Decode the `b` output circuits of one block as an ordinary binary digit. -/
noncomputable def binaryRowsOutputDigit {m t : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) → Bool)
    (j : Nat) : Nat :=
  binaryValue (fun bit : Fin (binaryBlockWidth m) =>
    (binaryRowsOutputBit m t j bit.val).eval x)

theorem binaryRowsOutputDigit_eq {m t : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) → Bool)
    (j : Nat) :
    binaryRowsOutputDigit x j =
      blockDigit (binaryBlockBase m)
        (fun k => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) k) x) j := by
  let d := blockDigit (binaryBlockBase m)
    (fun k => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) k) x) j
  have hd : d < 2 ^ binaryBlockWidth m := by
    exact blockDigit_lt _ _ (Nat.two_pow_pos _) _
  rw [binaryRowsOutputDigit]
  have heval : ∀ bit : Fin (binaryBlockWidth m),
      (binaryRowsOutputBit m t j bit.val).eval x = d.testBit bit.val := by
    intro bit
    apply Bool.eq_iff_iff.mpr
    exact eval_binaryRowsOutputBit x j bit.val
  simp_rw [heval]
  exact binaryValue_testBit _ d hd

/-- Decoding all `t+1` output blocks gives exactly the sum of all input rows.
The last block is the bounded final carry. -/
theorem binaryRowsOutput_reconstruct {m t : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) → Bool) :
    (∑ j ∈ Finset.range (t + 1),
      binaryRowsOutputDigit x j * (binaryBlockBase m)^j) =
    ∑ r, ∑ j ∈ Finset.range t,
      binaryRowDigit x r j * (binaryBlockBase m)^j := by
  rw [Finset.sum_range_succ]
  simp_rw [binaryRowsOutputDigit_eq]
  rw [binaryRows_final_digit x]
  symm
  exact binaryRows_reconstruct x

theorem size_binaryRowsOutputBit_le (m t j bit : Nat) :
    (binaryRowsOutputBit m t (j + 1) bit).size ≤
      outputBitBudget (binaryBlockBase m)
        (m * (binaryBlockBase m - 1)) j := by
  apply size_outputBitSucc_le
  intro k
  exact binaryColumnWeight_sum_le m t (binaryBlockWidth m) k

theorem depth_outputBitCircuit_le (B : Nat) (weight : Nat → Fin n → Nat)
    (j bit : Nat) : (outputBitCircuit B weight j bit).depth ≤ 11 := by
  cases j with
  | zero =>
      have h := depth_truthTable1_le (weight 0) (smallBound B)
        (fun s => (s % B).testBit bit)
      simpa [outputBitCircuit, outputBitZero] using h.trans (by omega)
  | succ j =>
      simp only [outputBitCircuit, outputBitSucc, selectCircuit]
      refine (depth_or2_le _ _).trans ?_
      have hc := depth_carryCircuit_le B weight j
      have hf :
          (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
            (fun s prev => (blockOutput B s prev false).testBit bit)).depth ≤ 6 :=
        depth_truthTable2_le _ _ _ _ _
      have ht :
          (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
            (fun s prev => (blockOutput B s prev true).testBit bit)).depth ≤ 6 :=
        depth_truthTable2_le _ _ _ _ _
      have hl := depth_and2_le (.neg (carryCircuit B weight j))
        (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
          (fun s prev => (blockOutput B s prev false).testBit bit))
      have hr := depth_and2_le (carryCircuit B weight j)
        (truthTable2 (weight (j + 1)) (weight j) (smallBound B) (smallBound B)
          (fun s prev => (blockOutput B s prev true).testBit bit))
      simp only [ThresholdCircuit.depth] at hl
      omega

theorem depth_binaryRowsOutputBit_le (m t j bit : Nat) :
    (binaryRowsOutputBit m t j bit).depth ≤ 11 :=
  depth_outputBitCircuit_le _ _ _ _

end

end RV.Extensions.Structured.Arithmetic
