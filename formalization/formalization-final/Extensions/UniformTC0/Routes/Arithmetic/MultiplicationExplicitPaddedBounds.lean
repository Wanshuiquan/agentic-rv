module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitUniformSource

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic

variable {n : Nat}

@[simp] theorem size_paddedWeightedThreshold (cap : Nat) (weight : Fin n → Nat)
    (cutoff : Nat) :
    (paddedWeightedThreshold cap weight cutoff).size = 1 + n * cap := by
  simp only [paddedWeightedThreshold, ThresholdCircuit.size]
  congr 1
  calc
    (∑ i : Fin (n * cap), (paddedChild cap weight i).size) =
        ∑ _i : Fin (n * cap), 1 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [paddedChild]
      split <;> rfl
    _ = n * cap := by simp

@[simp] theorem size_paddedWeightedEq (cap : Nat) (weight : Fin n → Nat)
    (value : Nat) :
    (paddedWeightedEq cap weight value).size = 4 + 2 * (n * cap) := by
  simp [paddedWeightedEq, size_and2, ThresholdCircuit.size]
  omega

 theorem size_paddedTruthTable1_le (cap : Nat) (weight : Fin n → Nat)
    (bound : Nat) (f : Nat → Bool) :
    (paddedTruthTable1 cap weight bound f).size ≤
      1 + (bound + 1) * (4 + 2 * (n * cap)) := by
  simp only [paddedTruthTable1, size_orMany]
  apply Nat.add_le_add_left
  calc
    (∑ value : Fin (bound + 1),
      (if f value then paddedWeightedEq cap weight value else .const false).size) ≤
      ∑ _value : Fin (bound + 1), (4 + 2 * (n * cap)) := by
        apply Finset.sum_le_sum
        intro value _
        split
        · rw [size_paddedWeightedEq]
        · simp [ThresholdCircuit.size]
          omega
    _ = (bound + 1) * (4 + 2 * (n * cap)) := by simp

 theorem size_paddedTruthTable2_le (cap : Nat) (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) :
    (paddedTruthTable2 cap weight₁ weight₂ bound₁ bound₂ f).size ≤
      1 + (bound₁ + 1) * (1 + (bound₂ + 1) * (9 + 4 * (n * cap))) := by
  simp only [paddedTruthTable2, size_orMany]
  apply Nat.add_le_add_left
  calc
    (∑ value₁ : Fin (bound₁ + 1),
      (orMany fun value₂ : Fin (bound₂ + 1) =>
        if f value₁ value₂ then
          and2 (paddedWeightedEq cap weight₁ value₁)
            (paddedWeightedEq cap weight₂ value₂)
        else .const false).size) ≤
      ∑ _value₁ : Fin (bound₁ + 1),
        (1 + (bound₂ + 1) * (9 + 4 * (n * cap))) := by
          apply Finset.sum_le_sum
          intro value₁ _
          simp only [size_orMany]
          apply Nat.add_le_add_left
          calc
            (∑ value₂ : Fin (bound₂ + 1),
              (if f value₁ value₂ then
                and2 (paddedWeightedEq cap weight₁ value₁)
                  (paddedWeightedEq cap weight₂ value₂)
              else .const false).size) ≤
              ∑ _value₂ : Fin (bound₂ + 1), (9 + 4 * (n * cap)) := by
                apply Finset.sum_le_sum
                intro value₂ _
                split
                · simp [size_and2, size_paddedWeightedEq]
                  omega
                · simp [ThresholdCircuit.size]
                  omega
            _ = (bound₂ + 1) * (9 + 4 * (n * cap)) := by simp
    _ = (bound₁ + 1) * (1 + (bound₂ + 1) * (9 + 4 * (n * cap))) := by simp

 theorem size_paddedLocal_le (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (f : Nat → Nat → Bool) :
    (paddedTruthTable2 cap (weight j) (weight (j - 1))
      (smallBound base) (smallBound base) f).size ≤
      localTableBudget base (n * cap) := by
  exact size_paddedTruthTable2_le cap _ _ _ _ _

 theorem size_paddedCarry_le (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) :
    (paddedCarry base cap weight j).size ≤ carryBudget base (n * cap) j := by
  simp only [paddedCarry, size_orMany, carryBudget]
  apply Nat.add_le_add_left
  calc
    (∑ i : Fin j, (paddedCarryTerm base cap weight j i).size) ≤
      ∑ _i : Fin j, (1 + (j + 1) * localTableBudget base (n * cap)) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [paddedCarryTerm, size_andMany]
        apply Nat.add_le_add_left
        calc
          (∑ slot : Fin (j + 1),
            (if slot.val = 0 then paddedGenerate base cap weight (i.val + 1)
            else if i.val + 1 < slot.val then paddedPropagate base cap weight slot.val
            else .const true).size) ≤
            ∑ _slot : Fin (j + 1), localTableBudget base (n * cap) := by
              apply Finset.sum_le_sum
              intro slot _
              split
              · exact size_paddedLocal_le base cap weight (i.val + 1) _
              · split
                · exact size_paddedLocal_le base cap weight slot.val _
                · simp [ThresholdCircuit.size, localTableBudget]
          _ = (j + 1) * localTableBudget base (n * cap) := by simp
    _ = j * (1 + (j + 1) * localTableBudget base (n * cap)) := by simp

 theorem size_paddedSelect (selector whenFalse whenTrue : ThresholdCircuit n) :
    (paddedSelect selector whenFalse whenTrue).size =
      4 + 2 * selector.size + whenFalse.size + whenTrue.size := by
  simp [paddedSelect, size_or2, size_and2, ThresholdCircuit.size]
  omega

 theorem size_paddedOutputZero_le (base cap : Nat) (weight : Nat → Fin n → Nat)
    (bit : Nat) :
    (paddedOutputZero base cap weight bit).size ≤ outputZeroBudget base (n * cap) := by
  refine (size_paddedTruthTable1_le cap _ _ _).trans ?_
  simp [outputZeroBudget]

 theorem size_paddedOutputSucc_le (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j bit : Nat) :
    (paddedOutputSucc base cap weight j bit).size ≤
      outputBitBudget base (n * cap) j := by
  rw [paddedOutputSucc, size_paddedSelect]
  have hc := size_paddedCarry_le base cap weight j
  have hf :
      (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base)
        (smallBound base) (fun s prev => (blockOutput base s prev false).testBit bit)).size ≤
        localTableBudget base (n * cap) :=
    size_paddedLocal_le base cap weight (j + 1) _
  have ht :
      (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base)
        (smallBound base) (fun s prev => (blockOutput base s prev true).testBit bit)).size ≤
        localTableBudget base (n * cap) :=
    size_paddedLocal_le base cap weight (j + 1) _
  calc
    4 + 2 * (paddedCarry base cap weight j).size +
        (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base)
          (smallBound base) (fun s prev => (blockOutput base s prev false).testBit bit)).size +
        (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base)
          (smallBound base) (fun s prev => (blockOutput base s prev true).testBit bit)).size ≤
      4 + 2 * carryBudget base (n * cap) j + 2 * localTableBudget base (n * cap) := by omega
    _ = outputBitBudget base (n * cap) j := by
      simp [carryBudget, outputBitBudget]
      ring

 theorem size_paddedOutputBit_le (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j bit maxJ : Nat) (hj : j ≤ maxJ) :
    (paddedOutputBit base cap weight j bit).size ≤
      outputZeroBudget base (n * cap) + outputBitBudget base (n * cap) maxJ := by
  cases j with
  | zero => exact (size_paddedOutputZero_le base cap weight bit).trans (Nat.le_add_right _ _)
  | succ j =>
      have hs := size_paddedOutputSucc_le base cap weight j bit
      have hm : outputBitBudget base (n * cap) j ≤ outputBitBudget base (n * cap) maxJ := by
        unfold outputBitBudget localTableBudget
        gcongr <;> omega
      exact hs.trans (hm.trans (Nat.le_add_left _ _))

 theorem depth_paddedWeightedThreshold (cap : Nat) (weight : Fin n → Nat)
    (cutoff : Nat) : (paddedWeightedThreshold cap weight cutoff).depth = 1 := by
  simp only [paddedWeightedThreshold, ThresholdCircuit.depth]
  have hs : (Finset.univ.sup fun i : Fin (n * cap) =>
      (paddedChild cap weight i).depth) = 0 := by
    apply Finset.sup_eq_zero.mpr
    intro i _
    simp only [paddedChild]
    split <;> rfl
  omega

 theorem depth_paddedWeightedEq_le (cap : Nat) (weight : Fin n → Nat) (value : Nat) :
    (paddedWeightedEq cap weight value).depth ≤ 3 := by
  refine (depth_and2_le _ _).trans ?_
  simp [paddedWeightedEq, depth_paddedWeightedThreshold, ThresholdCircuit.depth]

 theorem depth_paddedTruthTable1_le (cap : Nat) (weight : Fin n → Nat)
    (bound : Nat) (f : Nat → Bool) :
    (paddedTruthTable1 cap weight bound f).depth ≤ 4 := by
  simp only [paddedTruthTable1, depth_orMany]
  have hs : (Finset.univ.sup fun value : Fin (bound + 1) =>
      (if f value then paddedWeightedEq cap weight value else .const false).depth) ≤ 3 := by
    apply Finset.sup_le
    intro value _
    split
    · exact depth_paddedWeightedEq_le cap weight value
    · simp [ThresholdCircuit.depth]
  omega

 theorem depth_paddedTruthTable2_le (cap : Nat) (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) :
    (paddedTruthTable2 cap weight₁ weight₂ bound₁ bound₂ f).depth ≤ 6 := by
  simp only [paddedTruthTable2, depth_orMany]
  have hs : (Finset.univ.sup fun value₁ : Fin (bound₁ + 1) =>
      1 + Finset.univ.sup fun value₂ : Fin (bound₂ + 1) =>
        (if f value₁ value₂ then
          and2 (paddedWeightedEq cap weight₁ value₁)
            (paddedWeightedEq cap weight₂ value₂)
        else .const false).depth) ≤ 5 := by
    apply Finset.sup_le
    intro value₁ _
    have hi : (Finset.univ.sup fun value₂ : Fin (bound₂ + 1) =>
        (if f value₁ value₂ then
          and2 (paddedWeightedEq cap weight₁ value₁)
            (paddedWeightedEq cap weight₂ value₂)
        else .const false).depth) ≤ 4 := by
      apply Finset.sup_le
      intro value₂ _
      split
      · refine (depth_and2_le _ _).trans ?_
        have h₁ := depth_paddedWeightedEq_le cap weight₁ value₁
        have h₂ := depth_paddedWeightedEq_le cap weight₂ value₂
        omega
      · simp [ThresholdCircuit.depth]
    omega
  omega

 theorem depth_paddedCarry_le (base cap : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    (paddedCarry base cap weight j).depth ≤ 8 := by
  simp only [paddedCarry, depth_orMany]
  have hs : (Finset.univ.sup fun i : Fin j => (paddedCarryTerm base cap weight j i).depth) ≤ 7 := by
    apply Finset.sup_le
    intro i _
    simp only [paddedCarryTerm, depth_andMany]
    have hi : (Finset.univ.sup fun slot : Fin (j + 1) =>
        (if slot.val = 0 then paddedGenerate base cap weight (i.val + 1)
        else if i.val + 1 < slot.val then paddedPropagate base cap weight slot.val
        else .const true).depth) ≤ 6 := by
      apply Finset.sup_le
      intro slot _
      split
      · exact depth_paddedTruthTable2_le _ _ _ _ _ _
      · split
        · exact depth_paddedTruthTable2_le _ _ _ _ _ _
        · simp [ThresholdCircuit.depth]
    omega
  omega

 theorem depth_paddedOutputBit_le (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j bit : Nat) : (paddedOutputBit base cap weight j bit).depth ≤ 11 := by
  cases j with
  | zero =>
      have h := depth_paddedTruthTable1_le cap (weight 0) (smallBound base)
        (fun value => (value % base).testBit bit)
      have hh : (paddedTruthTable1 cap (weight 0) (smallBound base)
          (fun value => (value % base).testBit bit)).depth ≤ 11 := h.trans (by omega)
      simpa [paddedOutputBit, paddedOutputZero] using hh
  | succ j =>
      simp only [paddedOutputBit, paddedOutputSucc, paddedSelect]
      refine (depth_or2_le _ _).trans ?_
      have hc := depth_paddedCarry_le base cap weight j
      have hf := depth_paddedTruthTable2_le cap (weight (j + 1)) (weight j)
        (smallBound base) (smallBound base)
        (fun s prev => (blockOutput base s prev false).testBit bit)
      have ht := depth_paddedTruthTable2_le cap (weight (j + 1)) (weight j)
        (smallBound base) (smallBound base)
        (fun s prev => (blockOutput base s prev true).testBit bit)
      have hleft := depth_and2_le (.neg (paddedCarry base cap weight j))
        (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base)
          (smallBound base) (fun s prev => (blockOutput base s prev false).testBit bit))
      have hright := depth_and2_le (paddedCarry base cap weight j)
        (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base)
          (smallBound base) (fun s prev => (blockOutput base s prev true).testBit bit))
      simp only [ThresholdCircuit.depth] at hleft
      omega

end RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication
