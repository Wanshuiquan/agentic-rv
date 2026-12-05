module

public import Extensions.Route3.Circuits

@[expose] public section

/-!
# Small-range arithmetic with ordinary threshold formulas

A bounded natural weighted sum is implemented without weighted gates: input
`i` is copied `weight i` times into one ordinary unweighted threshold gate.
Equality gates and finite one- and two-variable truth tables are then built at
constant depth with explicit polynomial size bounds.
-/

namespace RV.Extensions.Structured.Arithmetic

open RV.Extensions
open RV.Extensions.ThresholdCircuit

variable {n : Nat}

noncomputable section

/-- The finite type of replicated input wires. -/
abbrev ReplicatedWire (weight : Fin n → Nat) :=
  Σ i : Fin n, Fin (weight i)

/-- Which original input supplies a replicated wire. -/
def replicatedIndex (weight : Fin n → Nat)
    (j : Fin (Fintype.card (ReplicatedWire weight))) : Fin n :=
  ((Fintype.equivFin (ReplicatedWire weight)).symm j).1

private theorem replicated_indicator_sum (weight : Fin n → Nat)
    (x : Fin n → Bool) :
    (∑ j : Fin (Fintype.card (ReplicatedWire weight)),
      if x (replicatedIndex weight j) then (1 : Nat) else 0) =
    ∑ i : Fin n, if x i then weight i else 0 := by
  have hsigma :
      (∑ j : Fin (Fintype.card (ReplicatedWire weight)),
        if x (replicatedIndex weight j) then (1 : Nat) else 0) =
      ∑ s : ReplicatedWire weight, if x s.1 then (1 : Nat) else 0 := by
    simpa [replicatedIndex, Equiv.symm_apply_apply] using
      (Equiv.sum_comp (Fintype.equivFin (ReplicatedWire weight))
        (fun j : Fin (Fintype.card (ReplicatedWire weight)) =>
          if x (replicatedIndex weight j) then (1 : Nat) else 0)).symm
  rw [hsigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> simp [hx]

/-- An ordinary unweighted threshold formula for a natural weighted sum. -/
def weightedThreshold (weight : Fin n → Nat) (cutoff : Nat) :
    ThresholdCircuit n :=
  .threshold (Fintype.card (ReplicatedWire weight)) cutoff
    (fun j => .input (replicatedIndex weight j))

@[simp] theorem eval_weightedThreshold (weight : Fin n → Nat) (cutoff : Nat)
    (x : Fin n → Bool) :
    (weightedThreshold weight cutoff).eval x = true ↔
      cutoff ≤ ∑ i, if x i then weight i else 0 := by
  change decide (cutoff ≤ ∑ j,
    if x (replicatedIndex weight j) then (1 : Nat) else 0) = true ↔ _
  rw [decide_eq_true_eq, replicated_indicator_sum]

@[simp] theorem size_weightedThreshold (weight : Fin n → Nat) (cutoff : Nat) :
    (weightedThreshold weight cutoff).size = 1 + ∑ i, weight i := by
  simp only [weightedThreshold, ThresholdCircuit.size, ThresholdCircuit.size]
  rw [Fintype.card_sigma]
  simp

@[simp] theorem depth_weightedThreshold (weight : Fin n → Nat) (cutoff : Nat) :
    (weightedThreshold weight cutoff).depth = 1 := by
  simp [weightedThreshold, ThresholdCircuit.depth]

/-- The weighted sum represented by a Boolean input. -/
def weightedSum (weight : Fin n → Nat) (x : Fin n → Bool) : Nat :=
  ∑ i, if x i then weight i else 0

/-- Equality to one value, using thresholds at `value` and `value+1`. -/
def weightedEq (weight : Fin n → Nat) (value : Nat) : ThresholdCircuit n :=
  and2 (weightedThreshold weight value)
    (.neg (weightedThreshold weight (value + 1)))

@[simp] theorem eval_weightedEq (weight : Fin n → Nat) (value : Nat)
    (x : Fin n → Bool) :
    (weightedEq weight value).eval x = true ↔ weightedSum weight x = value := by
  unfold weightedSum
  rw [weightedEq, eval_and2]
  constructor
  · rintro ⟨hle, hnle⟩
    have h₁ := (eval_weightedThreshold weight value x).mp hle
    have h₂ : ¬ value + 1 ≤ ∑ i, if x i then weight i else 0 := by
      intro h
      have ht := (eval_weightedThreshold weight (value + 1) x).mpr (by
        simpa [weightedSum] using h)
      simp only [ThresholdCircuit.eval, ht, Bool.not_true] at hnle
      contradiction
    omega
  · intro heq
    refine ⟨(eval_weightedThreshold weight value x).mpr (by omega), ?_⟩
    have hfalse : (weightedThreshold weight (value + 1)).eval x = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := (eval_weightedThreshold weight (value + 1) x).mp ht
      omega
    simp [ThresholdCircuit.eval, hfalse]

theorem size_weightedEq (weight : Fin n → Nat) (value : Nat) :
    (weightedEq weight value).size = 4 + 2 * ∑ i, weight i := by
  rw [weightedEq, size_and2]
  simp only [ThresholdCircuit.size, size_weightedThreshold]
  omega

theorem depth_weightedEq_le (weight : Fin n → Nat) (value : Nat) :
    (weightedEq weight value).depth ≤ 3 := by
  refine (depth_and2_le _ _).trans ?_
  simp only [ThresholdCircuit.depth, depth_weightedThreshold]
  omega

/-- An arbitrary predicate of one weighted sum, tabulated on `0..bound`. -/
def truthTable1 (weight : Fin n → Nat) (bound : Nat) (f : Nat → Bool) :
    ThresholdCircuit n :=
  orMany fun value : Fin (bound + 1) =>
    if f value then weightedEq weight value else .const false

@[simp] theorem eval_truthTable1 (weight : Fin n → Nat) (bound : Nat)
    (f : Nat → Bool) (x : Fin n → Bool)
    (hbound : weightedSum weight x ≤ bound) :
    (truthTable1 weight bound f).eval x = true ↔
      f (weightedSum weight x) = true := by
  simp only [truthTable1, eval_orMany]
  constructor
  · rintro ⟨value, hvalue⟩
    split at hvalue
    · have heq := (eval_weightedEq weight value x).mp hvalue
      simpa [heq] using ‹f value = true›
    · simp only [ThresholdCircuit.eval, Bool.false_eq_true] at hvalue
  · intro hf
    let value : Fin (bound + 1) := ⟨weightedSum weight x, by omega⟩
    refine ⟨value, ?_⟩
    rw [if_pos (by simpa [value] using hf)]
    exact (eval_weightedEq weight value x).mpr (by simp [value])

theorem size_truthTable1_le (weight : Fin n → Nat) (bound : Nat)
    (f : Nat → Bool) :
    (truthTable1 weight bound f).size ≤
      1 + (bound + 1) * (4 + 2 * ∑ i, weight i) := by
  simp only [truthTable1, size_orMany]
  apply Nat.add_le_add_left
  calc
    (∑ value : Fin (bound + 1),
        (if f value then weightedEq weight value else .const false).size) ≤
      ∑ _value : Fin (bound + 1), (4 + 2 * ∑ i, weight i) := by
        apply Finset.sum_le_sum
        intro value _
        split
        · rw [size_weightedEq]
        · simp only [ThresholdCircuit.size]
          omega
    _ = (bound + 1) * (4 + 2 * ∑ i, weight i) := by simp

theorem depth_truthTable1_le (weight : Fin n → Nat) (bound : Nat)
    (f : Nat → Bool) :
    (truthTable1 weight bound f).depth ≤ 4 := by
  simp only [truthTable1, depth_orMany]
  have hsup : Finset.univ.sup
      (fun value : Fin (bound + 1) =>
        (if f value then weightedEq weight value else .const false).depth) ≤ 3 := by
    apply Finset.sup_le
    intro value _
    split
    · exact depth_weightedEq_le weight value
    · simp [ThresholdCircuit.depth]
  omega

/-- An arbitrary predicate of two weighted sums, tabulated on the rectangle
`0..bound₁` by `0..bound₂`. -/
def truthTable2 (weight₁ weight₂ : Fin n → Nat) (bound₁ bound₂ : Nat)
    (f : Nat → Nat → Bool) : ThresholdCircuit n :=
  orMany fun value₁ : Fin (bound₁ + 1) =>
    orMany fun value₂ : Fin (bound₂ + 1) =>
      if f value₁ value₂ then
        and2 (weightedEq weight₁ value₁) (weightedEq weight₂ value₂)
      else .const false

@[simp] theorem eval_truthTable2 (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) (x : Fin n → Bool)
    (hbound₁ : weightedSum weight₁ x ≤ bound₁)
    (hbound₂ : weightedSum weight₂ x ≤ bound₂) :
    (truthTable2 weight₁ weight₂ bound₁ bound₂ f).eval x = true ↔
      f (weightedSum weight₁ x) (weightedSum weight₂ x) = true := by
  simp only [truthTable2, eval_orMany]
  constructor
  · rintro ⟨value₁, value₂, hvalue⟩
    split at hvalue
    · have hp := (eval_and2 x _ _).mp hvalue
      have h₁ := (eval_weightedEq weight₁ value₁ x).mp hp.1
      have h₂ := (eval_weightedEq weight₂ value₂ x).mp hp.2
      simpa [h₁, h₂] using ‹f value₁ value₂ = true›
    · simp only [ThresholdCircuit.eval, Bool.false_eq_true] at hvalue
  · intro hf
    let value₁ : Fin (bound₁ + 1) := ⟨weightedSum weight₁ x, by omega⟩
    let value₂ : Fin (bound₂ + 1) := ⟨weightedSum weight₂ x, by omega⟩
    refine ⟨value₁, value₂, ?_⟩
    rw [if_pos (by simpa [value₁, value₂] using hf)]
    exact (eval_and2 x _ _).mpr ⟨
      (eval_weightedEq weight₁ value₁ x).mpr (by simp [value₁]),
      (eval_weightedEq weight₂ value₂ x).mpr (by simp [value₂])⟩

theorem size_truthTable2_le (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) :
    (truthTable2 weight₁ weight₂ bound₁ bound₂ f).size ≤
      1 + (bound₁ + 1) *
        (1 + (bound₂ + 1) *
          (9 + 2 * ((∑ i, weight₁ i) + ∑ i, weight₂ i))) := by
  simp only [truthTable2, size_orMany]
  apply Nat.add_le_add_left
  calc
    (∑ value₁ : Fin (bound₁ + 1),
      (orMany fun value₂ : Fin (bound₂ + 1) =>
        if f value₁ value₂ then
          and2 (weightedEq weight₁ value₁) (weightedEq weight₂ value₂)
        else .const false).size) ≤
      ∑ _value₁ : Fin (bound₁ + 1),
        (1 + (bound₂ + 1) *
          (9 + 2 * ((∑ i, weight₁ i) + ∑ i, weight₂ i))) := by
        apply Finset.sum_le_sum
        intro value₁ _
        simp only [size_orMany]
        apply Nat.add_le_add_left
        calc
          (∑ value₂ : Fin (bound₂ + 1),
            (if f value₁ value₂ then
              and2 (weightedEq weight₁ value₁) (weightedEq weight₂ value₂)
            else .const false).size) ≤
            ∑ _value₂ : Fin (bound₂ + 1),
              (9 + 2 * ((∑ i, weight₁ i) + ∑ i, weight₂ i)) := by
                apply Finset.sum_le_sum
                intro value₂ _
                split
                · simp [size_and2, size_weightedEq]
                  omega
                · simp only [ThresholdCircuit.size]
                  omega
            _ = (bound₂ + 1) *
                (9 + 2 * ((∑ i, weight₁ i) + ∑ i, weight₂ i)) := by simp
    _ = (bound₁ + 1) *
        (1 + (bound₂ + 1) *
          (9 + 2 * ((∑ i, weight₁ i) + ∑ i, weight₂ i))) := by simp

theorem depth_truthTable2_le (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) :
    (truthTable2 weight₁ weight₂ bound₁ bound₂ f).depth ≤ 6 := by
  simp only [truthTable2, depth_orMany]
  have houter : Finset.univ.sup
      (fun value₁ : Fin (bound₁ + 1) =>
        (orMany fun value₂ : Fin (bound₂ + 1) =>
          if f value₁ value₂ then
            and2 (weightedEq weight₁ value₁) (weightedEq weight₂ value₂)
          else .const false).depth) ≤ 5 := by
    apply Finset.sup_le
    intro value₁ _
    simp only [depth_orMany]
    have hinner : Finset.univ.sup
        (fun value₂ : Fin (bound₂ + 1) =>
          (if f value₁ value₂ then
            and2 (weightedEq weight₁ value₁) (weightedEq weight₂ value₂)
          else .const false).depth) ≤ 4 := by
      apply Finset.sup_le
      intro value₂ _
      split
      · exact (depth_and2_le _ _).trans (by
          have h₁ := depth_weightedEq_le weight₁ value₁
          have h₂ := depth_weightedEq_le weight₂ value₂
          omega)
      · simp [ThresholdCircuit.depth]
    omega
  have hsup : (Finset.univ.sup fun value₁ : Fin (bound₁ + 1) =>
      1 + Finset.univ.sup fun value₂ : Fin (bound₂ + 1) =>
        (if f value₁ value₂ then
          and2 (weightedEq weight₁ value₁) (weightedEq weight₂ value₂)
        else .const false).depth) ≤ 5 := by
    simpa only [depth_orMany] using houter
  omega

/-- The selected output bit of a bounded weighted sum. -/
def weightedSumBit (weight : Fin n → Nat) (bound bit : Nat) :
    ThresholdCircuit n :=
  truthTable1 weight bound (fun value => value.testBit bit)

@[simp] theorem eval_weightedSumBit (weight : Fin n → Nat) (bound bit : Nat)
    (x : Fin n → Bool) (hbound : weightedSum weight x ≤ bound) :
    (weightedSumBit weight bound bit).eval x = true ↔
      (weightedSum weight x).testBit bit = true := by
  exact eval_truthTable1 weight bound _ x hbound

end

end RV.Extensions.Structured.Arithmetic
