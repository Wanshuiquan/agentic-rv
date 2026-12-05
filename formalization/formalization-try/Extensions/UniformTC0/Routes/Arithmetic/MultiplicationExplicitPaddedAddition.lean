module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitReplication

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic

variable {n : Nat}

/-- A one-sum truth table whose only weighted leaves use rectangular replication. -/
def paddedTruthTable1 (cap : Nat) (weight : Fin n → Nat) (bound : Nat)
    (f : Nat → Bool) : ThresholdCircuit n :=
  orMany fun value : Fin (bound + 1) =>
    if f value then paddedWeightedEq cap weight value else .const false

@[simp] theorem eval_paddedTruthTable1 (cap : Nat) (weight : Fin n → Nat)
    (bound : Nat) (f : Nat → Bool) (hweight : ∀ i, weight i ≤ cap)
    (x : Fin n → Bool) (hbound : weightedSum weight x ≤ bound) :
    (paddedTruthTable1 cap weight bound f).eval x = true ↔
      f (weightedSum weight x) = true := by
  simp only [paddedTruthTable1, eval_orMany]
  constructor
  · rintro ⟨value, hv⟩
    split at hv
    · have heq := (eval_paddedWeightedEq cap weight value hweight x).mp hv
      simpa [heq] using ‹f value = true›
    · simp [ThresholdCircuit.eval] at hv
  · intro hf
    let value : Fin (bound + 1) := ⟨weightedSum weight x, by omega⟩
    refine ⟨value, ?_⟩
    rw [if_pos (by simpa [value] using hf)]
    exact (eval_paddedWeightedEq cap weight value hweight x).mpr (by simp [value])

/-- A two-sum truth table with explicit rectangular replicated leaves. -/
def paddedTruthTable2 (cap : Nat) (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) : ThresholdCircuit n :=
  orMany fun value₁ : Fin (bound₁ + 1) =>
    orMany fun value₂ : Fin (bound₂ + 1) =>
      if f value₁ value₂ then
        and2 (paddedWeightedEq cap weight₁ value₁)
          (paddedWeightedEq cap weight₂ value₂)
      else .const false

@[simp] theorem eval_paddedTruthTable2 (cap : Nat) (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool)
    (hweight₁ : ∀ i, weight₁ i ≤ cap) (hweight₂ : ∀ i, weight₂ i ≤ cap)
    (x : Fin n → Bool) (hbound₁ : weightedSum weight₁ x ≤ bound₁)
    (hbound₂ : weightedSum weight₂ x ≤ bound₂) :
    (paddedTruthTable2 cap weight₁ weight₂ bound₁ bound₂ f).eval x = true ↔
      f (weightedSum weight₁ x) (weightedSum weight₂ x) = true := by
  simp only [paddedTruthTable2, eval_orMany]
  constructor
  · rintro ⟨value₁, value₂, hv⟩
    split at hv
    · have hp := (eval_and2 x _ _).mp hv
      have h₁ := (eval_paddedWeightedEq cap weight₁ value₁ hweight₁ x).mp hp.1
      have h₂ := (eval_paddedWeightedEq cap weight₂ value₂ hweight₂ x).mp hp.2
      simpa [h₁, h₂] using ‹f value₁ value₂ = true›
    · simp [ThresholdCircuit.eval] at hv
  · intro hf
    let value₁ : Fin (bound₁ + 1) := ⟨weightedSum weight₁ x, by omega⟩
    let value₂ : Fin (bound₂ + 1) := ⟨weightedSum weight₂ x, by omega⟩
    refine ⟨value₁, value₂, ?_⟩
    rw [if_pos (by simpa [value₁, value₂] using hf)]
    exact (eval_and2 x _ _).mpr ⟨
      (eval_paddedWeightedEq cap weight₁ value₁ hweight₁ x).mpr (by simp [value₁]),
      (eval_paddedWeightedEq cap weight₂ value₂ hweight₂ x).mpr (by simp [value₂])⟩

/-- Explicit local generate predicate. -/
def paddedGenerate (base cap : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    ThresholdCircuit n :=
  paddedTruthTable2 cap (weight j) (weight (j - 1)) (smallBound base) (smallBound base)
    (fun s prev => decide (base ≤ s % base + prev / base))

/-- Explicit local propagate predicate. -/
def paddedPropagate (base cap : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    ThresholdCircuit n :=
  paddedTruthTable2 cap (weight j) (weight (j - 1)) (smallBound base) (smallBound base)
    (fun s prev => decide (s % base + prev / base = base - 1))

@[simp] theorem eval_paddedGenerate (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (hweight : ∀ j i, weight j i ≤ cap) (x : Fin n → Bool)
    (hsmall : ∀ j, columnSum weight x j < base * base) :
    (paddedGenerate base cap weight j).eval x = true ↔
      blockGenerate base (columnSum weight x) j = true := by
  simp only [paddedGenerate, blockGenerate, columnSum]
  rw [eval_paddedTruthTable2]
  · rfl
  · exact hweight j
  · exact hweight (j - 1)
  · exact Nat.le_sub_one_of_lt (hsmall j)
  · exact Nat.le_sub_one_of_lt (hsmall (j - 1))

@[simp] theorem eval_paddedPropagate (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (hweight : ∀ j i, weight j i ≤ cap) (x : Fin n → Bool)
    (hsmall : ∀ j, columnSum weight x j < base * base) :
    (paddedPropagate base cap weight j).eval x = true ↔
      blockPropagate base (columnSum weight x) j = true := by
  simp only [paddedPropagate, blockPropagate, columnSum]
  rw [eval_paddedTruthTable2]
  · rfl
  · exact hweight j
  · exact hweight (j - 1)
  · exact Nat.le_sub_one_of_lt (hsmall j)
  · exact Nat.le_sub_one_of_lt (hsmall (j - 1))

/-- One explicit carry DNF term. -/
def paddedCarryTerm (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (i : Fin j) : ThresholdCircuit n :=
  andMany fun slot : Fin (j + 1) =>
    if slot.val = 0 then paddedGenerate base cap weight (i.val + 1)
    else if i.val + 1 < slot.val then paddedPropagate base cap weight slot.val
    else .const true

/-- Explicit carry DNF. -/
def paddedCarry (base cap : Nat) (weight : Nat → Fin n → Nat) (j : Nat) :
    ThresholdCircuit n :=
  orMany fun i : Fin j => paddedCarryTerm base cap weight j i

@[simp] theorem eval_paddedCarry (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (hweight : ∀ j i, weight j i ≤ cap) (x : Fin n → Bool)
    (hsmall : ∀ j, columnSum weight x j < base * base) :
    (paddedCarry base cap weight j).eval x = true ↔
      ripple (blockGenerate base (columnSum weight x))
        (blockPropagate base (columnSum weight x)) j = true := by
  rw [ripple_true_iff]
  simp only [paddedCarry, eval_orMany, paddedCarryTerm, eval_andMany]
  constructor
  · rintro ⟨i, hi⟩
    have hgen := hi ⟨0, by omega⟩
    simp only [Fin.isValue, ↓reduceIte] at hgen
    have hgen' := (eval_paddedGenerate base cap weight (i.val + 1) hweight x hsmall).mp hgen
    refine ⟨i.val + 1, by omega, by omega, hgen', ?_⟩
    intro h hih hhj
    have hhpos : h ≠ 0 := by omega
    have hslot := hi ⟨h, by omega⟩
    simp only [hhpos, ↓reduceIte, hih, eval_paddedPropagate base cap weight h hweight x hsmall,
      ite_true] at hslot
    exact hslot
  · rintro ⟨i, hi0, hij, hgen, hprop⟩
    let ii : Fin j := ⟨i - 1, by omega⟩
    refine ⟨ii, ?_⟩
    intro slot
    by_cases hzero : slot.val = 0
    · rw [if_pos hzero]
      have hii : ii.val + 1 = i := by dsimp [ii]; omega
      simpa [hii] using
        (eval_paddedGenerate base cap weight i hweight x hsmall).mpr hgen
    · simp only [hzero, ↓reduceIte]
      by_cases hafter : ii.val + 1 < slot.val
      · simp only [hafter, ite_true]
        apply (eval_paddedPropagate base cap weight slot.val hweight x hsmall).mpr
        exact hprop slot.val (by dsimp [ii] at hafter ⊢; omega) (by omega)
      · rw [if_neg hafter]
        simp [ThresholdCircuit.eval]

/-- Explicit selected successor digit. -/
def paddedSelect (selector whenFalse whenTrue : ThresholdCircuit n) : ThresholdCircuit n :=
  or2 (and2 (.neg selector) whenFalse) (and2 selector whenTrue)

@[simp] theorem eval_paddedSelect (selector whenFalse whenTrue : ThresholdCircuit n)
    (x : Fin n → Bool) :
    (paddedSelect selector whenFalse whenTrue).eval x =
      if selector.eval x then whenTrue.eval x else whenFalse.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [paddedSelect]
  rw [eval_or2, eval_and2, eval_and2]
  cases hs : selector.eval x <;> simp [ThresholdCircuit.eval, hs]

/-- Explicit block-zero output bit. -/
def paddedOutputZero (base cap : Nat) (weight : Nat → Fin n → Nat) (bit : Nat) :
    ThresholdCircuit n :=
  paddedTruthTable1 cap (weight 0) (smallBound base) (fun s => (s % base).testBit bit)

/-- Explicit successor output bit. -/
def paddedOutputSucc (base cap : Nat) (weight : Nat → Fin n → Nat) (j bit : Nat) :
    ThresholdCircuit n :=
  paddedSelect (paddedCarry base cap weight j)
    (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base) (smallBound base)
      (fun s prev => (blockOutput base s prev false).testBit bit))
    (paddedTruthTable2 cap (weight (j + 1)) (weight j) (smallBound base) (smallBound base)
      (fun s prev => (blockOutput base s prev true).testBit bit))

/-- Full explicit iterated-addition output source. -/
def paddedOutputBit (base cap : Nat) (weight : Nat → Fin n → Nat) (j bit : Nat) :
    ThresholdCircuit n :=
  match j with
  | 0 => paddedOutputZero base cap weight bit
  | j + 1 => paddedOutputSucc base cap weight j bit

@[simp] theorem eval_paddedOutputBit (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j bit : Nat) (hbase : 0 < base) (hweight : ∀ j i, weight j i ≤ cap)
    (x : Fin n → Bool) (hsmall : ∀ j, columnSum weight x j < base * base) :
    (paddedOutputBit base cap weight j bit).eval x = true ↔
      (blockDigit base (columnSum weight x) j).testBit bit = true := by
  cases j with
  | zero =>
      simp only [paddedOutputBit, paddedOutputZero]
      rw [eval_paddedTruthTable1]
      · rw [blockDigit_zero]
        rfl
      · exact hweight 0
      · exact Nat.le_sub_one_of_lt (hsmall 0)
  | succ j =>
      simp only [paddedOutputBit, paddedOutputSucc, eval_paddedSelect]
      have hcarry := eval_paddedCarry base cap weight j hweight x hsmall
      apply Bool.eq_iff_iff.mpr at hcarry
      rw [hcarry]
      have hcur := Nat.le_sub_one_of_lt (hsmall (j + 1))
      have hprev := Nat.le_sub_one_of_lt (hsmall j)
      rw [blockDigit_succ_testBit base (columnSum weight x) hbase hsmall j bit]
      cases hr : ripple (blockGenerate base (columnSum weight x))
          (blockPropagate base (columnSum weight x)) j
      · simp only [hr, Bool.false_eq_true, if_false]
        exact eval_paddedTruthTable2 cap _ _ _ _ _ (hweight (j + 1)) (hweight j) x hcur hprev
      · simp only [hr, if_true]
        exact eval_paddedTruthTable2 cap _ _ _ _ _ (hweight (j + 1)) (hweight j) x hcur hprev


/-! ### Executable local descriptor equations -/

@[simp] theorem paddedTruthTable1_arity (cap : Nat) (weight : Fin n → Nat)
    (bound : Nat) (f : Nat → Bool) :
    ArithmeticSourceDescriptor.arity (paddedTruthTable1 cap weight bound f) = bound + 1 := rfl

@[simp] theorem paddedTruthTable1_cutoff (cap : Nat) (weight : Fin n → Nat)
    (bound : Nat) (f : Nat → Bool) :
    ArithmeticSourceDescriptor.cutoff (paddedTruthTable1 cap weight bound f) = 1 := rfl

@[simp] theorem paddedTruthTable1_child (cap : Nat) (weight : Fin n → Nat)
    (bound : Nat) (f : Nat → Bool) (value : Fin (bound + 1)) :
    ArithmeticSourceDescriptor.child (paddedTruthTable1 cap weight bound f) value =
      if f value then paddedWeightedEq cap weight value else .const false := rfl

@[simp] theorem paddedTruthTable2_arity (cap : Nat) (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) :
    ArithmeticSourceDescriptor.arity
      (paddedTruthTable2 cap weight₁ weight₂ bound₁ bound₂ f) = bound₁ + 1 := rfl

@[simp] theorem paddedTruthTable2_cutoff (cap : Nat) (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) :
    ArithmeticSourceDescriptor.cutoff
      (paddedTruthTable2 cap weight₁ weight₂ bound₁ bound₂ f) = 1 := rfl

@[simp] theorem paddedTruthTable2_child (cap : Nat) (weight₁ weight₂ : Fin n → Nat)
    (bound₁ bound₂ : Nat) (f : Nat → Nat → Bool) (value₁ : Fin (bound₁ + 1)) :
    ArithmeticSourceDescriptor.child
      (paddedTruthTable2 cap weight₁ weight₂ bound₁ bound₂ f) value₁ =
      orMany (fun value₂ : Fin (bound₂ + 1) =>
        if f value₁ value₂ then
          and2 (paddedWeightedEq cap weight₁ value₁)
            (paddedWeightedEq cap weight₂ value₂)
        else .const false) := rfl

@[simp] theorem paddedCarry_arity (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) : ArithmeticSourceDescriptor.arity (paddedCarry base cap weight j) = j := rfl

@[simp] theorem paddedCarry_cutoff (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) : ArithmeticSourceDescriptor.cutoff (paddedCarry base cap weight j) = 1 := rfl

@[simp] theorem paddedCarry_child (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (i : Fin j) :
    ArithmeticSourceDescriptor.child (paddedCarry base cap weight j) i =
      paddedCarryTerm base cap weight j i := rfl

@[simp] theorem paddedCarryTerm_arity (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (i : Fin j) :
    ArithmeticSourceDescriptor.arity (paddedCarryTerm base cap weight j i) = j + 1 := rfl

@[simp] theorem paddedCarryTerm_cutoff (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (i : Fin j) :
    ArithmeticSourceDescriptor.cutoff (paddedCarryTerm base cap weight j i) = j + 1 := rfl

@[simp] theorem paddedCarryTerm_child (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j : Nat) (i : Fin j) (slot : Fin (j + 1)) :
    ArithmeticSourceDescriptor.child (paddedCarryTerm base cap weight j i) slot =
      if slot.val = 0 then paddedGenerate base cap weight (i.val + 1)
      else if i.val + 1 < slot.val then paddedPropagate base cap weight slot.val
      else .const true := rfl

@[simp] theorem paddedOutputBit_zero (base cap : Nat) (weight : Nat → Fin n → Nat)
    (bit : Nat) : paddedOutputBit base cap weight 0 bit =
      paddedOutputZero base cap weight bit := rfl

@[simp] theorem paddedOutputBit_succ (base cap : Nat) (weight : Nat → Fin n → Nat)
    (j bit : Nat) : paddedOutputBit base cap weight (j + 1) bit =
      paddedOutputSucc base cap weight j bit := rfl

end RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication
