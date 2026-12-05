module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDescriptor

@[expose] public section

/-! Explicit padded replication for arithmetic weighted thresholds. -/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication

open RV.Extensions
open RV.Extensions.Structured.Arithmetic

variable {n : Nat}

/-- Numeric `(input,copy)` source address.  Padding to `B` copies per input
removes the dependent sigma enumeration used by `weightedThreshold`. -/
def paddedChild (B : Nat) (weight : Fin n → Nat)
    (slot : Fin (n * B)) : ThresholdCircuit n :=
  let p : Fin n × Fin B := finProdFinEquiv.symm slot
  if p.2.val < weight p.1 then .input p.1 else .const false

/-- A weighted threshold with a rectangular, quotient/remainder-addressable
source table. -/
def paddedWeightedThreshold (B : Nat) (weight : Fin n → Nat) (cutoff : Nat) :
    ThresholdCircuit n :=
  .threshold (n * B) cutoff (paddedChild B weight)

@[simp] theorem paddedChild_finProd (B : Nat) (weight : Fin n → Nat)
    (i : Fin n) (copy : Fin B) :
    paddedChild B weight (finProdFinEquiv (i, copy)) =
      if copy.val < weight i then .input i else .const false := by
  simp [paddedChild]

private theorem padded_indicator_sum (B : Nat) (weight : Fin n → Nat)
    (hweight : ∀ i, weight i ≤ B) (x : Fin n → Bool) :
    (∑ slot : Fin (n * B),
      if (paddedChild B weight slot).eval x then (1 : Nat) else 0) =
    ∑ i : Fin n, if x i then weight i else 0 := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i = true
  · simp only [paddedChild_finProd]
    simp_rw [apply_ite, ThresholdCircuit.eval, hx]
    simp only [ite_true]
    have hs : (fun copy : Fin B =>
        if (if copy.val < weight i then true else false) = true then (1 : Nat) else 0) =
        (fun copy : Fin B => if copy.val < weight i then 1 else 0) := by
      funext copy
      split <;> simp_all
    rw [show (∑ copy : Fin B,
      if (if copy.val < weight i then true else false) = true then (1 : Nat) else 0) =
        ∑ copy : Fin B, if copy.val < weight i then 1 else 0 by rw [hs]]
    change (∑ copy : Fin B,
      (fun z : Nat => if z < weight i then 1 else 0) copy.val) = weight i
    rw [Fin.sum_univ_eq_sum_range (fun z : Nat => if z < weight i then 1 else 0) B]
    have hrange : (Finset.range B).filter (fun z => z < weight i) =
        Finset.range (weight i) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro hz
        exact ⟨lt_of_lt_of_le hz (hweight i), hz⟩
    rw [← Finset.sum_filter]
    rw [hrange]
    simp
  · have hx' : x i = false := Bool.eq_false_iff.mpr hx
    simp only [paddedChild_finProd, hx', if_false]
    apply Finset.sum_eq_zero
    intro copy _
    split <;> simp [ThresholdCircuit.eval, hx']


@[simp] theorem eval_paddedWeightedThreshold (B : Nat) (weight : Fin n → Nat)
    (cutoff : Nat) (hweight : ∀ i, weight i ≤ B) (x : Fin n → Bool) :
    (paddedWeightedThreshold B weight cutoff).eval x = true ↔
      cutoff ≤ weightedSum weight x := by
  simp only [paddedWeightedThreshold, ThresholdCircuit.eval, decide_eq_true_eq]
  rw [padded_indicator_sum B weight hweight x]
  rfl

@[simp] theorem paddedWeightedThreshold_arity (B : Nat) (weight : Fin n → Nat)
    (cutoff : Nat) :
    ArithmeticSourceDescriptor.arity (paddedWeightedThreshold B weight cutoff) = n * B := rfl

@[simp] theorem paddedWeightedThreshold_cutoff (B : Nat) (weight : Fin n → Nat)
    (cutoff : Nat) :
    ArithmeticSourceDescriptor.cutoff (paddedWeightedThreshold B weight cutoff) = cutoff := rfl

@[simp] theorem paddedWeightedThreshold_child (B : Nat) (weight : Fin n → Nat)
    (cutoff : Nat) (slot : Fin (n * B)) :
    ArithmeticSourceDescriptor.child (paddedWeightedThreshold B weight cutoff) slot =
      paddedChild B weight slot := rfl


/-- Equality test built from two explicit rectangular replications. -/
def paddedWeightedEq (B : Nat) (weight : Fin n → Nat) (value : Nat) :
    ThresholdCircuit n :=
  ThresholdCircuit.and2 (paddedWeightedThreshold B weight value)
    (.neg (paddedWeightedThreshold B weight (value + 1)))

@[simp] theorem eval_paddedWeightedEq (B : Nat) (weight : Fin n → Nat)
    (value : Nat) (hweight : ∀ i, weight i ≤ B) (x : Fin n → Bool) :
    (paddedWeightedEq B weight value).eval x = true ↔ weightedSum weight x = value := by
  rw [paddedWeightedEq, ThresholdCircuit.eval_and2]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' := (eval_paddedWeightedThreshold B weight value hweight x).mp hlo
    have hnhi : ¬ value + 1 ≤ weightedSum weight x := by
      intro h
      have := (eval_paddedWeightedThreshold B weight (value + 1) hweight x).mpr h
      simp [ThresholdCircuit.eval, this] at hhi
    omega
  · intro heq
    refine ⟨(eval_paddedWeightedThreshold B weight value hweight x).mpr (by omega), ?_⟩
    have hf : (paddedWeightedThreshold B weight (value + 1)).eval x = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := (eval_paddedWeightedThreshold B weight (value + 1) hweight x).mp ht
      omega
    simp [ThresholdCircuit.eval, hf]

/-- First three numeric source levels of an equality atom are now completely
explicit: AND, its positive/negative threshold children, and rectangular
`(input,copy)` threshold sources. -/
@[simp] theorem paddedWeightedEq_root_arity (B : Nat) (weight : Fin n → Nat)
    (value : Nat) :
    ArithmeticSourceDescriptor.arity (paddedWeightedEq B weight value) = 2 := by
  rfl

@[simp] theorem paddedWeightedEq_left (B : Nat) (weight : Fin n → Nat)
    (value : Nat) :
    ArithmeticSourceDescriptor.child (paddedWeightedEq B weight value) ⟨0, by simp [paddedWeightedEq, ThresholdCircuit.and2, ThresholdCircuit.andMany, ArithmeticSourceDescriptor.arity]⟩ =
      paddedWeightedThreshold B weight value := by
  simp [paddedWeightedEq, ThresholdCircuit.and2, ThresholdCircuit.andMany,
    ArithmeticSourceDescriptor.child]

@[simp] theorem paddedWeightedEq_right (B : Nat) (weight : Fin n → Nat)
    (value : Nat) :
    ArithmeticSourceDescriptor.child (paddedWeightedEq B weight value) ⟨1, by simp [paddedWeightedEq, ThresholdCircuit.and2, ThresholdCircuit.andMany, ArithmeticSourceDescriptor.arity]⟩ =
      .neg (paddedWeightedThreshold B weight (value + 1)) := by
  simp [paddedWeightedEq, ThresholdCircuit.and2, ThresholdCircuit.andMany,
    ArithmeticSourceDescriptor.child]



/-- Closed quotient/remainder formulas for the rectangular child address. -/
theorem paddedChild_input_val (B : Nat) (weight : Fin n → Nat)
    (slot : Fin (n * B)) :
    (finProdFinEquiv.symm slot : Fin n × Fin B).1.val = slot.val / B := rfl

theorem paddedChild_copy_val (B : Nat) (weight : Fin n → Nat)
    (slot : Fin (n * B)) :
    (finProdFinEquiv.symm slot : Fin n × Fin B).2.val = slot.val % B := rfl


end RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication
