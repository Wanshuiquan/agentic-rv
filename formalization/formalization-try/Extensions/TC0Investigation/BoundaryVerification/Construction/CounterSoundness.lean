module

public import Extensions.TC0Investigation.BoundaryVerification.CounterDynamics
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.CanonicalBits

@[expose] public section

/-!
# Soundness of the signed counter on canonical natural fields

This is sequential semantic evidence.  It does not accelerate the scan or
construct a constant-depth circuit.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Construction

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

def CounterNoBad : Int → List Bool → Prop
  | _, [] => True
  | s, bit :: bits =>
      ¬ badCounterStep s bit ∧ CounterNoBad (counterStep s bit) bits

theorem counterNoBad_append (s : Int) (xs ys : List Bool) :
    CounterNoBad s (xs ++ ys) ↔
      CounterNoBad s xs ∧
        CounterNoBad (xs.foldl counterStep s) ys := by
  induction xs generalizing s with
  | nil => simp [CounterNoBad]
  | cons bit xs ih =>
      simp only [List.cons_append, CounterNoBad, List.foldl_cons]
      rw [ih]
      tauto

private theorem replicate_true_noBad (s : Int) (k : Nat) :
    CounterNoBad s (List.replicate k true) := by
  induction k generalizing s with
  | zero => simp [CounterNoBad]
  | succ k ih =>
      simp [List.replicate_succ, CounterNoBad, badCounterStep,
        counterStep, ih]

private theorem payload_append_true_sound (pre : List Bool) :
    (pre ++ [true]).foldl counterStep (-((pre.length + 1 : Nat) : Int)) = 0 ∧
      CounterNoBad (-((pre.length + 1 : Nat) : Int)) (pre ++ [true]) := by
  induction pre with
  | nil => norm_num [counterStep, CounterNoBad, badCounterStep]
  | cons bit pre ih =>
      cases bit <;>
        simp only [List.cons_append, List.foldl_cons, List.length_cons]
      · have hstep :
            counterStep (-((pre.length + 1 + 1 : Nat) : Int)) false =
              -((pre.length + 1 : Nat) : Int) := by
          simp [counterStep]
          omega
        have hgood :
            ¬ badCounterStep (-((pre.length + 1 + 1 : Nat) : Int)) false := by
          simp [badCounterStep]
          omega
        rw [hstep]
        exact ⟨ih.1, hgood, ih.2⟩
      · have hstep :
            counterStep (-((pre.length + 1 + 1 : Nat) : Int)) true =
              -((pre.length + 1 : Nat) : Int) := by
          simp [counterStep]
        have hgood :
            ¬ badCounterStep (-((pre.length + 1 + 1 : Nat) : Int)) true := by
          simp [badCounterStep]
        rw [hstep]
        exact ⟨ih.1, hgood, ih.2⟩

theorem canonicalPayload_counter_sound {payload : List Bool}
    (hp : CanonicalPayload payload) :
    (List.replicate payload.length true ++ false :: payload).foldl
        counterStep 0 = 0 ∧
      CounterNoBad 0
        (List.replicate payload.length true ++ false :: payload) := by
  rcases hp with rfl | ⟨pre, rfl⟩
  · norm_num [counterStep, CounterNoBad, badCounterStep]
  · have hpayload := payload_append_true_sound pre
    have hlen : (pre ++ [true]).length = pre.length + 1 := by simp
    have hones :
        (List.replicate (pre ++ [true]).length true).foldl counterStep 0 =
          ((pre.length + 1 : Nat) : Int) := by
      simpa [hlen] using counterStep_ones 0 (pre.length + 1)
    have hzero :
        counterStep ((pre.length + 1 : Nat) : Int) false =
          -((pre.length + 1 : Nat) : Int) := by
      simp only [counterStep, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (by omega)]
    have hzeroGood :
        ¬ badCounterStep ((pre.length + 1 : Nat) : Int) false := by
      simp [badCounterStep]
      omega
    rw [List.foldl_append, hones]
    simp only [List.foldl_cons, hzero]
    constructor
    · exact hpayload.1
    · rw [counterNoBad_append]
      constructor
      · exact replicate_true_noBad 0 (pre ++ [true]).length
      · rw [hones]
        exact ⟨hzeroGood, hpayload.2⟩

theorem encodeNat_counter_sound (n : Nat) :
    (encodeNat n).foldl counterStep 0 = 0 ∧
      CounterNoBad 0 (encodeNat n) := by
  exact canonicalPayload_counter_sound (canonicalPayload_bits n)

theorem flatMap_encodeNat_counter_sound (xs : List Nat) :
    (xs.flatMap encodeNat).foldl counterStep 0 = 0 ∧
      CounterNoBad 0 (xs.flatMap encodeNat) := by
  induction xs with
  | nil => simp [CounterNoBad]
  | cons n xs ih =>
      rw [List.flatMap_cons, List.foldl_append,
        (encodeNat_counter_sound n).1]
      constructor
      · exact ih.1
      · rw [counterNoBad_append]
        rw [(encodeNat_counter_sound n).1]
        exact ⟨(encodeNat_counter_sound n).2, ih.2⟩

end RV.Extensions.TC0Investigation.BoundaryVerification.Construction
