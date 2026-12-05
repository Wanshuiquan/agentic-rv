module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropArithmetic

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
open TripleScanner FlexibleQuery

theorem value_eq_iff_heads_tails (middle right : List Bool) :
    AdditionScanner.value middle = AdditionScanner.value right ↔
      middle.head?.getD false = right.head?.getD false ∧
      AdditionScanner.value middle.tail = AdditionScanner.value right.tail := by
  rw [AdditionScanner.value_head_tail middle, AdditionScanner.value_head_tail right]
  cases h₁ : middle.head?.getD false <;>
    cases h₂ : right.head?.getD false <;> simp_all <;> omega

/-- The comparison phase is an actual padded little-endian equality scan. -/
def compareRun (middle right output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .compare [] middle right output)
      (some (cfg none .drop [] [] []
        (decide (AdditionScanner.value middle = AdditionScanner.value right) :: output)))
      (3 * (middle.length + right.length + 1)) := by
  by_cases hnil : middle = [] ∧ right = []
  · rcases hnil with ⟨rfl, rfl⟩
    have hs : EvalsToInTime machine.step
        (cfg (some .scan) .compare [] [] [] output)
        (some (cfg (some .scan) .accept [] [] [] output)) 1 :=
      { steps := 1, evals_in_steps := by
          simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using
            (by simpa [comparePhase] using step_compare [] [] output),
        steps_le_m := le_rfl }
    have hc : EvalsToInTime machine.step
        (cfg (some .scan) .accept [] [] [] output)
        (some (cfg none .drop [] [] [] (true :: output))) 1 := by
      simpa using cleanupRun .accept (Or.inr rfl) [] [] [] output
    have h := EvalsToInTime.trans machine.step 1 1 _ _ _ hs hc
    refine { h with steps_le_m := ?_ }
    apply le_trans h.steps_le_m
    omega
  · by_cases heq : middle.head?.getD false = right.head?.getD false
    · have hs : EvalsToInTime machine.step
          (cfg (some .scan) .compare [] middle right output)
          (some (cfg (some .scan) .compare [] middle.tail right.tail output)) 1 :=
        { steps := 1, evals_in_steps := by
            simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using
              (by simpa [comparePhase, hnil, heq] using step_compare middle right output),
          steps_le_m := le_rfl }
      have ht := compareRun middle.tail right.tail output
      have h := EvalsToInTime.trans machine.step 1
        (3 * (middle.tail.length + right.tail.length + 1)) _ _ _ hs ht
      have hv : decide (AdditionScanner.value middle = AdditionScanner.value right) =
          decide (AdditionScanner.value middle.tail = AdditionScanner.value right.tail) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_iff]
        exact (value_eq_iff_heads_tails middle right).trans (and_iff_right heq)
      rw [hv]
      refine { h with steps_le_m := ?_ }
      apply le_trans h.steps_le_m
      cases middle <;> cases right <;> simp_all <;> omega
    · have hs : EvalsToInTime machine.step
          (cfg (some .scan) .compare [] middle right output)
          (some (cfg (some .scan) .reject [] middle.tail right.tail output)) 1 :=
        { steps := 1, evals_in_steps := by
            simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using
              (by simpa [comparePhase, hnil, heq] using step_compare middle right output),
          steps_le_m := le_rfl }
      have hc : EvalsToInTime machine.step
          (cfg (some .scan) .reject [] middle.tail right.tail output)
          (some (cfg none .drop [] [] [] (false :: output)))
          (middle.tail.length + right.tail.length + 1) := by
        have hb : ((.reject : Phase) == .accept) = false := rfl
        simpa only [List.length_nil, Nat.zero_add, hb] using
          cleanupRun .reject (Or.inl rfl) [] middle.tail right.tail output
      have h := EvalsToInTime.trans machine.step 1
        (middle.tail.length + right.tail.length + 1) _ _ _ hs hc
      have hv : decide (AdditionScanner.value middle = AdditionScanner.value right) = false := by
        rw [decide_eq_false_iff_not, value_eq_iff_heads_tails]
        exact fun h => heq h.1
      rw [hv]
      refine { h with steps_le_m := ?_ }
      apply le_trans h.steps_le_m
      cases middle <;> cases right <;> simp_all <;> omega
termination_by middle.length + right.length
decreasing_by
  cases middle with
  | nil =>
    cases right with
    | nil => exact (hnil ⟨rfl, rfl⟩).elim
    | cons b bs => simp
  | cons a as =>
    cases right with
    | nil => simp
    | cons b bs => simp; omega


@[simp] theorem answer_false_cons (left middle right : List Bool) :
    answer (false :: left, middle, right) = answer (left, middle.tail, right) := by
  simp only [answer, exponent?]
  cases h : exponent? left with
  | none => simp
  | some k =>
    simp only [Option.map_some]
    rw [value_tail, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

def evalOne {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

/-- Full execution of the asynchronous high-slice continuation on arbitrary words.
Malformed one-hot exponents are rejected, and all stacks are cleaned canonically. -/
def scanRun (left middle right : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .drop left middle right [])
      (some (cfg none .drop [] [] [] [answer (left, middle, right)]))
      (5 * (left.length + middle.length + right.length + 1)) := by
  cases left with
  | nil =>
      have hs := evalOne (step_drop_nil middle right [])
      have hc : EvalsToInTime machine.step
          (cfg (some .scan) .reject [] middle right [])
          (some (cfg none .drop [] [] [] [false]))
          (middle.length + right.length + 1) := by
        have hb : ((.reject : Phase) == .accept) = false := rfl
        simpa only [List.length_nil, Nat.zero_add, hb] using
          cleanupRun .reject (Or.inl rfl) [] middle right []
      have h := EvalsToInTime.trans machine.step 1
        (middle.length + right.length + 1) _ _ _ hs hc
      refine { steps := h.steps, evals_in_steps := ?_, steps_le_m := ?_ }
      · simpa only [answer, exponent?] using h.evals_in_steps
      · apply le_trans h.steps_le_m; omega
  | cons bit rest =>
      cases bit with
      | false =>
          have hs := evalOne (step_drop_false rest middle right [])
          have ht := scanRun rest middle.tail right
          have h := EvalsToInTime.trans machine.step 1
            (5 * (rest.length + middle.tail.length + right.length + 1)) _ _ _ hs ht
          rw [answer_false_cons]
          refine { h with steps_le_m := ?_ }
          apply le_trans h.steps_le_m
          cases middle <;> simp <;> omega
      | true =>
          cases rest with
          | nil =>
              have h₁ := evalOne (step_drop_true [] middle right [])
              have h₂ := evalOne (step_boundary_nil middle right [])
              have h₁₂ := EvalsToInTime.trans machine.step 1 1 _ _ _ h₁ h₂
              have hc := compareRun middle right []
              have h := EvalsToInTime.trans machine.step 2
                (3 * (middle.length + right.length + 1)) _ _ _ h₁₂ hc
              refine { steps := h.steps, evals_in_steps := ?_, steps_le_m := ?_ }
              · simpa only [answer, exponent?, List.nil_eq, ↓reduceIte, pow_zero,
                  Nat.div_one] using h.evals_in_steps
              · apply le_trans h.steps_le_m; omega
          | cons b rest =>
              have h₁ := evalOne (step_drop_true (b :: rest) middle right [])
              have h₂ := evalOne (step_boundary_cons b rest middle right [])
              have h₁₂ := EvalsToInTime.trans machine.step 1 1 _ _ _ h₁ h₂
              have hc : EvalsToInTime machine.step
                  (cfg (some .scan) .reject rest middle right [])
                  (some (cfg none .drop [] [] [] [false]))
                  (rest.length + middle.length + right.length + 1) := by
                have hb : ((.reject : Phase) == .accept) = false := rfl
                simpa only [hb] using cleanupRun .reject (Or.inl rfl) rest middle right []
              have h := EvalsToInTime.trans machine.step 2
                (rest.length + middle.length + right.length + 1) _ _ _ h₁₂ hc
              refine { steps := h.steps, evals_in_steps := ?_, steps_le_m := ?_ }
              · simpa only [answer, exponent?, List.cons_ne_nil, ↓reduceIte] using
                  h.evals_in_steps
              · apply le_trans h.steps_le_m
                simp only [List.length_cons]
                omega
termination_by left.length

/-- A finite Bool-stack machine deciding high dyadic slicing on the canonical
three-field numeric encoding, with a linear query-length clock. -/
def dropWitness : BoolLinearWitness NumericQueries.encoding
    (fun q => answer (Computability.encodeNat q.1,
      Computability.encodeNat q.2.1, Computability.encodeNat q.2.2)) :=
  FlexibleQuery.numericWitness control scan answer 5 scanRun

/-- On power-of-two first arguments the executable witness computes division. -/
theorem dropWitness_power_two (k x y : Nat) :
    answer (Computability.encodeNat (2 ^ k), Computability.encodeNat x,
      Computability.encodeNat y) = decide (x / 2 ^ k = y) :=
  answer_numeric k x y

/-- The high-slice relation is realized in the model's linear-query-time class. -/
theorem drop_computableInLinearQueryTime :
    Model.ComputableInLinearQueryTime NumericQueries.encoding
      (fun q => answer (Computability.encodeNat q.1,
        Computability.encodeNat q.2.1, Computability.encodeNat q.2.2)) :=
  dropWitness.computableInLinearQueryTime

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
