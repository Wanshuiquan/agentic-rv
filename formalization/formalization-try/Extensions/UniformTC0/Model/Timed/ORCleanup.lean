module

public import Extensions.UniformTC0.Model.Timed.ORMachine

@[expose] public section

open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

@[simp] theorem step_cleanup_empty (out : List Bool) :
    machine.step (cfg (some .cleanup) cleanupState [] [] [] [] [] [] [] out) =
      some (cfg none initialState [] [] [] [] [] [] [] out) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, cleanupState,
    noteCleanup, resetCleanup, initialState, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_cleanup_more
    (input markers np ns gp gs arg out : List Bool)
    (h : ¬ (input = [] ∧ markers = [] ∧ np = [] ∧ ns = [] ∧
      gp = [] ∧ gs = [] ∧ arg = [])) :
    machine.step (cfg (some .cleanup) cleanupState input markers np ns gp gs arg out) =
      some (cfg (some .cleanup) cleanupState input.tail markers.tail np.tail ns.tail
        gp.tail gs.tail arg.tail out) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, cleanupState,
    noteCleanup, resetCleanup, initialState, Function.update]
  split
  · rename_i hc
    exfalso
    apply h
    simpa [Bool.and_eq_true, and_assoc] using hc
  · congr 2
    funext stack
    cases stack <;> rfl

@[simp] theorem cleanHalt_eq (out : List Bool) :
    haltList machine out = cfg none initialState [] [] [] [] [] [] [] out := by
  unfold haltList cfg
  congr 2
  funext stack
  cases stack <;> rfl

/-- Clear all working stacks in parallel. The bound is linear in the largest
remaining stack, and the output stack is preserved exactly. -/
def cleanupBounded (bound : Nat)
    (input markers np ns gp gs arg out : List Bool)
    (hi : input.length ≤ bound) (hm : markers.length ≤ bound)
    (hnp : np.length ≤ bound) (hns : ns.length ≤ bound)
    (hgp : gp.length ≤ bound) (hgs : gs.length ≤ bound)
    (ha : arg.length ≤ bound) :
    EvalsToInTime machine.step
      (cfg (some .cleanup) cleanupState input markers np ns gp gs arg out)
      (some (haltList machine out)) (bound + 1) := by
  induction bound generalizing input markers np ns gp gs arg with
  | zero =>
    have ei : input = [] := List.length_eq_zero_iff.mp (by omega)
    have em : markers = [] := List.length_eq_zero_iff.mp (by omega)
    have enp : np = [] := List.length_eq_zero_iff.mp (by omega)
    have ens : ns = [] := List.length_eq_zero_iff.mp (by omega)
    have egp : gp = [] := List.length_eq_zero_iff.mp (by omega)
    have egs : gs = [] := List.length_eq_zero_iff.mp (by omega)
    have ea : arg = [] := List.length_eq_zero_iff.mp (by omega)
    subst_vars
    refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
    simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
    simpa using step_cleanup_empty out
  | succ bound ih =>
    by_cases h : input = [] ∧ markers = [] ∧ np = [] ∧ ns = [] ∧
      gp = [] ∧ gs = [] ∧ arg = []
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine { steps := 1, evals_in_steps := ?_, steps_le_m := by omega }
      simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
      simpa using step_cleanup_empty out
    · have hstep : EvalsToInTime machine.step
          (cfg (some .cleanup) cleanupState input markers np ns gp gs arg out)
          (some (cfg (some .cleanup) cleanupState input.tail markers.tail np.tail ns.tail
            gp.tail gs.tail arg.tail out)) 1 := by
        refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
        simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
        exact step_cleanup_more input markers np ns gp gs arg out h
      have htail := ih input.tail markers.tail np.tail ns.tail gp.tail gs.tail arg.tail
        (by simp only [List.length_tail]; omega)
        (by simp only [List.length_tail]; omega)
        (by simp only [List.length_tail]; omega)
        (by simp only [List.length_tail]; omega)
        (by simp only [List.length_tail]; omega)
        (by simp only [List.length_tail]; omega)
        (by simp only [List.length_tail]; omega)
      have hrun := EvalsToInTime.trans machine.step 1 (bound + 1) _ _ _ hstep htail
      simpa [Nat.add_comm] using hrun

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
