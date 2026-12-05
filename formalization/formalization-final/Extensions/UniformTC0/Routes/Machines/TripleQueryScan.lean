module

public import Extensions.UniformTC0.Routes.Machines.TripleQueryRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.TripleQuery

open TripleScanner

def scanCfg (A : Automaton) (l : Option Label) (q : A.Q)
    (left middle right output : List Bool) : (TripleQuery.machine A).Cfg :=
  TripleQuery.cfg A l q [] [] [] ![left, middle, right] output

theorem step_nonempty (A : Automaton) (q : A.Q)
    (left middle right output : List Bool)
    (hne : left ≠ [] ∨ middle ≠ [] ∨ right ≠ []) :
    (TripleQuery.machine A).step (scanCfg A (some .scan) q left middle right output) =
      some (scanCfg A (some .scan)
        (A.transition q left.head? middle.head? right.head?)
        left.tail middle.tail right.tail output) := by
  cases left <;> cases middle <;> cases right <;>
    simp_all [TripleQuery.machine, TripleQuery.program, scanCfg, TripleQuery.cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
      rememberLeft, rememberMiddle, rememberRight, empty, advance, Function.update]
  all_goals congr 2; funext k; cases k <;> rfl

theorem step_empty (A : Automaton) (q : A.Q) (output : List Bool) :
    (TripleQuery.machine A).step (scanCfg A (some .scan) q [] [] [] output) =
      some (scanCfg A none A.initial [] [] [] (A.accept q :: output)) := by
  simp [TripleQuery.machine, TripleQuery.program, scanCfg, TripleQuery.cfg, store, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, rememberMiddle, rememberRight, empty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

/-- Exact canonical cleanup after a synchronized scan; the time bound is
linear in the total payload length, including unequal and empty fields. -/
def scanRun (A : Automaton) (q : A.Q) (left middle right output : List Bool) :
    EvalsToInTime (TripleQuery.machine A).step (scanCfg A (some .scan) q left middle right output)
      (some (scanCfg A none A.initial [] [] []
        (A.accept (result A q left middle right) :: output)))
      (left.length + middle.length + right.length + 1) := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    simpa only [result_empty, List.length_nil, Nat.zero_add] using (show EvalsToInTime (TripleQuery.machine A).step
      (scanCfg A (some .scan) q [] [] [] output)
      (some (scanCfg A none A.initial [] [] [] (A.accept q :: output))) 1 from
      { steps := 1, evals_in_steps := step_empty A q output, steps_le_m := le_rfl })
  · have hne : left ≠ [] ∨ middle ≠ [] ∨ right ≠ [] := by tauto
    have hs : EvalsToInTime (TripleQuery.machine A).step
        (scanCfg A (some .scan) q left middle right output)
        (some (scanCfg A (some .scan)
          (A.transition q left.head? middle.head? right.head?)
          left.tail middle.tail right.tail output)) 1 :=
      { steps := 1, evals_in_steps := step_nonempty A q left middle right output hne,
        steps_le_m := le_rfl }
    have ht := scanRun A (A.transition q left.head? middle.head? right.head?)
      left.tail middle.tail right.tail output
    have hc := EvalsToInTime.trans (TripleQuery.machine A).step 1
      (left.tail.length + middle.tail.length + right.tail.length + 1) _ _ _ hs ht
    have hr : result A q left middle right =
        result A (A.transition q left.head? middle.head? right.head?)
          left.tail middle.tail right.tail := by rw [result]; simp only [h, ↓reduceDIte]
    rw [hr]
    exact { hc with
      steps_le_m := by
        apply le_trans hc.steps_le_m
        cases left <;> cases middle <;> cases right <;> simp_all <;> omega }
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega


end RV.Extensions.UniformTC0.Routes.Machines.TripleQuery
