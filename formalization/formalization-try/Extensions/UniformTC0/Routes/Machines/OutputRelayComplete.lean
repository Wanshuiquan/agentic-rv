module
public import Extensions.UniformTC0.Routes.Machines.OutputRelayComponentRun
@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
open Embedding

theorem init_eq (A B : BoolMachine) (input : List Bool) :
    initList (machine A B) input =
      leftCfg A B (initList A.finTM2 input) (initialState A B) [] [] [] (fun _ => []) := by
  simp [initList, leftCfg, cfg, store, initialState, withLeft, machine]
  congr 1
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀
      · subst k
        simp [store, RoutedReplay.left]
        change input = input
        rfl
      · simp [store, RoutedReplay.left, h]
    · simp [store, RoutedReplay.left]

theorem halt_eq (A B : BoolMachine) (output : List Bool)
    (frame : State A B) :
    rightFinishCfg A B (haltList B.finTM2 output) frame [] [] [] (fun _ => []) =
      haltList (machine A B) output := by
  simp [haltList, rightFinishCfg, cfg, store, initialState, machine]
  congr 1
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · simp [store, RoutedReplay.right]
    · by_cases h : k = B.k₁
      · subst k
        simp [store, RoutedReplay.right]
        change output = output
        rfl
      · simp [store, RoutedReplay.right, h]

/-- Full executable composition in the relay frame. `A` runs from canonical
input to a clean word output, that word is copied into `B`'s canonical input,
and `B` runs to its clean output. -/
def runFramed (A B : BoolMachine) (input produced output : List Bool)
    (boundA boundB : Nat)
    (hA : EvalsToInTime A.step (initList A.finTM2 input)
      (some (haltList A.finTM2 produced)) boundA)
    (hB : EvalsToInTime B.step (initList B.finTM2 produced)
      (some (haltList B.finTM2 output)) boundB) :
    EvalsToInTime (machine A B).step
      (leftCfg A B (initList A.finTM2 input) (initialState A B) [] [] [] (fun _ => []))
      (some (rightFinishCfg A B (haltList B.finTM2 output)
        (remember (remember (initialState A B) none) none) [] [] [] (fun _ => [])))
      (boundA + (2 * produced.length + 2) + boundB) := by
  let frame := initialState A B
  let emptyA : A.K → List Bool := fun _ => []
  let emptyB : B.K → List Bool := fun _ => []
  let frame' := remember (remember frame none) none
  let start := leftCfg A B (initList A.finTM2 input) frame [] [] [] emptyB
  let finish := rightFinishCfg A B (haltList B.finTM2 output) frame' [] [] [] emptyA
  have huA : Function.update emptyA A.k₁ produced =
      (fun k => if k = A.k₁ then produced else []) := by
    funext k; by_cases hk : k = A.k₁ <;> simp [emptyA, Function.update, hk]
  have huB : Function.update emptyB B.k₀ produced =
      (fun k => if k = B.k₀ then produced else []) := by
    funext k; by_cases hk : k = B.k₀ <;> simp [emptyB, Function.update, hk]
  have hleft := runLeft A B frame [] [] [] emptyB hA
    (init_to_halt_steps_pos A.finTM2 input produced boundA hA)
  have hleft' : EvalsToInTime (machine A B).step start
      (some (cfg A B (some scan) frame [] [] []
        (Function.update emptyA A.k₁ produced) emptyB)) boundA := by
    simpa [start, leftFinishCfg, cfg, store, frame, emptyA, emptyB,
      haltList, withLeft, Function.update, initialState, huA] using hleft
  have heA : Function.update emptyA A.k₁ [] = emptyA := by
    funext k; simp [emptyA, Function.update]
  have heB : Function.update emptyB B.k₀ [] = emptyB := by
    funext k; simp [emptyB, Function.update]
  have hrelay := relayWord A B frame produced [] [] emptyA emptyB
  have hrelay' : EvalsToInTime (machine A B).step
      (cfg A B (some scan) frame [] [] []
        (Function.update emptyA A.k₁ produced) emptyB)
      (some (cfg A B (some (rightLabel B.main)) frame' [] [] [] emptyA
        (Function.update emptyB B.k₀ produced))) (2*produced.length+2) := by
    simpa [heA, heB, frame'] using hrelay
  have hright := runRight A B frame' [] [] [] emptyA hB
    (init_to_halt_steps_pos B.finTM2 produced output boundB hB)
  have hright' : EvalsToInTime (machine A B).step
      (cfg A B (some (rightLabel B.main)) frame' [] [] [] emptyA
        (Function.update emptyB B.k₀ produced))
      (some finish) boundB := by
    simpa [finish, rightCfg, cfg, store, frame', emptyA, emptyB,
      initList, withRight, Function.update, initialState, frame, remember,
      Replay.remember, huB] using hright
  have h₁ := EvalsToInTime.trans (machine A B).step boundA
    (2*produced.length+2) _ _ _ hleft' hrelay'
  have h := EvalsToInTime.trans (machine A B).step
    ((2*produced.length+2)+boundA) boundB _ _ _ h₁ hright'
  exact {h with steps_le_m := by apply le_trans h.steps_le_m; omega}

/-- Canonical finite-machine composition: no preloaded second input and no
residual relay or component stacks at halt. -/
def run (A B : BoolMachine) (input produced output : List Bool)
    (boundA boundB : Nat)
    (hA : EvalsToInTime A.step (initList A.finTM2 input)
      (some (haltList A.finTM2 produced)) boundA)
    (hB : EvalsToInTime B.step (initList B.finTM2 produced)
      (some (haltList B.finTM2 output)) boundB) :
    EvalsToInTime (machine A B).step (initList (machine A B) input)
      (some (haltList (machine A B) output))
      (boundA + (2 * produced.length + 2) + boundB) := by
  rw [init_eq]
  rw [← halt_eq A B output (remember (remember (initialState A B) none) none)]
  exact runFramed A B input produced output boundA boundB hA hB

end RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
