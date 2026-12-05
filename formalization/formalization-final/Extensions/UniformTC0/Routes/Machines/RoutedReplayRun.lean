module

public import Extensions.UniformTC0.Routes.Machines.RoutedReplay

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.RoutedReplay
open Embedding

local instance (A : BoolMachine) : Fintype A.K := A.kFin

@[simp] theorem step_restore_cons (A B : BoolMachine) (state : Replay.State)
    (bit : Bool) (restWork input replay markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some .restore) state (bit :: restWork) markersData outputData
        (Function.update leftData A.k₀ input)
        (Function.update rightData B.k₀ replay)) =
    some (cfg A B (some .restore) (Replay.remember state (some bit))
      restWork markersData outputData
      (Function.update leftData A.k₀ (bit :: input))
      (Function.update rightData B.k₀ (bit :: replay))) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, left, right, work,
    Replay.remember, Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [Function.update, h]
    · by_cases h : k = B.k₀ <;> simp [Function.update, h]

@[simp] theorem step_restore_nil (A B : BoolMachine) (state : Replay.State)
    (input replay markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some .restore) state [] markersData outputData
        (Function.update leftData A.k₀ input)
        (Function.update rightData B.k₀ replay)) =
    some (cfg A B (some .done) (Replay.remember state none)
      [] markersData outputData
      (Function.update leftData A.k₀ input)
      (Function.update rightData B.k₀ replay)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, left, right, work,
    Replay.remember, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [Function.update, h]
    · by_cases h : k = B.k₀ <;> simp [Function.update, h]

def routedOneStep (A B : BoolMachine) {source target : (machine A B).Cfg}
    (h : (machine A B).step source = some target) :
    EvalsToInTime (machine A B).step source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

/-- Scan the selected left input stack into the fresh work stack, preserving
all other component and controller stacks. -/
def scanWord (A B : BoolMachine) (state : Replay.State)
    (word restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some .scan) state restWork markersData outputData
        (Function.update leftData A.k₀ word) rightData)
      (some (cfg A B (some .restore) (Replay.remember state none)
        (word.reverse ++ restWork) markersData outputData
        (Function.update leftData A.k₀ []) rightData))
      (word.length + 1) := by
  induction word generalizing state restWork with
  | nil =>
      exact routedOneStep A B (step_scan_nil A B state restWork markersData outputData
        leftData rightData)
  | cons bit word ih =>
      have hstep := routedOneStep A B
        (step_scan_cons A B state bit word restWork markersData outputData
          leftData rightData)
      have hrest := ih (Replay.remember state (some bit)) (bit :: restWork)
      have h := EvalsToInTime.trans (machine A B).step 1 (word.length + 1)
        _ _ _ hstep hrest
      convert h using 1 <;>
        simp [Replay.remember, List.reverse_cons, List.append_assoc]

/-- Restore the fresh work stack into both selected component input stacks,
preserving the tails and every non-input stack. -/
def restoreWord (A B : BoolMachine) (state : Replay.State)
    (reverse input replay markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some .restore) state reverse markersData outputData
        (Function.update leftData A.k₀ input)
        (Function.update rightData B.k₀ replay))
      (some (cfg A B (some .done) (Replay.remember state none)
        [] markersData outputData
        (Function.update leftData A.k₀ (reverse.reverse ++ input))
        (Function.update rightData B.k₀ (reverse.reverse ++ replay))))
      (reverse.length + 1) := by
  induction reverse generalizing state input replay with
  | nil =>
      exact routedOneStep A B (step_restore_nil A B state input replay markersData outputData
        leftData rightData)
  | cons bit reverse ih =>
      have hstep := routedOneStep A B
        (step_restore_cons A B state bit reverse input replay markersData outputData
          leftData rightData)
      have hrest := ih (Replay.remember state (some bit)) (bit :: input) (bit :: replay)
      have h := EvalsToInTime.trans (machine A B).step 1 (reverse.length + 1)
        _ _ _ hstep hrest
      convert h using 1 <;>
        simp [Replay.remember, List.reverse_cons, List.append_assoc]

/-- Exact routed replay: duplicate a word from `A.k₀` to `B.k₀`, restoring the
source in the same order and leaving all other stacks empty. -/
def duplicateWord (A B : BoolMachine) (word : List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some .scan) Replay.initialState [] [] []
        (Function.update (fun _ => []) A.k₀ word) (fun _ => []))
      (some (cfg A B (some .done)
        (Replay.remember (Replay.remember Replay.initialState none) none)
        [] [] []
        (Function.update (fun _ => []) A.k₀ word)
        (Function.update (fun _ => []) B.k₀ word)))
      (2 * word.length + 2) := by
  have hscan := scanWord A B Replay.initialState word [] [] []
    (fun _ => []) (fun _ => [])
  have hrestore := restoreWord A B (Replay.remember Replay.initialState none)
    word.reverse [] [] [] [] (fun _ => []) (fun _ => [])
  have hemptyB : Function.update (fun _ : B.K => ([] : List Bool)) B.k₀ [] =
      (fun _ => []) := by
    funext k
    by_cases hk : k = B.k₀ <;> simp [Function.update, hk]
  have hrestore' : EvalsToInTime (machine A B).step
      (cfg A B (some .restore) (Replay.remember Replay.initialState none)
        (word.reverse ++ []) [] []
        (Function.update (fun _ => []) A.k₀ []) (fun _ => []))
      (some (cfg A B (some .done)
        (Replay.remember (Replay.remember Replay.initialState none) none)
        [] [] []
        (Function.update (fun _ => []) A.k₀ (word.reverse.reverse ++ []))
        (Function.update (fun _ => []) B.k₀ (word.reverse.reverse ++ []))))
      (word.reverse.length + 1) := by
    simpa only [List.append_nil, hemptyB] using hrestore
  have h := EvalsToInTime.trans (machine A B).step
    (word.length + 1) (word.reverse.length + 1) _ _ _ hscan hrestore'
  convert h using 1 <;>
    simp [Replay.remember, List.append_assoc] <;> omega

end RV.Extensions.UniformTC0.Routes.Machines.RoutedReplay
