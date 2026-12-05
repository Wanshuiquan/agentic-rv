module

public import Extensions.UniformTC0.Routes.Machines.Pipeline

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Pipeline

open Embedding RoutedReplay

local instance pipelineReplayFinK (A : BoolMachine) : Fintype A.K := A.kFin

@[simp] theorem step_scan_cons (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (state : State A B) (bit : Bool)
    (input restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B combine).step
      (cfg A B combine (some scan) state restWork markersData outputData
        (Function.update leftData A.k₀ (bit :: input)) rightData) =
    some (cfg A B combine (some scan) (remember state (some bit))
      (bit :: restWork) markersData outputData
      (Function.update leftData A.k₀ input) rightData) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, scan,
    remember, rememberedBit, RoutedReplay.left, RoutedReplay.work,
    Replay.remember, Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [store, Function.update, h]
    · simp [store, Function.update]

@[simp] theorem step_scan_nil (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (state : State A B) (restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B combine).step
      (cfg A B combine (some scan) state restWork markersData outputData
        (Function.update leftData A.k₀ []) rightData) =
    some (cfg A B combine (some restore) (remember state none)
      restWork markersData outputData
      (Function.update leftData A.k₀ []) rightData) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, scan, restore,
    remember, RoutedReplay.left, Replay.remember, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [store, Function.update, h]
    · simp [store, Function.update]

@[simp] theorem step_restore_cons (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (state : State A B) (bit : Bool)
    (restWork input replay markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B combine).step
      (cfg A B combine (some restore) state (bit :: restWork) markersData outputData
        (Function.update leftData A.k₀ input)
        (Function.update rightData B.k₀ replay)) =
    some (cfg A B combine (some restore) (remember state (some bit))
      restWork markersData outputData
      (Function.update leftData A.k₀ (bit :: input))
      (Function.update rightData B.k₀ (bit :: replay))) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, restore,
    remember, rememberedBit, RoutedReplay.left, RoutedReplay.right,
    RoutedReplay.work, Replay.remember, Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [store, Function.update, h]
    · by_cases h : k = B.k₀ <;> simp [store, Function.update, h]

@[simp] theorem step_restore_nil (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (state : State A B) (input replay markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B combine).step
      (cfg A B combine (some restore) state [] markersData outputData
        (Function.update leftData A.k₀ input)
        (Function.update rightData B.k₀ replay)) =
    some (cfg A B combine (some (leftLabel A.main)) (remember state none)
      [] markersData outputData
      (Function.update leftData A.k₀ input)
      (Function.update rightData B.k₀ replay)) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, restore,
    leftLabel, remember, RoutedReplay.left, RoutedReplay.right,
    RoutedReplay.work, Replay.remember, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [store, Function.update, h]
    · by_cases h : k = B.k₀ <;> simp [store, Function.update, h]

def pipelineOneStep (A B : BoolMachine) (combine : Bool → Bool → Bool)
    {source target : (machine A B combine).Cfg}
    (h : (machine A B combine).step source = some target) :
    EvalsToInTime (machine A B combine).step source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

def scanWord (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (state : State A B) (word restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    EvalsToInTime (machine A B combine).step
      (cfg A B combine (some scan) state restWork markersData outputData
        (Function.update leftData A.k₀ word) rightData)
      (some (cfg A B combine (some restore) (remember state none)
        (word.reverse ++ restWork) markersData outputData
        (Function.update leftData A.k₀ []) rightData))
      (word.length + 1) := by
  induction word generalizing state restWork with
  | nil =>
      exact pipelineOneStep A B combine
        (step_scan_nil A B combine state restWork markersData outputData leftData rightData)
  | cons bit word ih =>
      have hstep := pipelineOneStep A B combine
        (step_scan_cons A B combine state bit word restWork markersData outputData
          leftData rightData)
      have hrest := ih (remember state (some bit)) (bit :: restWork)
      have h := EvalsToInTime.trans (machine A B combine).step 1 (word.length + 1)
        _ _ _ hstep hrest
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc]

def restoreWord (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (state : State A B) (reverse input replay markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    EvalsToInTime (machine A B combine).step
      (cfg A B combine (some restore) state reverse markersData outputData
        (Function.update leftData A.k₀ input)
        (Function.update rightData B.k₀ replay))
      (some (cfg A B combine (some (leftLabel A.main)) (remember state none)
        [] markersData outputData
        (Function.update leftData A.k₀ (reverse.reverse ++ input))
        (Function.update rightData B.k₀ (reverse.reverse ++ replay))))
      (reverse.length + 1) := by
  induction reverse generalizing state input replay with
  | nil =>
      exact pipelineOneStep A B combine
        (step_restore_nil A B combine state input replay markersData outputData
          leftData rightData)
  | cons bit reverse ih =>
      have hstep := pipelineOneStep A B combine
        (step_restore_cons A B combine state bit reverse input replay markersData outputData
          leftData rightData)
      have hrest := ih (remember state (some bit)) (bit :: input) (bit :: replay)
      have h := EvalsToInTime.trans (machine A B combine).step 1 (reverse.length + 1)
        _ _ _ hstep hrest
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc]

@[simp] theorem initList_eq (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (word : List Bool) :
    initList (machine A B combine) word =
      cfg A B combine (some scan) (initialState A B) [] [] []
        (Function.update (fun _ => []) A.k₀ word) (fun _ => []) := by
  unfold initList cfg
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀
      · subst k
        simp [machine, store, RoutedReplay.left, Function.update]
        change word = word
        rfl
      · simp [machine, store, RoutedReplay.left, Function.update, h]
    · simp [machine, store, RoutedReplay.left, Function.update]

/-- Exact replay prefix of the composed pipeline. After `2|word|+2` steps the
query is restored on the left input, copied to the right input, and control is
at the left program's entry label. -/
def duplicateWord (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (word : List Bool) :
    EvalsToInTime (machine A B combine).step
      (initList (machine A B combine) word)
      (some (cfg A B combine (some (leftLabel A.main))
        (remember (remember (initialState A B) none) none)
        [] [] []
        (Function.update (fun _ => []) A.k₀ word)
        (Function.update (fun _ => []) B.k₀ word)))
      (2 * word.length + 2) := by
  rw [initList_eq]
  have hscan := scanWord A B combine (initialState A B) word [] [] []
    (fun _ => []) (fun _ => [])
  have hrestore := restoreWord A B combine (remember (initialState A B) none)
    word.reverse [] [] [] [] (fun _ => []) (fun _ => [])
  have hemptyB : Function.update (fun _ : B.K => ([] : List Bool)) B.k₀ [] =
      (fun _ => []) := by
    funext k
    by_cases hk : k = B.k₀ <;> simp [Function.update, hk]
  have hrestore' : EvalsToInTime (machine A B combine).step
      (cfg A B combine (some restore) (remember (initialState A B) none)
        (word.reverse ++ []) [] []
        (Function.update (fun _ => []) A.k₀ []) (fun _ => []))
      (some (cfg A B combine (some (leftLabel A.main))
        (remember (remember (initialState A B) none) none)
        [] [] []
        (Function.update (fun _ => []) A.k₀ (word.reverse.reverse ++ []))
        (Function.update (fun _ => []) B.k₀ (word.reverse.reverse ++ []))))
      (word.reverse.length + 1) := by
    simpa only [List.append_nil, hemptyB] using hrestore
  have h := EvalsToInTime.trans (machine A B combine).step
    (word.length + 1) (word.reverse.length + 1) _ _ _ hscan hrestore'
  convert h using 1 <;>
    simp [remember, Replay.remember, List.append_assoc] <;> omega

end RV.Extensions.UniformTC0.Routes.Machines.Pipeline
