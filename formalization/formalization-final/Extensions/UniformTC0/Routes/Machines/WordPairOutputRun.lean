module

public import Extensions.UniformTC0.Routes.Machines.WordPair

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.WordPair

open Embedding RoutedReplay

local instance wordPairOutputFinK (A : BoolMachine) : Fintype A.K := A.kFin

@[simp] theorem step_drainLeft_cons (A B : BoolMachine) 
    (state : State A B) (bit : Bool)
    (input restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some readLeft) state restWork markersData outputData
        (Function.update leftData A.k₁ (bit :: input)) rightData) =
    some (cfg A B (some readLeft) (remember state (some bit))
      (bit :: restWork) markersData outputData
      (Function.update leftData A.k₁ input) rightData) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, readLeft,
    remember, rememberedBit, RoutedReplay.left, RoutedReplay.work,
    Replay.remember, Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₁ <;> simp [store, Function.update, h]
    · simp [store, Function.update]

@[simp] theorem step_drainLeft_nil (A B : BoolMachine) 
    (state : State A B) (restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some readLeft) state restWork markersData outputData
        (Function.update leftData A.k₁ []) rightData) =
    some (cfg A B (some readRight) (remember state none)
      restWork markersData outputData
      (Function.update leftData A.k₁ []) rightData) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, readLeft, readRight,
    remember, RoutedReplay.left, Replay.remember, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₁ <;> simp [store, Function.update, h]
    · simp [store, Function.update]

@[simp] theorem step_drainRight_cons (A B : BoolMachine) 
    (state : State A B) (bit : Bool)
    (input restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some readRight) state restWork markersData outputData
        leftData (Function.update rightData B.k₁ (bit :: input))) =
    some (cfg A B (some readRight) (remember state (some bit))
      (bit :: restWork) markersData outputData
      leftData (Function.update rightData B.k₁ input)) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, readRight,
    remember, rememberedBit, RoutedReplay.right, RoutedReplay.work,
    Replay.remember, Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · simp [store, Function.update]
    · by_cases h : k = B.k₁ <;> simp [store, Function.update, h]

@[simp] theorem step_drainRight_nil (A B : BoolMachine) 
    (state : State A B) (restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some readRight) state restWork markersData outputData
        leftData (Function.update rightData B.k₁ [])) =
    some (cfg A B (some emit) (remember state none)
      restWork markersData outputData
      leftData (Function.update rightData B.k₁ [])) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, readRight, emit,
    remember, RoutedReplay.right, Replay.remember, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · simp [store, Function.update]
    · by_cases h : k = B.k₁ <;> simp [store, Function.update, h]

@[simp] theorem step_done (A B : BoolMachine)
    (s : State A B) (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B).step (cfg A B (some done) s w m o ls rs) =
      some (cfg A B none s w m o ls rs) := by
  simp [FinTM2.step,machine,cfg,TM2.step,TM2.stepAux,done]
  rfl

@[simp] theorem haltList_eq_cfg (A B : BoolMachine)
    (bits : List Bool) :
    haltList (machine A B) bits =
      cfg A B none (initialState A B) [] [] bits (fun _ => []) (fun _ => []) := by
  unfold haltList cfg
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k <;> rfl

@[simp] theorem component_halt_output (A : BoolMachine) (bits : List Bool) :
    (haltList A.finTM2 bits).stk A.k₁ = bits := by simp [haltList]

@[simp] theorem component_halt_erase (A : BoolMachine) (bits : List Bool) :
    Function.update (haltList A.finTM2 bits).stk A.k₁ [] = (fun _ => []) := by
  funext k
  by_cases hk : k = A.k₁
  · subst k
    simp
  · simp [Function.update,hk,haltList]

def oneStep (A B : BoolMachine)
    {source target : (machine A B).Cfg}
    (h : (machine A B).step source = some target) :
    EvalsToInTime (machine A B).step source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

def drainLeft (A B : BoolMachine) 
    (state : State A B) (word restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some readLeft) state restWork markersData outputData
        (Function.update leftData A.k₁ word) rightData)
      (some (cfg A B (some readRight) (remember state none)
        (word.reverse ++ restWork) markersData outputData
        (Function.update leftData A.k₁ []) rightData))
      (word.length + 1) := by
  induction word generalizing state restWork with
  | nil =>
      exact oneStep A B
        (step_drainLeft_nil A B state restWork markersData outputData leftData rightData)
  | cons bit word ih =>
      have hstep := oneStep A B
        (step_drainLeft_cons A B state bit word restWork markersData outputData
          leftData rightData)
      have hrest := ih (remember state (some bit)) (bit :: restWork)
      have h := EvalsToInTime.trans (machine A B).step 1 (word.length + 1)
        _ _ _ hstep hrest
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc]

def drainRight (A B : BoolMachine) 
    (state : State A B) (word restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some readRight) state restWork markersData outputData
        leftData (Function.update rightData B.k₁ word))
      (some (cfg A B (some emit) (remember state none)
        (word.reverse ++ restWork) markersData outputData
        leftData (Function.update rightData B.k₁ [])))
      (word.length + 1) := by
  induction word generalizing state restWork with
  | nil =>
      exact oneStep A B
        (step_drainRight_nil A B state restWork markersData outputData leftData rightData)
  | cons bit word ih =>
      have hstep := oneStep A B
        (step_drainRight_cons A B state bit word restWork markersData outputData
          leftData rightData)
      have hrest := ih (remember state (some bit)) (bit :: restWork)
      have h := EvalsToInTime.trans (machine A B).step 1 (word.length + 1)
        _ _ _ hstep hrest
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc]


@[simp] theorem step_emit_cons (A B : BoolMachine) (s : State A B)
    (bit : Bool) (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B).step (cfg A B (some emit) s (bit :: w) m o ls rs) =
      some (cfg A B (some emit) (remember s (some bit)) w m (bit :: o) ls rs) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, emit,
    remember, rememberedBit, RoutedReplay.work, RoutedReplay.output,
    Replay.remember, Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k <;> rfl

@[simp] theorem step_emit_nil (A B : BoolMachine) (s : State A B)
    (m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B).step (cfg A B (some emit) s [] m o ls rs) =
      some (cfg A B (some done) (initialState A B) [] m o ls rs) := by
  simp [FinTM2.step, machine, cfg, store, TM2.step, TM2.stepAux, emit, done,
    remember, RoutedReplay.work, Replay.remember, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k <;> rfl

def emitWord (A B : BoolMachine) (s : State A B) (word m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some emit) s word m o ls rs)
      (some (cfg A B (some done) (initialState A B) [] m (word.reverse ++ o) ls rs))
      (word.length + 1) := by
  induction word generalizing s o with
  | nil => exact oneStep A B (step_emit_nil A B s m o ls rs)
  | cons bit word ih =>
      have hstep := oneStep A B (step_emit_cons A B s bit word m o ls rs)
      have hrest := ih (remember s (some bit)) (bit :: o)
      have h := EvalsToInTime.trans (machine A B).step 1 (word.length + 1)
        _ _ _ hstep hrest
      convert h using 1 <;> simp [List.reverse_cons, List.append_assoc]

/-- Both arbitrary outputs are consumed, concatenated in order, and all
auxiliary stacks and finite control are reset. -/
def runOutput (A B : BoolMachine) (s : State A B) (a b : List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some readLeft) s [] [] []
        (haltList A.finTM2 a).stk (haltList B.finTM2 b).stk)
      (some (haltList (machine A B) (a ++ b)))
      (2 * a.length + 2 * b.length + 4) := by
  have ha : Function.update (haltList A.finTM2 a).stk A.k₁ a =
      (haltList A.finTM2 a).stk := by
    simpa only [component_halt_output A a] using
      Function.update_eq_self A.k₁ (haltList A.finTM2 a).stk
  have hb : Function.update (haltList B.finTM2 b).stk B.k₁ b =
      (haltList B.finTM2 b).stk := by
    simpa only [component_halt_output B b] using
      Function.update_eq_self B.k₁ (haltList B.finTM2 b).stk
  have hleft := drainLeft A B s a [] [] []
    (haltList A.finTM2 a).stk (haltList B.finTM2 b).stk
  simp only [ha, List.append_nil, component_halt_erase A a] at hleft
  have hright := drainRight A B (remember s none) b a.reverse [] []
    (fun _ => []) (haltList B.finTM2 b).stk
  simp only [hb, component_halt_erase B b] at hright
  have hemit := emitWord A B (remember (remember s none) none)
    (b.reverse ++ a.reverse) [] [] (fun _ => []) (fun _ => [])
  simp only [List.reverse_append, List.reverse_reverse, List.append_nil] at hemit
  have hdone := oneStep A B (step_done A B (initialState A B) [] [] (a ++ b)
    (fun _ => []) (fun _ => []))
  rw [← haltList_eq_cfg] at hdone
  have h1 := EvalsToInTime.trans (machine A B).step _ _ _ _ _ hleft hright
  have h2 := EvalsToInTime.trans (machine A B).step _ _ _ _ _ h1 hemit
  have h3 := EvalsToInTime.trans (machine A B).step _ _ _ _ _ h2 hdone
  convert h3 using 1 <;> simp <;> omega

end RV.Extensions.UniformTC0.Routes.Machines.WordPair
