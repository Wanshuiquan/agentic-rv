module

public import Extensions.UniformTC0.Routes.Machines.OutputController

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.OutputController

@[simp] theorem step_readLeft (combine : Bool → Bool → Bool) (state : State)
    (a : Bool) (left right output : List Bool) :
    (machine combine).step
      (cfg combine (some .readLeft) state (a :: left) right output) =
    some (cfg combine (some .readRight) (saveLeft state (some a)) left right output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, saveLeft,
    Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_readRight (combine : Bool → Bool → Bool) (state : State)
    (b : Bool) (left right output : List Bool) :
    (machine combine).step
      (cfg combine (some .readRight) state left (b :: right) output) =
    some (cfg combine (some .emit) (saveRight state (some b)) left right output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, saveRight,
    Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_emit (combine : Bool → Bool → Bool) (state : State)
    (left right output : List Bool) :
    (machine combine).step
      (cfg combine (some .emit) state left right output) =
    some (cfg combine (some .done) initialState left right
      (answer combine state :: output)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, initialState,
    Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_done (combine : Bool → Bool → Bool) (state : State)
    (left right output : List Bool) :
    (machine combine).step (cfg combine (some .done) state left right output) =
      some (cfg combine none state left right output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux]
  congr 2

@[simp] theorem haltList_eq (combine : Bool → Bool → Bool) (output : List Bool) :
    haltList (machine combine) output = cfg combine none initialState [] [] output := by
  unfold haltList cfg
  congr 2
  funext stack
  cases stack <;> rfl

def controllerOneStep (combine : Bool → Bool → Bool)
    {source target : (machine combine).Cfg}
    (h : (machine combine).step source = some target) :
    EvalsToInTime (machine combine).step source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

/-- The finite Boolean controller consumes one bit from each component,
combines them, restores the distinguished initial state, and cleanly halts. -/
def run (combine : Bool → Bool → Bool) (a b : Bool) :
    EvalsToInTime (machine combine).step
      (cfg combine (some .readLeft) initialState [a] [b] [])
      (some (haltList (machine combine) [combine a b])) 4 := by
  let leftState := saveLeft initialState (some a)
  let bothState := saveRight leftState (some b)
  have h0 := controllerOneStep combine
    (step_readLeft combine initialState a [] [b] [])
  have h1 := controllerOneStep combine
    (step_readRight combine leftState b [] [] [])
  have hanswer : answer combine bothState = combine a b := by
    rfl
  have h2 : EvalsToInTime (machine combine).step
      (cfg combine (some .emit) bothState [] [] [])
      (some (cfg combine (some .done) initialState [] [] [combine a b])) 1 := by
    simpa [hanswer] using controllerOneStep combine (step_emit combine bothState [] [] [])
  have h3 : EvalsToInTime (machine combine).step
      (cfg combine (some .done) initialState [] [] [combine a b])
      (some (haltList (machine combine) [combine a b])) 1 := by
    convert controllerOneStep combine
      (step_done combine initialState [] [] [combine a b]) using 1
    exact congrArg some (haltList_eq combine [combine a b])
  exact EvalsToInTime.trans (machine combine).step 3 1 _ _ _
    (EvalsToInTime.trans (machine combine).step 2 1 _ _ _
      (EvalsToInTime.trans (machine combine).step 1 1 _ _ _ h0 h1) h2) h3

end RV.Extensions.UniformTC0.Routes.Machines.OutputController
