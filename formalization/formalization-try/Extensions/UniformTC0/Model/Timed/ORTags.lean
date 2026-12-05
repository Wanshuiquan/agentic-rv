module

public import Extensions.UniformTC0.Model.Timed.ORMachine

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

def tagState (a b c : Bool) : State :=
  { initialState with tags := ⟨a, b, c⟩ }

def readTag3 (a b c : Bool) (rest : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .tag0) initialState (a :: b :: c :: rest) [] [] [] [] [] [] [])
      (some (cfg (some (if isConstTag (tagState a b c) then .constValue else .unary))
        (tagState a b c) rest [] [] [] [] [] [] [])) 3 := by
  have h0 : EvalsToInTime machine.step
      (cfg (some .tag0) initialState (a :: b :: c :: rest) [] [] [] [] [] [] [])
      (some (cfg (some .tag1) (setTag0 initialState (some a))
        (b :: c :: rest) [] [] [] [] [] [] [])) 1 :=
    { steps := 1
      evals_in_steps := step_tag0 initialState a (b :: c :: rest) [] [] [] [] [] [] []
      steps_le_m := le_rfl }
  have h1 : EvalsToInTime machine.step
      (cfg (some .tag1) (setTag0 initialState (some a))
        (b :: c :: rest) [] [] [] [] [] [] [])
      (some (cfg (some .tag2) (setTag1 (setTag0 initialState (some a)) (some b))
        (c :: rest) [] [] [] [] [] [] [])) 1 :=
    { steps := 1
      evals_in_steps := step_tag1 _ b (c :: rest) [] [] [] [] [] [] []
      steps_le_m := le_rfl }
  have h2 : EvalsToInTime machine.step
      (cfg (some .tag2) (setTag1 (setTag0 initialState (some a)) (some b))
        (c :: rest) [] [] [] [] [] [] [])
      (some (cfg (some (if isConstTag (tagState a b c) then .constValue else .unary))
        (tagState a b c) rest [] [] [] [] [] [] [])) 1 :=
    { steps := 1
      evals_in_steps := step_tag2 _ c rest [] [] [] [] [] [] []
      steps_le_m := le_rfl }
  exact EvalsToInTime.trans machine.step 2 1 _ _ _
    (EvalsToInTime.trans machine.step 1 1 _ _ _ h0 h1) h2

def readNonconstTag3 (a b c : Bool) (rest : List Bool)
    (h : isConstTag (tagState a b c) = false) :
    EvalsToInTime machine.step
      (cfg (some .tag0) initialState (a :: b :: c :: rest) [] [] [] [] [] [] [])
      (some (cfg (some .unary) (tagState a b c) rest [] [] [] [] [] [] [])) 3 := by
  simpa [h] using readTag3 a b c rest

def readConstTag4 (value : Bool) (rest : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .tag0) initialState (false :: true :: true :: value :: rest)
        [] [] [] [] [] [] [])
      (some (cfg (some .unary) (tagState false true true) rest [] [] [] [] [] [] [])) 4 := by
  have h3 : EvalsToInTime machine.step
      (cfg (some .tag0) initialState (false :: true :: true :: value :: rest)
        [] [] [] [] [] [] [])
      (some (cfg (some .constValue) (tagState false true true) (value :: rest)
        [] [] [] [] [] [] [])) 3 := by
    simpa [isConstTag, tagState] using readTag3 false true true (value :: rest)
  have h1 : EvalsToInTime machine.step
      (cfg (some .constValue) (tagState false true true) (value :: rest)
        [] [] [] [] [] [] [])
      (some (cfg (some .unary) (tagState false true true) rest [] [] [] [] [] [] [])) 1 :=
    { steps := 1
      evals_in_steps := step_constValue _ value rest [] [] [] [] [] [] []
      steps_le_m := le_rfl }
  exact EvalsToInTime.trans machine.step 3 1 _ _ _ h3 h1

@[simp] theorem initList_eq (word : List Bool) :
    initList machine word =
      cfg (some .tag0) initialState word [] [] [] [] [] [] [] := by
  unfold initList cfg
  congr 2
  funext k
  cases k <;> rfl

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
