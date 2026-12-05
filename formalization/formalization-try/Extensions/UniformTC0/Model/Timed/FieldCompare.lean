module

public import Extensions.UniformTC0.Model.Timed.Fields

@[expose] public section

open Computability Turing

namespace RV.Extensions.UniformTC0.Model.Timed.FieldCompare

inductive Stack where | left | right | output
deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.left, .right, .output] (by intro stack; cases stack <;> simp)

/-- Most recently popped pair and the equality accumulated so far. -/
abbrev State := (Option Bool × Option Bool) × Bool

def initialState : State := ((none, none), true)

def rememberLeft (state : State) (symbol : Option Bool) : State :=
  ((symbol, state.1.2), state.2)

def rememberRight (state : State) (symbol : Option Bool) : State :=
  ((state.1.1, symbol), state.2 && decide (state.1.1 = symbol))

def bothEmpty (state : State) : Bool :=
  state.1.1.isNone && state.1.2.isNone

def machine : FinTM2 where
  K := Stack
  k₀ := .left
  k₁ := .output
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := State
  initialState := FieldCompare.initialState
  m _ :=
    TM2.Stmt.pop .left rememberLeft <|
      TM2.Stmt.pop .right rememberRight <|
        TM2.Stmt.branch bothEmpty
          (TM2.Stmt.push .output (fun state => state.2) <|
            TM2.Stmt.load (fun _ => FieldCompare.initialState) TM2.Stmt.halt)
          (TM2.Stmt.goto (fun _ => ()))

def cfg (label : Option Unit) (state : State)
    (left right output : List Bool) : machine.Cfg where
  l := label
  var := state
  stk
    | .left => left
    | .right => right
    | .output => output

@[simp] theorem step_pair (previousLeft previousRight : Option Bool) (equal : Bool) (leftBit rightBit : Bool)
    (left right output : List Bool) :
    machine.step (cfg (some ()) ((previousLeft, previousRight), equal)
      (leftBit :: left) (rightBit :: right) output) =
    some (cfg (some ()) ((some leftBit, some rightBit),
      equal && decide (leftBit = rightBit)) left right output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_empty (previousLeft previousRight : Option Bool) (equal : Bool) (output : List Bool) :
    machine.step (cfg (some ()) ((previousLeft, previousRight), equal) [] [] output) =
    some (cfg none initialState [] [] (equal :: output)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl


@[simp] theorem step_leftOnly (previousLeft previousRight : Option Bool)
    (equal leftBit : Bool) (left output : List Bool) :
    machine.step (cfg (some ()) ((previousLeft, previousRight), equal)
      (leftBit :: left) [] output) =
    some (cfg (some ()) ((some leftBit, none), false) left [] output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_rightOnly (previousLeft previousRight : Option Bool)
    (equal rightBit : Bool) (right output : List Bool) :
    machine.step (cfg (some ()) ((previousLeft, previousRight), equal)
      [] (rightBit :: right) output) =
    some (cfg (some ()) ((none, some rightBit), false) [] right output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl
/-- Empty saved fields are compared and the result is emitted in one step. -/
def compareEmpty (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg (some ()) initialState [] [] output)
      (some (cfg none initialState [] [] (true :: output))) 1 :=
  { steps := 1, evals_in_steps := step_empty none none true output, steps_le_m := le_rfl }


/-- Compare two saved payload stacks from an arbitrary accumulated equality state.
The machine consumes both stacks, emits the result, and takes one step per
position of the longer stack plus the final empty-stack step. -/
def compareFrom (previousLeft previousRight : Option Bool) (equal : Bool)
    (left right output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg (some ()) ((previousLeft, previousRight), equal) left right output)
      (some (cfg none initialState [] []
        ((equal && decide (left = right)) :: output)))
      (max left.length right.length + 1) :=
  match left, right with
  | [], [] => by
      simpa using (show StateTransition.EvalsToInTime machine.step
        (cfg (some ()) ((previousLeft, previousRight), equal) [] [] output)
        (some (cfg none initialState [] [] (equal :: output))) 1 from
        { steps := 1
          evals_in_steps := step_empty previousLeft previousRight equal output
          steps_le_m := le_rfl })
  | leftBit :: left, [] => by
      have hStep : StateTransition.EvalsToInTime machine.step
          (cfg (some ()) ((previousLeft, previousRight), equal)
            (leftBit :: left) [] output)
          (some (cfg (some ()) ((some leftBit, none), false) left [] output)) 1 :=
        { steps := 1
          evals_in_steps := step_leftOnly previousLeft previousRight equal
            leftBit left output
          steps_le_m := le_rfl }
      have hRest := compareFrom (some leftBit) none false left [] output
      have h := StateTransition.EvalsToInTime.trans machine.step 1
        (max left.length 0 + 1)
        (cfg (some ()) ((previousLeft, previousRight), equal)
          (leftBit :: left) [] output)
        (cfg (some ()) ((some leftBit, none), false) left [] output)
        (some (cfg none initialState [] [] (false :: output))) hStep hRest
      convert h using 1 <;> simp
  | [], rightBit :: right => by
      have hStep : StateTransition.EvalsToInTime machine.step
          (cfg (some ()) ((previousLeft, previousRight), equal)
            [] (rightBit :: right) output)
          (some (cfg (some ()) ((none, some rightBit), false) [] right output)) 1 :=
        { steps := 1
          evals_in_steps := step_rightOnly previousLeft previousRight equal
            rightBit right output
          steps_le_m := le_rfl }
      have hRest := compareFrom none (some rightBit) false [] right output
      have h := StateTransition.EvalsToInTime.trans machine.step 1
        (max 0 right.length + 1)
        (cfg (some ()) ((previousLeft, previousRight), equal)
          [] (rightBit :: right) output)
        (cfg (some ()) ((none, some rightBit), false) [] right output)
        (some (cfg none initialState [] [] (false :: output))) hStep hRest
      convert h using 1 <;> simp
  | leftBit :: left, rightBit :: right => by
      have hStep : StateTransition.EvalsToInTime machine.step
          (cfg (some ()) ((previousLeft, previousRight), equal)
            (leftBit :: left) (rightBit :: right) output)
          (some (cfg (some ()) ((some leftBit, some rightBit),
            equal && decide (leftBit = rightBit)) left right output)) 1 :=
        { steps := 1
          evals_in_steps := step_pair previousLeft previousRight equal
            leftBit rightBit left right output
          steps_le_m := le_rfl }
      have hRest := compareFrom (some leftBit) (some rightBit)
        (equal && decide (leftBit = rightBit)) left right output
      have h := StateTransition.EvalsToInTime.trans machine.step 1
        (max left.length right.length + 1)
        (cfg (some ()) ((previousLeft, previousRight), equal)
          (leftBit :: left) (rightBit :: right) output)
        (cfg (some ()) ((some leftBit, some rightBit),
          equal && decide (leftBit = rightBit)) left right output)
        (some (cfg none initialState [] []
          (((equal && decide (leftBit = rightBit)) &&
            decide (left = right)) :: output))) hStep hRest
      convert h using 1 <;> simp [Bool.and_assoc]

termination_by left.length + right.length

/-- Compare two complete saved fields, emitting their Boolean equality result. -/
def compare (left right output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg (some ()) initialState left right output)
      (some (cfg none initialState [] [] ((decide (left = right)) :: output)))
      (max left.length right.length + 1) := by
  simpa [initialState] using compareFrom none none true left right output

end RV.Extensions.UniformTC0.Model.Timed.FieldCompare
