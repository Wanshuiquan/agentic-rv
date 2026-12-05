module

public import Extensions.UniformTC0.Model.Timed.FieldCompare

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.LocalCompare

inductive Stack where | left | right | output
deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.left, .right, .output] (by intro stack; cases stack <;> simp)

inductive Relation where | less | equal | greater
deriving DecidableEq

instance : Fintype Relation :=
  Fintype.ofList [.less, .equal, .greater] (by intro r; cases r <;> simp)

abbrev State := (Option Bool × Option Bool) × Relation

def initialState : State := ((none, none), .equal)

def rememberLeft (state : State) (symbol : Option Bool) : State :=
  ((symbol, state.1.2), state.2)

def refine (relation : Relation) (left right : Bool) : Relation :=
  match relation with
  | .less => .less
  | .greater => .greater
  | .equal => if left = right then .equal else if left then .greater else .less

def rememberRight (state : State) (symbol : Option Bool) : State :=
  let relation := match state.1.1, symbol with
    | none, none => state.2
    | some left, some right => refine state.2 left right
    | some _, none => .greater
    | none, some _ => .less
  ((state.1.1, symbol), relation)

def bothEmpty (state : State) : Bool :=
  state.1.1.isNone && state.1.2.isNone

def isLess (state : State) : Bool := decide (state.2 = .less)

def machine : FinTM2 where
  K := Stack
  k₀ := .left
  k₁ := .output
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := State
  initialState := LocalCompare.initialState
  m _ :=
    TM2.Stmt.pop .left rememberLeft <|
      TM2.Stmt.pop .right rememberRight <|
        TM2.Stmt.branch bothEmpty
          (TM2.Stmt.push .output isLess <|
            TM2.Stmt.load (fun _ => LocalCompare.initialState) TM2.Stmt.halt)
          (TM2.Stmt.goto (fun _ => ()))

def cfg (label : Option Unit) (state : State)
    (left right output : List Bool) : machine.Cfg where
  l := label
  var := state
  stk
    | .left => left
    | .right => right
    | .output => output

@[simp] theorem step_pair (oldLeft oldRight : Option Bool) (relation : Relation)
    (leftBit rightBit : Bool) (left right output : List Bool) :
    machine.step (cfg (some ()) ((oldLeft, oldRight), relation)
      (leftBit :: left) (rightBit :: right) output) =
      some (cfg (some ()) ((some leftBit, some rightBit),
        refine relation leftBit rightBit) left right output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_leftOnly (oldLeft oldRight : Option Bool) (relation : Relation)
    (leftBit : Bool) (left output : List Bool) :
    machine.step (cfg (some ()) ((oldLeft, oldRight), relation)
      (leftBit :: left) [] output) =
      some (cfg (some ()) ((some leftBit, none), .greater) left [] output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_rightOnly (oldLeft oldRight : Option Bool) (relation : Relation)
    (rightBit : Bool) (right output : List Bool) :
    machine.step (cfg (some ()) ((oldLeft, oldRight), relation)
      [] (rightBit :: right) output) =
      some (cfg (some ()) ((none, some rightBit), .less) [] right output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_empty (oldLeft oldRight : Option Bool) (relation : Relation)
    (output : List Bool) :
    machine.step (cfg (some ()) ((oldLeft, oldRight), relation) [] [] output) =
      some (cfg none initialState [] [] ((decide (relation = .less)) :: output)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberLeft,
    rememberRight, bothEmpty, isLess, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The comparison implemented by the scanner. Equal-width words are read
most-significant bit first; unequal widths are ordered by width. -/
def resultFrom : Relation → List Bool → List Bool → Relation
  | relation, [], [] => relation
  | _, _ :: left, [] => resultFrom .greater left []
  | _, [], _ :: right => resultFrom .less [] right
  | relation, leftBit :: left, rightBit :: right =>
      resultFrom (refine relation leftBit rightBit) left right
/-- Exact execution of the arbitrary-width binary comparator. -/
def compareFrom (oldLeft oldRight : Option Bool) (relation : Relation)
    (left right output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some ()) ((oldLeft, oldRight), relation) left right output)
      (some (cfg none initialState [] []
        ((decide (resultFrom relation left right = .less)) :: output)))
      (max left.length right.length + 1) :=
  match left, right with
  | [], [] => by
      simpa [resultFrom] using (show EvalsToInTime machine.step
        (cfg (some ()) ((oldLeft, oldRight), relation) [] [] output)
        (some (cfg none initialState [] []
          ((decide (relation = .less)) :: output))) 1 from
        { steps := 1
          evals_in_steps := step_empty oldLeft oldRight relation output
          steps_le_m := le_rfl })
  | leftBit :: left, [] => by
      have hStep : EvalsToInTime machine.step
          (cfg (some ()) ((oldLeft, oldRight), relation) (leftBit :: left) [] output)
          (some (cfg (some ()) ((some leftBit, none), .greater) left [] output)) 1 :=
        { steps := 1
          evals_in_steps := step_leftOnly oldLeft oldRight relation leftBit left output
          steps_le_m := le_rfl }
      have hRest := compareFrom (some leftBit) none .greater left [] output
      have h := EvalsToInTime.trans machine.step 1 (max left.length 0 + 1)
        _ _ _ hStep hRest
      convert h using 1 <;> simp [resultFrom]
  | [], rightBit :: right => by
      have hStep : EvalsToInTime machine.step
          (cfg (some ()) ((oldLeft, oldRight), relation) [] (rightBit :: right) output)
          (some (cfg (some ()) ((none, some rightBit), .less) [] right output)) 1 :=
        { steps := 1
          evals_in_steps := step_rightOnly oldLeft oldRight relation rightBit right output
          steps_le_m := le_rfl }
      have hRest := compareFrom none (some rightBit) .less [] right output
      have h := EvalsToInTime.trans machine.step 1 (max 0 right.length + 1)
        _ _ _ hStep hRest
      convert h using 1 <;> simp [resultFrom]
  | leftBit :: left, rightBit :: right => by
      have hStep : EvalsToInTime machine.step
          (cfg (some ()) ((oldLeft, oldRight), relation)
            (leftBit :: left) (rightBit :: right) output)
          (some (cfg (some ()) ((some leftBit, some rightBit),
            refine relation leftBit rightBit) left right output)) 1 :=
        { steps := 1
          evals_in_steps := step_pair oldLeft oldRight relation leftBit rightBit left right output
          steps_le_m := le_rfl }
      have hRest := compareFrom (some leftBit) (some rightBit)
        (refine relation leftBit rightBit) left right output
      have h := EvalsToInTime.trans machine.step 1 (max left.length right.length + 1)
        _ _ _ hStep hRest
      convert h using 1 <;> simp [resultFrom]
termination_by left.length + right.length

/-- Compare two complete most-significant-bit-first binary payloads. -/
def compare (left right output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some ()) initialState left right output)
      (some (cfg none initialState [] []
        ((decide (resultFrom .equal left right = .less)) :: output)))
      (max left.length right.length + 1) := by
  simpa [initialState] using compareFrom none none .equal left right output

end RV.Extensions.UniformTC0.Model.Timed.LocalCompare
