module

public import Extensions.UniformTC0.Routes.Machines.Embedding

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.OutputController

inductive Stack where | left | right | output
deriving DecidableEq
instance : Fintype Stack := Fintype.ofList [.left, .right, .output]
  (by intro k; cases k <;> simp)

inductive Label where | readLeft | readRight | emit | done
deriving DecidableEq
instance : Fintype Label := Fintype.ofList [.readLeft, .readRight, .emit, .done]
  (by intro l; cases l <;> simp)

structure State where
  left : Option Bool := none
  right : Option Bool := none
deriving DecidableEq, Fintype

def initialState : State := {}
def saveLeft (s : State) (x : Option Bool) := { s with left := x }
def saveRight (s : State) (x : Option Bool) := { s with right := x }
def answer (combine : Bool → Bool → Bool) (s : State) : Bool :=
  combine (s.left.getD false) (s.right.getD false)

/-- A genuine finite controller for a fixed Boolean operation. -/
def machine (combine : Bool → Bool → Bool) : FinTM2 where
  K := Stack
  k₀ := .left
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .readLeft
  σ := State
  initialState := initialState
  m
    | .readLeft => .pop .left saveLeft (.goto (fun _ => .readRight))
    | .readRight => .pop .right saveRight (.goto (fun _ => .emit))
    | .emit => .push .output (answer combine)
        (.load (fun _ => initialState) (.goto (fun _ => .done)))
    | .done => .halt

def cfg (combine : Bool → Bool → Bool) (label : Option Label) (state : State)
    (left right output : List Bool) : (machine combine).Cfg where
  l := label
  var := state
  stk
    | .left => left
    | .right => right
    | .output => output

end RV.Extensions.UniformTC0.Routes.Machines.OutputController
