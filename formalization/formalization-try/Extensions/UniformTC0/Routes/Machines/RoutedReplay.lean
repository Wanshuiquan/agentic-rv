module

public import Extensions.UniformTC0.Routes.Machines.Replay
public import Extensions.UniformTC0.Routes.Machines.Embedding

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.RoutedReplay
open Embedding

local instance (A : BoolMachine) : Fintype A.K := A.kFin

abbrev Stack (A B : BoolMachine) := Fin 3 ⊕ (A.K ⊕ B.K)
def work {A B : BoolMachine} : Stack A B := .inl 0
def markers {A B : BoolMachine} : Stack A B := .inl 1
def output {A B : BoolMachine} : Stack A B := .inl 2
def left {A B : BoolMachine} (k : A.K) : Stack A B := .inr (.inl k)
def right {A B : BoolMachine} (k : B.K) : Stack A B := .inr (.inr k)

/-- Replay wired directly to the two component input stacks. -/
def machine (A B : BoolMachine) : FinTM2 where
  K := Stack A B
  k₀ := left A.k₀
  k₁ := output
  Γ _ := Bool
  Λ := Replay.Label
  main := .scan
  σ := Replay.State
  initialState := Replay.initialState
  m
    | .scan =>
        .pop (left A.k₀) Replay.remember <|
          .branch Replay.State.empty
            (.goto (fun _ => .restore))
            (.push work Replay.rememberedBit (.goto (fun _ => .scan)))
    | .restore =>
        .pop work Replay.remember <|
          .branch Replay.State.empty
            (.goto (fun _ => .done))
            (.push (left A.k₀) Replay.rememberedBit <|
              .push (right B.k₀) Replay.rememberedBit <|
                .goto (fun _ => .restore))
    | .done => .halt

/-- A configuration exposing component stacks explicitly. -/
def cfg (A B : BoolMachine) (label : Option Replay.Label) (state : Replay.State)
    (workData markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) : (machine A B).Cfg where
  l := label
  var := state
  stk
    | .inl 0 => workData
    | .inl 1 => markersData
    | .inl 2 => outputData
    | .inl ⟨n + 3, h⟩ => by omega
    | .inr (.inl k) => leftData k
    | .inr (.inr k) => rightData k

@[simp] theorem step_scan_cons (A B : BoolMachine) (state : Replay.State)
    (bit : Bool) (input restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some .scan) state restWork markersData outputData
        (Function.update leftData A.k₀ (bit :: input)) rightData) =
    some (cfg A B (some .scan) (Replay.remember state (some bit))
      (bit :: restWork) markersData outputData
      (Function.update leftData A.k₀ input) rightData) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, left, work,
    Replay.remember, Replay.rememberedBit, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [Function.update, h]
    · simp [Function.update]

@[simp] theorem step_scan_nil (A B : BoolMachine) (state : Replay.State)
    (restWork markersData outputData : List Bool)
    (leftData : A.K → List Bool) (rightData : B.K → List Bool) :
    (machine A B).step
      (cfg A B (some .scan) state restWork markersData outputData
        (Function.update leftData A.k₀ []) rightData) =
    some (cfg A B (some .restore) (Replay.remember state none)
      restWork markersData outputData (Function.update leftData A.k₀ []) rightData) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, left,
    Replay.remember, Function.update]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₀ <;> simp [Function.update, h]
    · simp [Function.update]

end RV.Extensions.UniformTC0.Routes.Machines.RoutedReplay
