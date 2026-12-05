module

public import Extensions.UniformTC0.Routes.Machines.PipelineRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines

open Embedding
open RV.Extensions.UniformTC0.Model

/-- A reusable concrete linear-time witness whose actual finite machine has
Boolean symbols on every stack and reaches the canonical one-bit halt store. -/
structure BoolLinearWitness {X : Type} (encoding : X → List Bool)
    (answer : X → Bool) where
  program : BoolMachine
  coefficient : Nat
  coefficient_pos : 0 < coefficient
  run : ∀ x, EvalsToInTime program.finTM2.step
    (initList program.finTM2 (encoding x))
    (some (haltList program.finTM2 [answer x]))
    (coefficient * ((encoding x).length + 1))


def alphabetEquiv (A : BoolMachine) (k : A.K) : A.finTM2.Γ k ≃ Bool where
  toFun bit := bit
  invFun bit := bit
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem alphabetEquiv_invFun (A : BoolMachine) (k : A.K) (bit : Bool) :
    (alphabetEquiv A k).invFun bit = bit := rfl

@[simp] theorem map_alphabetInvFun (A : BoolMachine) (k : A.K) (bits : List Bool) :
    List.map (alphabetEquiv A k).invFun bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.map, alphabetEquiv_invFun, ih]

namespace BoolLinearWitness

/-- Package the concrete canonical-run witness in Mathlib's timed-computability
interface without changing its machine or its time bound. -/
def computableInTime {X : Type} {encoding : X → List Bool} {answer : X → Bool}
    (W : BoolLinearWitness encoding answer) :
    TM2ComputableInTime encoding Computability.encodeBool answer where
  tm := W.program.finTM2
  inputAlphabet := alphabetEquiv W.program W.program.k₀
  outputAlphabet := alphabetEquiv W.program W.program.k₁
  time length := W.coefficient * (length + 1)
  outputsFun x := by
    simp only [TM2OutputsInTime, Computability.encodeBool, Option.map_some]
    rw [map_alphabetInvFun, map_alphabetInvFun]
    exact W.run x

/-- Every concrete Boolean linear witness entails the model's linear-query
predicate with its original coefficient. -/
theorem computableInLinearQueryTime {X : Type} {encoding : X → List Bool}
    {answer : X → Bool} (W : BoolLinearWitness encoding answer) :
    ComputableInLinearQueryTime encoding answer := by
  refine ⟨W.computableInTime, W.coefficient, W.coefficient_pos, ?_⟩
  intro length
  rfl

end BoolLinearWitness

local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

/-- The integrated pipeline exposed again as a Boolean program, allowing
Boolean closure to be iterated. -/
abbrev pipelineProgram (A B : BoolMachine) (combine : Bool → Bool → Bool) :
    BoolMachine where
  K := RoutedReplay.Stack A B
  k₀ := RoutedReplay.left A.k₀
  k₁ := RoutedReplay.output
  Λ := Pipeline.Label A B
  main := Pipeline.scan
  σ := Pipeline.State A B
  initialState := Pipeline.initialState A B
  m := (Pipeline.machine A B combine).m

@[simp] theorem pipelineProgram_finTM2 (A B : BoolMachine)
    (combine : Bool → Bool → Bool) :
    (pipelineProgram A B combine).finTM2 = Pipeline.machine A B combine := rfl


namespace BoolLinearWitness

/-- Actual closure under any fixed binary Boolean operation. The returned
witness is again a `BoolMachine`, so this construction can be iterated. -/
def combine {X : Type} {encoding : X → List Bool} {left right : X → Bool}
    (L : BoolLinearWitness encoding left) (R : BoolLinearWitness encoding right)
    (op : Bool → Bool → Bool) :
    BoolLinearWitness encoding (fun x => op (left x) (right x)) where
  program := pipelineProgram L.program R.program op
  coefficient := L.coefficient + R.coefficient + 6
  coefficient_pos := by omega
  run x := by
    let length := (encoding x).length
    have hrun := Pipeline.run L.program R.program op (encoding x) (left x) (right x)
      (L.coefficient * (length + 1)) (R.coefficient * (length + 1)) (L.run x) (R.run x)
    have hw : EvalsToInTime (Pipeline.machine L.program R.program op).step
        (initList (Pipeline.machine L.program R.program op) (encoding x))
        (some (haltList (Pipeline.machine L.program R.program op)
          [op (left x) (right x)]))
        ((L.coefficient + R.coefficient + 6) * ((encoding x).length + 1)) :=
      { hrun with
        steps_le_m := by
          apply le_trans hrun.steps_le_m
          dsimp [length]
          simp only [Nat.add_mul, Nat.mul_add]
          omega }
    simpa only [pipelineProgram_finTM2] using hw

/-- Model-level linear-query closure, retaining the concrete pipeline witness
internally rather than replacing either computation by an oracle. -/
theorem combineComputableInLinearQueryTime {X : Type}
    {encoding : X → List Bool} {left right : X → Bool}
    (L : BoolLinearWitness encoding left) (R : BoolLinearWitness encoding right)
    (op : Bool → Bool → Bool) :
    ComputableInLinearQueryTime encoding (fun x => op (left x) (right x)) :=
  (L.combine R op).computableInLinearQueryTime

end BoolLinearWitness

end RV.Extensions.UniformTC0.Routes.Machines
