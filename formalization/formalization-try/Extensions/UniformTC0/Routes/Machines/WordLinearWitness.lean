module

public import Extensions.UniformTC0.Routes.Machines.OutputRelayComplete
public import Extensions.UniformTC0.Routes.Machines.LinearClosure

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines
open Embedding

/-- A numeric/word transducer with both an actual clean run and a linear output
length bound. Its output can be copied into another finite machine's input. -/
structure WordLinearWitness {X Y : Type} (inputEncoding : X → List Bool)
    (outputEncoding : Y → List Bool) (function : X → Y) where
  program : BoolMachine
  coefficient : Nat
  coefficient_pos : 0 < coefficient
  outputCoefficient : Nat
  output_length : ∀ x, (outputEncoding (function x)).length ≤
    outputCoefficient*((inputEncoding x).length+1)
  run : ∀ x, EvalsToInTime program.finTM2.step
    (initList program.finTM2 (inputEncoding x))
    (some (haltList program.finTM2 (outputEncoding (function x))))
    (coefficient*((inputEncoding x).length+1))

local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

abbrev relayProgram (A B : BoolMachine) : BoolMachine where
  K := RoutedReplay.Stack A B
  k₀ := RoutedReplay.left A.k₀
  k₁ := RoutedReplay.right B.k₁
  Λ := OutputRelay.Label A B
  main := OutputRelay.leftLabel A.main
  σ := OutputRelay.State A B
  initialState := OutputRelay.initialState A B
  m := (OutputRelay.machine A B).m

@[simp] theorem relayProgram_finTM2 (A B : BoolMachine) :
    (relayProgram A B).finTM2 = OutputRelay.machine A B := rfl

namespace WordLinearWitness

def computableInTime {X Y : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {f : X → Y} (W : WordLinearWitness ix iy f) : TM2ComputableInTime ix iy f where
  tm := W.program.finTM2
  inputAlphabet := alphabetEquiv W.program W.program.k₀
  outputAlphabet := alphabetEquiv W.program W.program.k₁
  time length := W.coefficient*(length+1)
  outputsFun x := by
    simp only [TM2OutputsInTime,Option.map_some]
    rw [map_alphabetInvFun,map_alphabetInvFun]
    exact W.run x

/-- Composition charges the entire produced word's copy, including both relay
phase changes. No second input is preloaded and no arbitrary evaluator runs in
one machine instruction. -/
def comp {X Y Z : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {iz : Z → List Bool} {f : X → Y} {g : Y → Z}
    (A : WordLinearWitness ix iy f) (B : WordLinearWitness iy iz g) :
    WordLinearWitness ix iz (g ∘ f) where
  program := relayProgram A.program B.program
  coefficient := A.coefficient+2*A.outputCoefficient+2+
    B.coefficient*(A.outputCoefficient+1)
  coefficient_pos := by omega
  outputCoefficient := B.outputCoefficient*(A.outputCoefficient+1)
  output_length x := by
    have ha := A.output_length x
    have hb := B.output_length (f x)
    have h : (iy (f x)).length+1 ≤ (A.outputCoefficient+1)*((ix x).length+1) := by
      nlinarith
    calc
      (iz ((g ∘ f) x)).length ≤ B.outputCoefficient*((iy (f x)).length+1) := hb
      _ ≤ B.outputCoefficient*((A.outputCoefficient+1)*((ix x).length+1)) :=
        Nat.mul_le_mul_left _ h
      _ = _ := by ring
  run x := by
    have hr := OutputRelay.run A.program B.program (ix x) (iy (f x)) (iz (g (f x)))
      (A.coefficient*((ix x).length+1)) (B.coefficient*((iy (f x)).length+1))
      (A.run x) (B.run (f x))
    have ha := A.output_length x
    have h : (iy (f x)).length+1 ≤ (A.outputCoefficient+1)*((ix x).length+1) := by
      nlinarith
    have hb := Nat.mul_le_mul_left B.coefficient h
    refine {hr with steps_le_m := le_trans hr.steps_le_m ?_}
    nlinarith

def ofBool {X : Type} {ix : X → List Bool} {f : X → Bool}
    (W : BoolLinearWitness ix f) : WordLinearWitness ix Computability.encodeBool f where
  program := W.program
  coefficient := W.coefficient
  coefficient_pos := W.coefficient_pos
  outputCoefficient := 1
  output_length x := by simp [Computability.encodeBool]
  run := W.run

def toBool {X : Type} {ix : X → List Bool} {f : X → Bool}
    (W : WordLinearWitness ix Computability.encodeBool f) : BoolLinearWitness ix f where
  program := W.program
  coefficient := W.coefficient
  coefficient_pos := W.coefficient_pos
  run := W.run

def thenBool {X Y : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {f : X → Y} {g : Y → Bool} (A : WordLinearWitness ix iy f)
    (B : BoolLinearWitness iy g) : BoolLinearWitness ix (g ∘ f) :=
  (A.comp (ofBool B)).toBool

end WordLinearWitness
end RV.Extensions.UniformTC0.Routes.Machines
