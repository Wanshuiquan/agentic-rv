module

public import Extensions.UniformTC0.Routes.Machines.WordPairRun
public import Extensions.UniformTC0.Routes.Machines.WordLinearWitness

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines
open Embedding

local instance (A : BoolMachine) : Fintype A.K := A.kFin
local instance (A : BoolMachine) : Fintype A.Λ := A.ΛFin
local instance (A : BoolMachine) : Fintype A.σ := A.σFin

abbrev wordPairProgram (A B : BoolMachine) : BoolMachine where
  K := RoutedReplay.Stack A B
  k₀ := RoutedReplay.left A.k₀
  k₁ := RoutedReplay.output
  Λ := WordPair.Label A B
  main := WordPair.scan
  σ := WordPair.State A B
  initialState := WordPair.initialState A B
  m := (WordPair.machine A B).m

namespace WordLinearWitness

/-- Run two transducers on one input and concatenate their word encodings.
The machine copies the input itself and charges every output-draining step. -/
def fork {X Y Z : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {iz : Z → List Bool} {f : X → Y} {g : X → Z}
    (A : WordLinearWitness ix iy f) (B : WordLinearWitness ix iz g) :
    WordLinearWitness ix (fun yz : Y × Z => iy yz.1 ++ iz yz.2)
      (fun x => (f x, g x)) where
  program := wordPairProgram A.program B.program
  coefficient := A.coefficient + B.coefficient + 2*A.outputCoefficient +
    2*B.outputCoefficient + 8
  coefficient_pos := by omega
  outputCoefficient := A.outputCoefficient + B.outputCoefficient
  output_length x := by
    have ha := A.output_length x
    have hb := B.output_length x
    simp only [List.length_append]
    nlinarith
  run x := by
    have hr := WordPair.run A.program B.program (ix x) (iy (f x)) (iz (g x))
      (A.coefficient*((ix x).length+1)) (B.coefficient*((ix x).length+1))
      (A.run x) (B.run x)
    have ha := A.output_length x
    have hb := B.output_length x
    refine {hr with steps_le_m := le_trans hr.steps_le_m ?_}
    nlinarith

end WordLinearWitness
end RV.Extensions.UniformTC0.Routes.Machines
