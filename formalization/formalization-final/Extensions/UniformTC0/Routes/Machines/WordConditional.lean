module

public import Extensions.UniformTC0.Routes.Machines.WordGuardWitness
public import Extensions.UniformTC0.Routes.Machines.WordIdentityRun

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.WordLinearWitness

/-- Compute the condition on the original input, preserve that same input,
then execute a finite header-selected branch. All three stages are charged. -/
def ite {X Y : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {condition : X → Bool} {f g : X → Y}
    (C : BoolLinearWitness ix condition)
    (A : WordLinearWitness ix iy f) (B : WordLinearWitness ix iy g) :
    WordLinearWitness ix iy (fun x => if condition x then f x else g x) :=
  ((ofBool C).fork (WordIdentity.witness ix)).comp (WordGuard.choose A B)

/-- Semantic transport along an identical serialized input does not execute
`select`: the already proved machine consumes exactly the same bit word. -/
def reindex {X Y Z : Type} {iy : Y → List Bool} {iz : Z → List Bool}
    {f : Y → Z} (W : WordLinearWitness iy iz f)
    (ix : X → List Bool) (select : X → Y)
    (h : ∀ x, ix x = iy (select x)) : WordLinearWitness ix iz (f ∘ select) where
  program := W.program
  coefficient := W.coefficient
  coefficient_pos := W.coefficient_pos
  outputCoefficient := W.outputCoefficient
  output_length x := by simpa only [h x, Function.comp_apply] using W.output_length (select x)
  run x := by simpa only [h x, Function.comp_apply] using W.run (select x)

/-- Change the semantic output description only when its encoded word agrees. -/
def outputCongr {X Y Z : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {f : X → Y} (W : WordLinearWitness ix iy f) (iz : Z → List Bool) (g : X → Z)
    (h : ∀ x, iy (f x) = iz (g x)) : WordLinearWitness ix iz g where
  program := W.program
  coefficient := W.coefficient
  coefficient_pos := W.coefficient_pos
  outputCoefficient := W.outputCoefficient
  output_length x := by simpa only [h x] using W.output_length x
  run x := by simpa only [h x] using W.run x

end RV.Extensions.UniformTC0.Routes.Machines.WordLinearWitness
