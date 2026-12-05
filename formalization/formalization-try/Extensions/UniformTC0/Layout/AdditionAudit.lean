module

public import Extensions.UniformTC0.Layout.AdditionEvaluation

@[expose] public section

namespace RV.Extensions.UniformTC0.Layout.AdditionSpec

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

/-- Exact type audit for the complete vector semantics of the actual indexed adder. -/
example (a b : Nat) (input : Fin (a+b) → Bool) :
    RV.Extensions.Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) =>
          (circuitAt a b j).evaluation input (circuitAt a b j).output) =
      RV.Extensions.Structured.Arithmetic.binaryValue
          (fun j : Fin a => input (j.castAdd b)) +
        RV.Extensions.Structured.Arithmetic.binaryValue
          (fun j : Fin b => input (j.natAdd a)) :=
  allOutputs_binaryValue a b input

/-- Exact type audit for constant depth at every selected output column. -/
example (a b : Nat) (j : Fin (columns a b)) :
    (circuitAt a b j).DepthAtMost 15 :=
  circuitAt_depthAtMost a b j

/-- Exact type audit for the explicit quadratic padded gate-name bound. -/
example (a b : Nat) :
    gateCount a b ≤ 256 * (a + b + 1) ^ 2 :=
  gateCount_le_quadratic a b

#print axioms allOutputs_binaryValue
#print axioms circuitAt_depthAtMost
#print axioms gateCount_le_quadratic

end RV.Extensions.UniformTC0.Layout.AdditionSpec
