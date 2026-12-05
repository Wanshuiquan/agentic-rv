module

public import Extensions.UniformTC0.Routes.Machines.FlexibleQueryComplete
public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery
open TripleScanner

/-- Specialize the verified parser/continuation to the actual numeric query
encoding. No payload stacks are supplied by the specification. -/
def numericWitness (A : Automaton) (scan : Scan A)
    (answer : List Bool × List Bool × List Bool → Bool) (c : Nat)
    (scanRun : ∀ left middle right,
      EvalsToInTime (machine A scan).step
        (scanCfg A scan (some .scan) A.initial left middle right [])
        (some (scanCfg A scan none A.initial [] [] [] [answer (left,middle,right)]))
        (c * (left.length + middle.length + right.length + 1))) :
    BoolLinearWitness NumericQueries.encoding
      (fun q => answer (Computability.encodeNat q.1,
        Computability.encodeNat q.2.1, Computability.encodeNat q.2.2)) where
  program := program A scan
  coefficient := c + 3
  coefficient_pos := by omega
  run q := (linearWitness A scan answer c scanRun).run
    (Computability.encodeNat q.1, Computability.encodeNat q.2.1,
      Computability.encodeNat q.2.2)

end RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery
