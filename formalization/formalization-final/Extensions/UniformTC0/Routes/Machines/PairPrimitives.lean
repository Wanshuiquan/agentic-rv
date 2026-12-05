module

public import Extensions.UniformTC0.Routes.Machines.AffineQueries
public import Extensions.UniformTC0.Routes.Machines.ModuloQueries
public import Extensions.UniformTC0.Routes.Machines.LocalCasesWitness

@[expose] public section

open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.PairPrimitives
open TripleScanner

/-- A serialized two-field numeric instance of a synchronized finite scanner.
The absent third field is the empty little-endian word, hence natural zero. -/
def numericWitness (A : Automaton) :
    BoolLinearWitness LocalCases.pairEncoding
      (fun q => A.accept (result A A.initial (Computability.encodeNat q.1)
        (Computability.encodeNat q.2) [])) where
  program := TripleQuery.program A
  coefficient := 4
  coefficient_pos := by decide
  run q := (TripleQuery.linearPairWitness A).run
    (Computability.encodeNat q.1, Computability.encodeNat q.2)

noncomputable section

def eqWitness (a b t : Int) : BoolLinearWitness LocalCases.pairEncoding
    (fun q => decide (a * (q.1 : Int) + b * (q.2 : Int) = t)) :=
  (numericWitness (AffineScanner.eqAutomaton a b 0 t)).congr (by
    intro q
    apply Bool.eq_iff_iff.mpr
    simpa only [NumericQueries.value_encodeNat, AdditionScanner.value,
      Int.natCast_zero, mul_zero, add_zero, decide_eq_true_eq] using
      AffineScanner.eq_initial_correct a b 0 t
        (Computability.encodeNat q.1) (Computability.encodeNat q.2) [])

def ltWitness (a b t : Int) : BoolLinearWitness LocalCases.pairEncoding
    (fun q => decide (a * (q.1 : Int) + b * (q.2 : Int) < t)) :=
  (numericWitness (AffineScanner.ltAutomaton a b 0 t)).congr (by
    intro q
    apply Bool.eq_iff_iff.mpr
    simpa only [NumericQueries.value_encodeNat, AdditionScanner.value,
      Int.natCast_zero, mul_zero, add_zero, decide_eq_true_eq] using
      AffineScanner.lt_initial_correct a b 0 t
        (Computability.encodeNat q.1) (Computability.encodeNat q.2) [])

end
end RV.Extensions.UniformTC0.Routes.Machines.PairPrimitives
