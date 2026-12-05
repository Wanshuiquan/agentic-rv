module

public import Extensions.UniformTC0.Routes.Arithmetic.ComparisonCompletion
public import Extensions.UniformTC0.Routes.Machines.PresburgerPredicates

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
open Model Machines.PresburgerPredicates
open Totalization

local infixr:35 " ∧ᵖ " => Predicate.conj
local infixr:30 " ∨ᵖ " => Predicate.disj
local prefix:40 " ¬ᵖ " => Predicate.neg

/-- Equality and strict order on a fixed integer affine form in `(n,g,h)`. -/
abbrev E := Predicate.eq
abbrev L := Predicate.lt

def evenLength : Predicate := .rem 2 1 0 0 0 (by decide)
def zeroGate : Predicate := E 0 1 0 0

/-- Entire comparator local table. Multiplication by a numeral is fixed
coefficient arithmetic. All seven queries and both constant values are covered;
odd input lengths describe the actual rejecting one-gate circuit. -/
def table : Table where
  gateExists := (evenLength ∧ᵖ L (-4) 1 0 1) ∨ᵖ (¬ᵖ evenLength ∧ᵖ zeroGate)
  isOutput := (evenLength ∧ᵖ E (-4) 1 0 0) ∨ᵖ (¬ᵖ evenLength ∧ᵖ zeroGate)
  isInput := evenLength ∧ᵖ L (-1) 1 0 0 ∧ᵖ E 0 1 (-1) 0
  isConstFalse := ¬ᵖ evenLength ∧ᵖ zeroGate
  isConstTrue := E 0 0 0 1
  isNeg := evenLength ∧ᵖ ¬ᵖ L (-1) 1 0 0 ∧ᵖ L (-2) 1 0 0
  isThreshold := evenLength ∧ᵖ
    ((¬ᵖ L (-2) 1 0 0 ∧ᵖ L (-3) 1 0 0 ∧ᵖ E 0 0 1 2) ∨ᵖ
     (¬ᵖ L (-3) 1 0 0 ∧ᵖ L (-7) 2 0 0 ∧ᵖ E 0 0 1 1) ∨ᵖ
     (¬ᵖ L (-7) 2 0 0 ∧ᵖ L (-4) 1 0 0 ∧ᵖ E (-4) 1 1 1) ∨ᵖ
     (E (-4) 1 0 0 ∧ᵖ E 0 0 1 1))
  edge := evenLength ∧ᵖ
    ((¬ᵖ L (-1) 1 0 0 ∧ᵖ L (-2) 1 0 0 ∧ᵖ E (-1) 1 (-1) 0) ∨ᵖ
     (¬ᵖ L (-2) 1 0 0 ∧ᵖ L (-5) 2 0 0 ∧ᵖ
       (E (-1) 1 (-1) 0 ∨ᵖ E (-1) 2 (-2) 0)) ∨ᵖ
     (¬ᵖ L (-5) 2 0 0 ∧ᵖ L (-3) 1 0 0 ∧ᵖ
       (E (-5) 2 (-2) 0 ∨ᵖ E (-2) 1 (-1) 0)) ∨ᵖ
     (¬ᵖ L (-3) 1 0 0 ∧ᵖ L (-7) 2 0 0 ∧ᵖ
       (E (-1) 1 (-1) 0 ∨ᵖ E (-1) 2 (-2) 0)) ∨ᵖ
     (¬ᵖ L (-7) 2 0 0 ∧ᵖ L (-4) 1 0 0 ∧ᵖ
       (E (-5) 2 (-2) 0 ∨ᵖ E (-3) 1 (-1) 0 ∨ᵖ
         (¬ᵖ L (-3) 0 1 0 ∧ᵖ L (-7) 0 2 0 ∧ᵖ L (-1) 2 (-2) 0))) ∨ᵖ
     (E (-4) 1 0 0 ∧ᵖ ¬ᵖ L (-7) 0 2 0 ∧ᵖ L (-4) 0 1 0))

/-- The validity test is a real finite residue scan. -/
@[simp] theorem evenLength_eval (n g h : Nat) :
    evenLength.eval (n,g,h) = decide (n%2=0) := by
  simp [evenLength,Predicate.eval]

/-- This explicit table already has a serialized finite machine, independent
of the semantic identification with the comparator proved below. -/
noncomputable def localMachine :
    Machines.BoolLinearWitness LocalQuery.encode table.answers.answer := table.witness

end RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
