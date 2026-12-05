module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceCompletion
public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaQueries

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
open Model Machines.PresburgerPredicates
open CongruenceReplicaPredicates PowerWeightPredicates

local infixr:35 " ∧ᵖ " => Predicate.conj
local infixr:30 " ∨ᵖ " => Predicate.disj
local prefix:40 " ¬ᵖ " => Predicate.neg
abbrev E := Predicate.eq
abbrev L := Predicate.lt

def baseScale (m : Nat) : Nat := m+1
def outputScale (m : Nat) : Nat := baseScale m+4*(m-1)
def inValues (m : Nat) : Predicate :=
  (¬ᵖ L (-(baseScale m : Int)) 1 0 0) ∧ᵖ L (-(outputScale m : Int)) 1 0 4

def gateResidue (m offset : Nat) : Predicate :=
  (Predicate.differenceResidue 4 (by decide) (baseScale m) offset).swapLast

noncomputable def replicaInput (m : Nat) (hm : 0 < m) : Predicate :=
  L (-1) 0 1 0 ∧ᵖ Predicate.anyFin m (fun copy =>
    E (-1) 1 (-(m : Int)) copy ∧ᵖ weightPredicate m hm copy)

/-- A complete finite Presburger table for the concrete fixed-modulus family.
The period is compiled once for the formula-fixed modulus. -/
noncomputable def table (m residue : Nat) (hm : 0 < m) : Table where
  gateExists := L (-(outputScale m : Int)) 1 0 5
  isOutput := E (-(outputScale m : Int)) 1 0 4
  isInput := L (-1) 1 0 0 ∧ᵖ E 0 1 (-1) 0
  isConstFalse := E 0 0 0 1
  isConstTrue := E 0 0 0 1
  isNeg := inValues m ∧ᵖ gateResidue m 2
  isThreshold :=
    (((¬ᵖ L (-1) 1 0 0) ∧ᵖ L (-(baseScale m : Int)) 1 0 0) ∨ᵖ
       E (-(outputScale m : Int)) 1 0 4) ∧ᵖ E 0 0 1 1
    ∨ᵖ inValues m ∧ᵖ
      (E (-(baseScale m : Int)) 1 (-4) 0 ∨ᵖ
       E (-(baseScale m : Int)) 1 (-4) (-3) ∨ᵖ
       (gateResidue m 3 ∧ᵖ E 0 0 1 2))
  edge := replicaInput m hm
    ∨ᵖ (inValues m ∧ᵖ (gateResidue m 0 ∨ᵖ gateResidue m 1) ∧ᵖ
      usedReplicaPredicate m hm)
    ∨ᵖ (inValues m ∧ᵖ gateResidue m 2 ∧ᵖ E 0 1 (-1) 1)
    ∨ᵖ (inValues m ∧ᵖ gateResidue m 3 ∧ᵖ
      (E 0 1 (-1) 3 ∨ᵖ E 0 1 (-1) 1))
    ∨ᵖ (E (-(outputScale m : Int)) 1 0 4 ∧ᵖ
      (inValues m).swapLast ∧ᵖ
      Predicate.differenceResidue (4*m) (by omega) (baseScale m)
        (4*(residue%m)+3))

noncomputable def localMachine (m residue : Nat) (hm : 0 < m) :
    Machines.BoolLinearWitness LocalQuery.encode (table m residue hm).answers.answer :=
  (table m residue hm).witness

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
