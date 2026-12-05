module

public import Extensions.UniformTC0.Routes.Formula.DescriptorEdgeMachine
public import Extensions.UniformTC0.Routes.Machines.NormalizedQueryTable

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open Machines Machines.NumericExpression Model
noncomputable section
variable {S : Type} {m : Nat}

def initialQuery (root : Nat → S) (q : LocalCases.Triple) : Query S :=
  ⟨root q.1,q.2.1,q.2.2⟩

def normalizedGate (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (NormalizedQueryGuard.encoding σ n) Computability.encodeNat
      (fun q => q.2.1) :=
  (tripleEnvironment.compile (.field 1)).reindex
    (NormalizedQueryGuard.encoding σ n) (fun q => (Layout.width σ n q.1,q.2.1,q.2.2))
    (by intro q; rfl)

def normalizedParameter (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (NormalizedQueryGuard.encoding σ n) Computability.encodeNat
      (fun q => q.2.2) :=
  (tripleEnvironment.compile (.field 2)).reindex
    (NormalizedQueryGuard.encoding σ n) (fun q => (Layout.width σ n q.1,q.2.1,q.2.2))
    (by intro q; rfl)

def initialWitness (D : Descriptor S m) (σ : Vocabulary) (n : Nat) (root : Nat → S)
    (R : WordLinearWitness (NormalizedQueryGuard.encoding σ n) (nodeEncoding D.fields)
      (fun q => root q.1)) :
    WordLinearWitness (NormalizedQueryGuard.encoding σ n) (encoding D) (initialQuery root) :=
  assemble D R (normalizedGate σ n) (normalizedParameter σ n)

def gateRange (D : Descriptor S m) (root : Nat → S) (depth : Nat)
    (q : LocalCases.Triple) : Bool :=
  decide (q.2.1 < block D depth (root q.1))

def parameterRange (D : Descriptor S m) (root : Nat → S) (depth : Nat)
    (q : LocalCases.Triple) : Bool :=
  decide (q.2.2 < block D depth (root q.1))

def descriptorAnswers (D : Descriptor S m) (root : Nat → S) (depth : Nat) :
    NormalizedQueryTable.Answers where
  gateExists := gateRange D root depth
  isOutput q := gateRange D root depth q &&
    decide (q.2.1 = outputAddress D depth (root q.1))
  isInput q := gateRange D root depth q && kindValue D .input depth (initialQuery root q)
  isConstFalse q := gateRange D root depth q && kindValue D (.constant false) depth (initialQuery root q)
  isConstTrue q := gateRange D root depth q && kindValue D (.constant true) depth (initialQuery root q)
  isNeg q := gateRange D root depth q && kindValue D .negation depth (initialQuery root q)
  isThreshold q := gateRange D root depth q && kindValue D .threshold depth (initialQuery root q)
  edge q := gateRange D root depth q &&
    (parameterRange D root depth q && edgeValue D depth (initialQuery root q))

/-- The complete eight-case local table, built from descriptor machines and
an actual root-construction machine. Bounds, padding, gate tags and edge
queries all consume the original normalized query serialization. -/
def descriptorWitnesses (D : Descriptor S m) (σ : Vocabulary) (n : Nat)
    (root : Nat → S)
    (R : WordLinearWitness (NormalizedQueryGuard.encoding σ n) (nodeEncoding D.fields)
      (fun q => root q.1)) (depth : Nat) :
    NormalizedQueryTable.Witnesses σ n (descriptorAnswers D root depth) := by
  let I := initialWitness D σ n root R
  let B := R.comp (D.powerMachine (depth+1))
  let G : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) (gateRange D root depth) :=
    NumericAdapter.less (normalizedGate σ n) B
  let P : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) (parameterRange D root depth) :=
    NumericAdapter.less (normalizedParameter σ n) B
  exact {
    gateExists := G
    isOutput := G.combine (I.thenBool (outputTestWitness D depth)) (· && ·)
    isInput := G.combine (I.thenBool (kindWitness D .input depth)) (· && ·)
    isConstFalse := G.combine (I.thenBool (kindWitness D (.constant false) depth)) (· && ·)
    isConstTrue := G.combine (I.thenBool (kindWitness D (.constant true) depth)) (· && ·)
    isNeg := G.combine (I.thenBool (kindWitness D .negation depth)) (· && ·)
    isThreshold := G.combine (I.thenBool (kindWitness D .threshold depth)) (· && ·)
    edge := G.combine (P.combine (I.thenBool (edgeWitness D depth)) (· && ·)) (· && ·) }

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
