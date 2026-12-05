module

public import Extensions.Targets

@[expose] public section

/-!
# Indexed threshold circuits

`ThresholdCircuit` in `Extensions.Targets` is a tree.  Uniformity is normally
stated through local queries about numbered gates, so this file supplies a
separate, finite DAG model.  Edges point from a gate to one of its children;
the strict decrease condition gives a topological numbering.
-/

namespace RV.Extensions.UniformTC0.Model

/-- Gate labels for unweighted threshold circuits.  The fan-in is represented
by the edge relation of `IndexedCircuit`. -/
inductive GateKind (n : Nat) where
  | input (index : Fin n)
  | const (value : Bool)
  | neg
  | threshold (cutoff : Nat)
deriving DecidableEq

/-- A finite, topologically numbered threshold DAG. -/
structure IndexedCircuit (n : Nat) where
  gateCount : Nat
  kind : Fin gateCount → GateKind n
  edge : Fin gateCount → Fin gateCount → Bool
  output : Fin gateCount
  edge_lt : ∀ {parent child}, edge parent child = true → child.val < parent.val

namespace IndexedCircuit

variable {n : Nat} (C : IndexedCircuit n)

/-- Number of true children of a gate under a proposed valuation. -/
def trueFanIn (valuation : Fin C.gateCount → Bool) (gate : Fin C.gateCount) : Nat :=
  ∑ child : Fin C.gateCount,
    if C.edge gate child && valuation child then 1 else 0

/-- Local gate equations.  A negation gate is well formed only when it has one
child; under that condition, `trueFanIn = 0` is Boolean negation. -/
def GateEquation (input : Fin n → Bool)
    (valuation : Fin C.gateCount → Bool) (gate : Fin C.gateCount) : Prop :=
  valuation gate = match C.kind gate with
    | .input index => input index
    | .const value => value
    | .neg => decide (C.trueFanIn valuation gate = 0)
    | .threshold cutoff => decide (cutoff ≤ C.trueFanIn valuation gate)

/-- Structural conditions not implied by topological numbering. -/
def WellFormed : Prop :=
  (∀ gate index, C.kind gate = .input index →
      ∀ child, C.edge gate child = false) ∧
  (∀ gate value, C.kind gate = .const value →
      ∀ child, C.edge gate child = false) ∧
  (∀ gate, C.kind gate = .neg →
      ∃! child, C.edge gate child = true) ∧
  (∀ gate cutoff, C.kind gate = .threshold cutoff →
      cutoff ≤ C.gateCount + 1)

def IsEvaluation (input : Fin n → Bool)
    (valuation : Fin C.gateCount → Bool) : Prop :=
  ∀ gate, C.GateEquation input valuation gate

/-- Acceptance is stated through a satisfying valuation of all gate equations.
Topological numbering makes this valuation unique; existence and uniqueness
are deliberately separate proof obligations rather than hidden in the model. -/
def Accepts (input : Fin n → Bool) : Prop :=
  ∃ valuation, C.IsEvaluation input valuation ∧ valuation C.output = true

/-- An edge path of exactly the given length. -/
inductive EdgePath : Nat → Fin C.gateCount → Fin C.gateCount → Prop
  | nil (gate) : EdgePath 0 gate gate
  | cons {length parent middle child} :
      C.edge parent middle = true → EdgePath length middle child →
      EdgePath (length + 1) parent child

/-- No path has more than `depth` edges. -/
def DepthAtMost (depth : Nat) : Prop :=
  ∀ parent child, ¬ C.EdgePath (depth + 1) parent child

end IndexedCircuit

/-- The nonuniform part of the indexed-DAG target. -/
def InIndexedNonuniformTC0 (L : List Bool → Prop) : Prop :=
  ∃ family : (n : Nat) → IndexedCircuit n,
    ∃ depth exponent coefficient : Nat, 0 < coefficient ∧
      (∀ n, (family n).WellFormed) ∧
      (∀ n, (family n).DepthAtMost depth) ∧
      (∀ n, (family n).gateCount ≤ coefficient * (n + 1) ^ exponent) ∧
      ∀ n (input : Fin n → Bool),
        (family n).Accepts input ↔ L (List.ofFn input)

end RV.Extensions.UniformTC0.Model
