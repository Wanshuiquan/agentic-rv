module

public import Extensions.UniformTC0.Routes.Formula.Structure
public import Extensions.UniformTC0.Routes.Composition.Closure
public import Extensions.UniformTC0.Routes.Composition.Negation

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit
open RV.Extensions.UniformTC0.Routes.Composition

noncomputable section

namespace GateBlock

variable {n a b : Nat}

/-- Turn any indexed circuit into a definitionally sized block. -/
abbrev ofCircuit (C : IndexedCircuit n) : GateBlock n C.gateCount where
  kind := C.kind
  edge := C.edge
  output := C.output
  edge_lt := C.edge_lt

/-- Route 1's consecutive binary composition as a sized block. -/
abbrev binary (A : GateBlock n a) (B : GateBlock n b) (cutoff : Nat) :
    GateBlock n (a + b + 1) :=
  ofCircuit (binaryThreshold A.toCircuit B.toCircuit cutoff)

/-- Route 1's unary negation as a sized block. -/
abbrev neg (A : GateBlock n a) : GateBlock n (a + 1) :=
  ofCircuit (Composition.negate A.toCircuit)

@[simp] theorem evaluation_binary_or (A : GateBlock n a) (B : GateBlock n b)
    (input : Fin n → Bool) :
    (binary A B 1).toCircuit.evaluation input (binary A B 1).output =
      (A.toCircuit.evaluation input A.output || B.toCircuit.evaluation input B.output) :=
  evaluation_or2_output A.toCircuit B.toCircuit input

@[simp] theorem evaluation_binary_and (A : GateBlock n a) (B : GateBlock n b)
    (input : Fin n → Bool) :
    (binary A B 2).toCircuit.evaluation input (binary A B 2).output =
      (A.toCircuit.evaluation input A.output && B.toCircuit.evaluation input B.output) :=
  evaluation_and2_output A.toCircuit B.toCircuit input

@[simp] theorem evaluation_neg (A : GateBlock n a) (input : Fin n → Bool) :
    (neg A).toCircuit.evaluation input (neg A).output =
      !(A.toCircuit.evaluation input A.output) :=
  evaluation_negate_output A.toCircuit input

theorem binary_or_wellFormed (A : GateBlock n a) (B : GateBlock n b)
    (hA : A.toCircuit.WellFormed) (hB : B.toCircuit.WellFormed) :
    (binary A B 1).toCircuit.WellFormed := or2_wellFormed _ _ hA hB

theorem binary_and_wellFormed (A : GateBlock n a) (B : GateBlock n b)
    (hA : A.toCircuit.WellFormed) (hB : B.toCircuit.WellFormed) :
    (binary A B 2).toCircuit.WellFormed := and2_wellFormed _ _ hA hB

theorem neg_wellFormed (A : GateBlock n a) (hA : A.toCircuit.WellFormed) :
    (neg A).toCircuit.WellFormed := negate_wellFormed A.toCircuit hA

end GateBlock

end
end RV.Extensions.UniformTC0.Routes.Formula
