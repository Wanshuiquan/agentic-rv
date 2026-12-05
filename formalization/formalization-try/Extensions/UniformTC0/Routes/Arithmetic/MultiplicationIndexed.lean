module

public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompilerBounds
public import Extensions.Structured.Arithmetic.Multiplication

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedMultiplication

open RV.Extensions.UniformTC0.Model
open IndexedCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Formula

noncomputable section

/-- One concrete indexed output port of the verified multiplication tree,
compiled into the fixed-radix dyadic address layout. -/
def portCircuit (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    IndexedCircuit (a+b) :=
  (DyadicTreeCompiler.compile (multiplicationBit a b k)).toCircuit

/-- A multi-output interface.  Ports are kept separate so a caller can select
an output without adding an artificial OR root. -/
structure PortBlock (a b : Nat) where
  circuit : Fin (multiplicationWidth a b) → IndexedCircuit (a+b)

/-- The actual verified multiplication port block. -/
def block (a b : Nat) : PortBlock a b where
  circuit := portCircuit a b

@[simp] theorem port_wellFormed (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (portCircuit a b k).WellFormed :=
  DyadicTreeCompiler.compile_wellFormed (multiplicationBit a b k)

@[simp] theorem port_depthAtMost (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (portCircuit a b k).DepthAtMost 12 := by
  exact RV.Extensions.UniformTC0.Routes.Composition.depthAtMost_mono _
    (DyadicTreeCompiler.compile_depthAtMost (multiplicationBit a b k))
    (depth_multiplicationBit_le a b k)

/-- Each selected port evaluates to the corresponding little-endian product
bit of the original verified arithmetic construction. -/
@[simp] theorem port_accepts (a b : Nat) (k : Fin (multiplicationWidth a b))
    (input : Fin (a+b) → Bool) :
    (portCircuit a b k).Accepts input ↔
      (multiplicationBit a b k).eval input = true :=
  DyadicTreeCompiler.accepts_compile (multiplicationBit a b k) input

/-- The dyadic compiler turns the fixed-depth multiplication tree into a
polynomial-size indexed circuit with an explicit formula-independent exponent. -/
theorem port_gateCount_le (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (portCircuit a b k).gateCount ≤
      2^13 * (multiplicationBudget a b + 1)^13 := by
  have hcompile :=
    DyadicTreeCompiler.compile_gateCount_le_polynomial (multiplicationBit a b k)
  have hd := depth_multiplicationBit_le a b k
  have hs := size_multiplicationBit_le a b k
  calc
    (portCircuit a b k).gateCount ≤
        2 ^ ((multiplicationBit a b k).depth + 1) *
          ((multiplicationBit a b k).size + 1) ^
            ((multiplicationBit a b k).depth + 1) := hcompile
    _ ≤ 2^13 * (multiplicationBudget a b + 1)^13 := by
      gcongr <;> omega

/-- Reading every port reconstructs exactly the unsigned product. -/
theorem block_value (a b : Nat) (input : Fin (a+b) → Bool) :
    binaryValue (fun k : Fin (multiplicationWidth a b) =>
      (portCircuit a b k).evaluation input (portCircuit a b k).output) =
      binaryValue (fun k : Fin a => input (k.castAdd b)) *
        binaryValue (fun k : Fin b => input (k.natAdd a)) := by
  rw [show (fun k : Fin (multiplicationWidth a b) =>
      (portCircuit a b k).evaluation input (portCircuit a b k).output) =
      (fun k => (multiplicationBit a b k).eval input) by
    funext k
    exact DyadicTreeCompiler.evaluation_compileWith _ _ _ _]
  exact multiplicationBit_value a b input

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.IndexedMultiplication
