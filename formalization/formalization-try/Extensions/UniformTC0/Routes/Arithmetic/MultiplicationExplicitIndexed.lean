module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicit
public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompilerBounds

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitIndexedMultiplication

open RV.Extensions.UniformTC0.Model IndexedCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Formula
open RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitMultiplication

noncomputable section

/-- The indexed port compiled from the source with explicit mixed-radix row addresses. -/
def portCircuit (a b : Nat) (k : Fin (multiplicationWidth a b)) : IndexedCircuit (a + b) :=
  (DyadicTreeCompiler.compile (bit a b k)).toCircuit

@[simp] theorem port_wellFormed (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (portCircuit a b k).WellFormed :=
  DyadicTreeCompiler.compile_wellFormed (bit a b k)

@[simp] theorem port_depthAtMost (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (portCircuit a b k).DepthAtMost 12 := by
  exact RV.Extensions.UniformTC0.Routes.Composition.depthAtMost_mono _
    (DyadicTreeCompiler.compile_depthAtMost (bit a b k)) (depth_bit_le a b k)

@[simp] theorem port_accepts (a b : Nat) (k : Fin (multiplicationWidth a b))
    (input : Fin (a + b) → Bool) :
    (portCircuit a b k).Accepts input ↔ (bit a b k).eval input = true :=
  DyadicTreeCompiler.accepts_compile (bit a b k) input

theorem port_gateCount_le (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (portCircuit a b k).gateCount ≤ 2 ^ 13 * (multiplicationBudget a b + 1) ^ 13 := by
  have hcompile := DyadicTreeCompiler.compile_gateCount_le_polynomial (bit a b k)
  have hd := depth_bit_le a b k
  have hs := size_bit_le a b k
  calc
    (portCircuit a b k).gateCount ≤
        2 ^ ((bit a b k).depth + 1) *
          ((bit a b k).size + 1) ^ ((bit a b k).depth + 1) := hcompile
    _ ≤ 2 ^ 13 * (multiplicationBudget a b + 1) ^ 13 := by
      gcongr <;> omega

/-- All explicit indexed ports reconstruct the exact unsigned product. -/
theorem ports_value (a b : Nat) (input : Fin (a + b) → Bool) :
    binaryValue (fun k : Fin (multiplicationWidth a b) =>
      (portCircuit a b k).evaluation input (portCircuit a b k).output) =
      binaryValue (fun k : Fin a => input (k.castAdd b)) *
        binaryValue (fun k : Fin b => input (k.natAdd a)) := by
  rw [show (fun k : Fin (multiplicationWidth a b) =>
      (portCircuit a b k).evaluation input (portCircuit a b k).output) =
      (fun k => (bit a b k).eval input) by
    funext k
    exact DyadicTreeCompiler.evaluation_compileWith _ _ _ _]
  exact bit_value a b input

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitIndexedMultiplication
