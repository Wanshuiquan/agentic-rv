module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDyadic
public import Extensions.UniformTC0.Routes.Formula.FixedDyadicStructure

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplicationIndexed

open RV.Extensions.UniformTC0.Model IndexedCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Formula
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication

noncomputable section

/-- A power-of-two global compiler radix; child locations never inspect a subtree. -/
def compilerRadix (k : Nat) : Nat := 2 ^ ((sourceBudget k + 1).log2 + 1)

theorem sourceBudget_succ_le_radix (k : Nat) : sourceBudget k + 1 ≤ compilerRadix k := by
  exact (@Nat.lt_log2_self (sourceBudget k + 1)).le

theorem compilerRadix_le (k : Nat) :
    compilerRadix k ≤ 2 * (sourceBudget k + 1) := by
  have h := Nat.log2_self_le (n := sourceBudget k + 1) (by omega)
  simp only [compilerRadix, pow_succ]
  omega

/-- Fixed depth-12 indexed port for one padded multiplication output bit. -/
def portBlock (k : Nat) (q : Fin (outputWidth k)) :=
  FixedDyadicCompiler.compile (compilerRadix k) (sourceBudget k) 12
    (sourceBudget_succ_le_radix k) (bit k q) (size_bit_le k q) (depth_bit_le k q)

def portCircuit (k : Nat) (q : Fin (outputWidth k)) : IndexedCircuit (columnSlots k) :=
  (portBlock k q).toCircuit

@[simp] theorem port_wellFormed (k : Nat) (q : Fin (outputWidth k)) :
    (portCircuit k q).WellFormed :=
by
  simpa [portCircuit, portBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.compileAt_wellFormed (compilerRadix k) (sourceBudget k)
      (sourceBudget_succ_le_radix k) 12 (bit k q) (size_bit_le k q) (depth_bit_le k q)

@[simp] theorem port_depthAtMost (k : Nat) (q : Fin (outputWidth k)) :
    (portCircuit k q).DepthAtMost 12 :=
by
  simpa [portCircuit, portBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.compileAt_depthAtMost (compilerRadix k) (sourceBudget k)
      (sourceBudget_succ_le_radix k) 12 (bit k q) (size_bit_le k q) (depth_bit_le k q)

@[simp] theorem port_gateCount (k : Nat) (q : Fin (outputWidth k)) :
    (portCircuit k q).gateCount = FixedDyadicCompiler.budget (compilerRadix k) 12 := by
  rfl

theorem compilerRadix_le_polynomial (k : Nat) :
    compilerRadix k ≤ 2 * (sourcePolynomial (operandWidth k) + 1) :=
  (compilerRadix_le k).trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (sourceBudget_le_polynomial k) 1))

theorem portGateCount_le_polynomial (k : Nat) (q : Fin (outputWidth k)) :
    (portCircuit k q).gateCount ≤
      (2 * (sourcePolynomial (operandWidth k) + 1)) ^ 13 := by
  rw [port_gateCount]
  unfold FixedDyadicCompiler.budget
  exact Nat.pow_le_pow_left (compilerRadix_le_polynomial k) 13

@[simp] theorem port_accepts (k : Nat) (q : Fin (outputWidth k))
    (input : Fin (columnSlots k) → Bool) :
    (portCircuit k q).Accepts input ↔ (bit k q).eval input = true :=
by
  simpa [portCircuit, portBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.accepts_compileAt (compilerRadix k) (sourceBudget k) 12
      (sourceBudget_succ_le_radix k) (bit k q) (size_bit_le k q) (depth_bit_le k q) input

/-- Every fixed-layout port together decodes to exact unsigned multiplication. -/
theorem ports_value (k : Nat) (input : Fin (columnSlots k) → Bool) :
    binaryValue (fun q : Fin (outputWidth k) =>
      (portCircuit k q).evaluation input (portCircuit k q).output) =
      binaryValue (fun q : Fin (operandWidth k) => input (q.castAdd (operandWidth k))) *
      binaryValue (fun q : Fin (operandWidth k) => input (q.natAdd (operandWidth k))) := by
  rw [show (fun q : Fin (outputWidth k) =>
      (portCircuit k q).evaluation input (portCircuit k q).output) =
      (fun q => (bit k q).eval input) by
    funext q
    simpa [portCircuit, portBlock, FixedDyadicCompiler.compile] using
      FixedDyadicCompiler.evaluation_compileAt (compilerRadix k) (sourceBudget k)
        (sourceBudget_succ_le_radix k) 12 (bit k q) (size_bit_le k q)
          (depth_bit_le k q) input]
  simpa using bit_value k input

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplicationIndexed
