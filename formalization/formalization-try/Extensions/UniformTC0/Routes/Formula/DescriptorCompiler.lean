module

public import Extensions.UniformTC0.Routes.Formula.DescriptorNormalizedCorrect
public import Extensions.UniformTC0.Routes.Totalization.NormalizedMachineEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open RV.Extensions Model
noncomputable section
variable {S : Type} {m n : Nat} {σ : Vocabulary}

/-- Fixed affine exponent gives a polynomial gate allowance in the actual
normalized input width. The exponent and coefficient depend only on the
chosen source compiler, not the data length. -/
theorem block_polynomial_bound (D : Descriptor S m) (root : Nat → S)
    (a b depth : Nat) (haffine : ∀ k, D.exponent (root k) = a+b*k) (k : Nat) :
    block D depth (root k) ≤
      2^(a*(depth+1)) * (Layout.width σ n k+1)^(b*(depth+1)) := by
  rw [block, haffine, Nat.add_mul, pow_add]
  have he : b*k*(depth+1) = k*(b*(depth+1)) := by ring
  rw [he, pow_mul 2 k (b*(depth+1))]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact (Layout.capacity_le_width σ n k).trans (by omega)

/-- Compile a root source into the concrete padded threshold circuit. -/
def compiledCircuit (D : Descriptor S m) (root : Nat → S) (depth k : Nat)
    (source : ThresholdCircuit n) (allowance : Nat)
    (hr : allowance+1 ≤ 2^D.exponent (root k))
    (hs : source.size ≤ allowance) (hd : source.depth ≤ depth) : IndexedCircuit n :=
  (FixedDyadicCompiler.compileAt (2^D.exponent (root k)) allowance hr depth source hs hd).toCircuit

@[simp] theorem compiledCircuit_gateCount (D : Descriptor S m) (root : Nat → S)
    (depth k : Nat) (source : ThresholdCircuit n) (allowance : Nat)
    (hr : allowance+1 ≤ 2^D.exponent (root k))
    (hs : source.size ≤ allowance) (hd : source.depth ≤ depth) :
    (compiledCircuit D root depth k source allowance hr hs hd).gateCount =
      block D depth (root k) := by
  exact (block_eq_budget D (root k) depth).symm

 theorem compiledCircuit_wellFormed (D : Descriptor S m) (root : Nat → S)
    (depth k : Nat) (source : ThresholdCircuit n) (allowance : Nat)
    (hr : allowance+1 ≤ 2^D.exponent (root k))
    (hs : source.size ≤ allowance) (hd : source.depth ≤ depth) :
    (compiledCircuit D root depth k source allowance hr hs hd).WellFormed :=
  FixedDyadicCompiler.compileAt_wellFormed _ _ _ _ _ _ _

 theorem compiledCircuit_depth (D : Descriptor S m) (root : Nat → S)
    (depth k : Nat) (source : ThresholdCircuit n) (allowance : Nat)
    (hr : allowance+1 ≤ 2^D.exponent (root k))
    (hs : source.size ≤ allowance) (hd : source.depth ≤ depth) :
    (compiledCircuit D root depth k source allowance hr hs hd).DepthAtMost depth :=
  FixedDyadicCompiler.compileAt_depthAtMost _ _ _ _ _ _ _

 theorem compiledCircuit_accepts (D : Descriptor S m) (root : Nat → S)
    (depth k : Nat) (source : ThresholdCircuit n) (allowance : Nat)
    (hr : allowance+1 ≤ 2^D.exponent (root k))
    (hs : source.size ≤ allowance) (hd : source.depth ≤ depth) (input : Fin n → Bool) :
    (compiledCircuit D root depth k source allowance hr hs hd).Accepts input ↔
      source.eval input = true :=
  FixedDyadicCompiler.accepts_compileAt _ _ _ _ _ _ _ input

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
