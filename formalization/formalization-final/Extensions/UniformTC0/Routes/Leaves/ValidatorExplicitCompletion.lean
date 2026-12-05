module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitSize

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitCompletion

open Structured Layout Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Composition
open RV.Extensions.UniformTC0.Routes.Formula

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

abbrev indexedDepth : Nat :=
  Nat.max 2 ValidatorExplicit.depthBound + 1

/-- Concrete gate budget after compiling the fixed-depth validator tree and
conjoining the explicit zero-padding circuit. -/
def gateBudget (σ : Vocabulary) (n N : Nat) : Nat :=
  2 * (widthCoefficient σ n * N ^ 3) + 2 +
    (ValidatorExplicit.sizeBudget σ n N + 1) ^
      (2 * ValidatorExplicit.depthBound + 1)

private theorem poly_pow {f : Nat → Nat} (hf : Arithmetic.PolyBound f) (q : Nat) :
    Arithmetic.PolyBound (fun N => (f N) ^ q) := by
  induction q with
  | zero => simpa using Arithmetic.PolyBound.const 1
  | succ q ih =>
      simpa [pow_succ] using Arithmetic.PolyBound.mul ih hf

/-- The complete explicit normalized validator has one formula-independent
constant depth. -/
theorem circuit_depthAtMost_fixed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (ValidatorExplicitIndexed.circuit (n := n) (k := k) order).DepthAtMost
      indexedDepth := by
  apply depthAtMost_mono _ (ValidatorExplicitIndexed.circuit_depthAtMost order)
  have hd := ValidatorExplicit.depth_validator_le (n := n) (k := k) order
  unfold indexedDepth
  exact Nat.add_le_add_right (Nat.max_le.2
    ⟨Nat.le_max_left _ _, hd.trans (Nat.le_max_right _ _)⟩) 1

private theorem semantic_gateCount_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (ValidatorExplicitIndexed.semantic (n := n) (k := k) order).gateCount ≤
      (ValidatorExplicit.sizeBudget σ n (capacity k) + 1) ^
        (2 * ValidatorExplicit.depthBound + 1) := by
  let T := ValidatorExplicit.validator (n := n) (k := k) order
  have hd : T.depth ≤ ValidatorExplicit.depthBound :=
    ValidatorExplicit.depth_validator_le order
  have hc := TreeCompiler.compile_gateCount_le_pow T ValidatorExplicit.depthBound hd
  have hs := ValidatorExplicit.size_validator_le (n := n) (k := k) order
  change (TreeCompiler.compile T).toCircuit.gateCount ≤ _
  exact hc.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) _)

/-- Actual indexed gate count is bounded by the displayed polynomial in the
capacity; this includes padding, semantic compilation, and their AND root. -/
theorem circuit_gateCount_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (ValidatorExplicitIndexed.circuit (n := n) (k := k) order).gateCount ≤
      gateBudget σ n (capacity k) := by
  rw [ValidatorExplicitIndexed.circuit_gateCount]
  have hs := semantic_gateCount_le (n := n) (k := k) order
  change TreeCompiler.gateCount
    (ValidatorExplicit.validator (n := n) (k := k) order) ≤ _ at hs
  have hw := width_eq_coefficient_mul_cube σ n k
  unfold gateBudget
  omega

/-- The concrete post-compilation gate budget is polynomial in capacity. -/
theorem gateBudget_poly (σ : Vocabulary) (n : Nat) :
    Arithmetic.PolyBound (gateBudget σ n) := by
  have hN := Arithmetic.PolyBound.id
  have hN2 : Arithmetic.PolyBound (fun N => N ^ 2) := by
    simpa [pow_two] using Arithmetic.PolyBound.mul hN hN
  have hN3 : Arithmetic.PolyBound (fun N => N ^ 3) := by
    simpa [pow_succ] using Arithmetic.PolyBound.mul hN2 hN
  have hwidth : Arithmetic.PolyBound
      (fun N => widthCoefficient σ n * N ^ 3) :=
    Arithmetic.PolyBound.scale _ hN3
  have htreeBase : Arithmetic.PolyBound
      (fun N => ValidatorExplicit.sizeBudget σ n N + 1) :=
    Arithmetic.PolyBound.succ (ValidatorExplicit.sizeBudget_poly σ n)
  have htree := poly_pow htreeBase
    (2 * ValidatorExplicit.depthBound + 1)
  unfold gateBudget
  exact Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.add (Arithmetic.PolyBound.scale 2 hwidth)
      (Arithmetic.PolyBound.const 2)) htree

/-- Fully concrete endpoint: exact valid-image semantics, well-formedness,
fixed depth, and a polynomial indexed gate bound. -/
theorem explicit_validator_endpoint
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (ValidatorExplicitIndexed.circuit (n := n) (k := k) order).WellFormed ∧
    (ValidatorExplicitIndexed.circuit (n := n) (k := k) order).DepthAtMost
      indexedDepth ∧
    (ValidatorExplicitIndexed.circuit (n := n) (k := k) order).gateCount ≤
      gateBudget σ n (capacity k) ∧
    ∀ bits : Fin (width σ n k) → Bool,
      (ValidatorExplicitIndexed.circuit (n := n) (k := k) order).Accepts bits ↔
        ValidImage order bits := by
  exact ⟨ValidatorExplicitIndexed.circuit_wellFormed order,
    circuit_depthAtMost_fixed order, circuit_gateCount_le order,
    ValidatorExplicitIndexed.accepts_iff_validImage order⟩

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitCompletion
