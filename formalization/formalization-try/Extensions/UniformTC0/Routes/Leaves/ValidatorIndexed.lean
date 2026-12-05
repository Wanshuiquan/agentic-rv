module

public import Extensions.UniformTC0.Routes.Leaves.Padding
public import Extensions.UniformTC0.Routes.Formula.TreeCompilerBounds
public import Extensions.UniformTC0.Routes.Composition.Closure
public import Extensions.UniformTC0.Routes.Composition.Depth

@[expose] public section

/-!
# An actual indexed circuit for the normalized validator

The zero-padding half uses the explicit arithmetic tuple test from `Padding`.
The legacy semantic validator tree is translated syntactically by
`TreeCompiler`; no semantic circuit-existence theorem is used here.  This file
constructs and verifies the indexed DAG.  A timed local generator for all
translated legacy arithmetic gates is a separate uniformity obligation.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorIndexed

open Structured Layout Model Model.IndexedCircuit
open RV.Extensions.UniformTC0.Routes
open RV.Extensions.UniformTC0.Routes.Composition
open RV.Extensions.UniformTC0.Routes.Formula

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- Syntactic indexed translation of the non-padding legacy validator. -/
abbrev projected (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedCircuit (width σ n k) :=
  (TreeCompiler.compile (projectedValidator (n := n) (k := k) order)).toCircuit

/-- Normalized validator: explicit padding AND the translated semantic tree. -/
def circuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedCircuit (width σ n k) :=
  and2 (Padding.circuit order) (projected order)

@[simp] theorem projected_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (projected (n := n) (k := k) order).gateCount =
      TreeCompiler.gateCount (projectedValidator (n := n) (k := k) order) := rfl

@[simp] theorem circuit_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).gateCount =
      (2 * width σ n k + 1) +
        TreeCompiler.gateCount (projectedValidator (n := n) (k := k) order) + 1 := by
  rw [circuit]
  change (binaryThreshold (Padding.circuit order) (projected order) 2).gateCount = _
  rw [binaryThreshold_gateCount, Padding.circuit_gateCount, projected_gateCount]

@[simp] theorem projected_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (projected (n := n) (k := k) order).WellFormed :=
  TreeCompiler.compile_wellFormed _

@[simp] theorem circuit_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).WellFormed := by
  exact and2_wellFormed _ _ (Padding.circuit_wellFormed order)
    (projected_wellFormed order)

/-- The translated semantic half has exactly the legacy tree depth. -/
theorem projected_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (projected (n := n) (k := k) order).DepthAtMost
      (projectedValidator (n := n) (k := k) order).depth :=
  TreeCompiler.compile_depthAtMost _

/-- A constant-depth bound stated in terms of the already-proved legacy
validator depth constant. -/
theorem circuit_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).DepthAtMost
      (Nat.max 2 NRA.validatorDepth + 1) := by
  apply depthAtMost_mono _
    (binaryThreshold_depthAtMost _ _ 2 (Padding.circuit_depthAtMost order)
      (projected_depthAtMost order))
  have hd := depth_projectedValidator_le (σ := σ) (n := n) (k := k) order
  exact Nat.add_le_add_right (max_le_max le_rfl hd) 1

@[simp] theorem projected_accepts_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (projected (n := n) (k := k) order).Accepts bits ↔
      ∃ x : FixedInput σ n (capacity k), x.Valid ∧ Represents order x bits := by
  rw [TreeCompiler.accepts_compile, eval_projectedValidator]

@[simp] theorem accepts_iff_validImage
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (circuit (n := n) (k := k) order).Accepts bits ↔ ValidImage order bits := by
  rw [circuit, accepts_and2, Padding.accepts_iff_canonicalPadding,
    projected_accepts_iff]
  rfl

/-- Polynomial gate bound inherited from the explicit tree compiler.  The
exponent depends only on the fixed validator depth. -/
theorem circuit_gateCount_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).gateCount ≤
      2 * width σ n k + 2 +
        ((projectedValidator (n := n) (k := k) order).size + 1) ^
          (2 * NRA.validatorDepth + 1) := by
  rw [circuit_gateCount]
  have htree := TreeCompiler.compile_gateCount_le_pow
    (projectedValidator (n := n) (k := k) order) NRA.validatorDepth
    (depth_projectedValidator_le order)
  change TreeCompiler.gateCount (projectedValidator (n := n) (k := k) order) ≤ _ at htree
  omega

end

end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorIndexed
