module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit
public import Extensions.UniformTC0.Routes.Leaves.Padding
public import Extensions.UniformTC0.Routes.Formula.TreeCompilerBounds
public import Extensions.UniformTC0.Routes.Composition.Closure
public import Extensions.UniformTC0.Routes.Composition.Depth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitIndexed

open Structured Layout Model Model.IndexedCircuit
open RV.Extensions.UniformTC0.Routes.Composition
open RV.Extensions.UniformTC0.Routes.Formula

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- Indexed compilation of the explicit semantic validator tree. -/
abbrev semantic (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedCircuit (width σ n k) :=
  (TreeCompiler.compile (ValidatorExplicit.validator (n := n) (k := k) order)).toCircuit

/-- Full normalized validator: canonical zero padding and semantic validity. -/
def circuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedCircuit (width σ n k) :=
  and2 (Padding.circuit order) (semantic order)

@[simp] theorem semantic_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (semantic (n := n) (k := k) order).WellFormed :=
  TreeCompiler.compile_wellFormed _

@[simp] theorem circuit_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).WellFormed :=
  and2_wellFormed _ _ (Padding.circuit_wellFormed order)
    (semantic_wellFormed order)

theorem semantic_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (semantic (n := n) (k := k) order).DepthAtMost
      (ValidatorExplicit.validator (n := n) (k := k) order).depth :=
  TreeCompiler.compile_depthAtMost _

theorem circuit_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).DepthAtMost
      (Nat.max 2 (ValidatorExplicit.validator (n := n) (k := k) order).depth + 1) := by
  exact binaryThreshold_depthAtMost _ _ 2
    (Padding.circuit_depthAtMost order) (semantic_depthAtMost order)

@[simp] theorem semantic_accepts_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (semantic order).Accepts bits ↔
      ∃ x : FixedInput σ n (capacity k), x.Valid ∧ Represents order x bits := by
  rw [TreeCompiler.accepts_compile,
    ValidatorExplicit.eval_validator_iff_valid_image]

@[simp] theorem accepts_iff_validImage
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (circuit order).Accepts bits ↔ ValidImage order bits := by
  rw [circuit, accepts_and2, Padding.accepts_iff_canonicalPadding,
    semantic_accepts_iff]
  rfl

@[simp] theorem circuit_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).gateCount =
      (2 * width σ n k + 1) +
        TreeCompiler.gateCount (ValidatorExplicit.validator (n := n) (k := k) order) + 1 := by
  rw [circuit]
  change (binaryThreshold (Padding.circuit order) (semantic order) 2).gateCount = _
  rw [binaryThreshold_gateCount, Padding.circuit_gateCount]

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitIndexed
