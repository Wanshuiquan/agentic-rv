module

public import Extensions.UniformTC0.Routes.Formula.PolynomialStructuredLeafBounds
public import Extensions.UniformTC0.Routes.Leaves.PolynomialValidatorSize
public import Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Explicit-slot normalized real FO circuits

This normalized family uses the arithmetic slot decoder and explicit data-domain
leaves from `ExplicitStructuredFO`.  The collapse witness is selected once from
the fixed source formula; no circuit is selected at an input width.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialNormalizedFO

open Model
open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit
open PolynomialStructuredLeaf

noncomputable section


variable {σ : Vocabulary} {n : Nat}

abbrev lifted := @DyadicNormalizedFO.lifted
abbrev collapsed := @DyadicNormalizedFO.collapsed
abbrev collapsed_onlyAdom := @DyadicNormalizedFO.collapsed_onlyAdom
abbrev collapsed_correct := @DyadicNormalizedFO.collapsed_correct

/-- The concrete explicit-slot evaluator moved to normalized tuple wires. -/
def evaluatorTree
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    ThresholdCircuit (Layout.width σ n k) :=
  Layout.projectedEvaluator order
    (sourceTree order (collapsed φ) (k := k))

/-- Canonical normalized validation conjoined with the explicit evaluator. -/
def validatorTree
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    ThresholdCircuit (Layout.width σ n k) :=
  and2 (Layout.paddingCircuit order) (Leaves.PolynomialValidator.validator order)

@[simp] theorem eval_validatorTree
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (bits : Fin (Layout.width σ n k) → Bool) :
    (validatorTree order k).eval bits = true ↔ Layout.ValidImage order bits := by
  rw [validatorTree, eval_and2, Layout.eval_paddingCircuit,
    Leaves.PolynomialValidator.eval_validator_iff_valid_image]
  rfl

def totalTree
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    ThresholdCircuit (Layout.width σ n k) :=
  and2 (validatorTree order k) (evaluatorTree order φ k)

/-- A definitionally specified indexed DAG at every normalized level. -/
def circuit
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    IndexedCircuit (Layout.width σ n k) :=
  (DyadicTreeCompiler.compile (totalTree order φ k)).toCircuit

@[simp] theorem circuit_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).WellFormed :=
  DyadicTreeCompiler.compile_wellFormed (totalTree order φ k)

/-- Exact total normalized semantics, still over unrestricted reals. -/
theorem circuit_accepts_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat)
    (bits : Fin (Layout.width σ n k) → Bool) :
    (circuit order φ k).Accepts bits ↔ NRA.NormalizedFOAccepts order φ k bits := by
  rw [circuit, DyadicTreeCompiler.accepts_compile]
  dsimp only [totalTree, evaluatorTree, Layout.projectedEvaluator]
  rw [eval_and2, eval_rename]
  change (validatorTree order k).eval bits = true ∧
    (sourceTree order (collapsed φ) (k := k)).eval (Layout.project order bits) = true ↔ _
  simp only [totalTree, ThresholdCircuit.eval_and2, eval_validatorTree,
    Layout.ValidImage, evaluatorTree, Layout.eval_projectedEvaluator,
    NRA.NormalizedFOAccepts]
  constructor
  · rintro ⟨⟨hpad, x, hx, hrep⟩, heval⟩
    refine ⟨hpad, x, hx, hrep, ?_⟩
    rw [hrep] at heval
    have hactive := (eval_sourceTree_iff_sat order (collapsed φ)
      (collapsed_onlyAdom φ) x hx).mp heval
    have hcollapse := (collapsed_correct φ (x.toEvent hx)
      (extend x.realValuation x.queryTime)).symm
    have hrename := FOFormula.sat_rename (x.toEvent hx) 0 φ some
      (extend x.realValuation x.queryTime)
    exact hrename.mp (by simpa [DyadicNormalizedFO.lifted] using hcollapse.mp hactive)
  · rintro ⟨hpad, x, hx, hrep, hsat⟩
    refine ⟨⟨hpad, x, hx, hrep⟩, ?_⟩
    have hrename := FOFormula.sat_rename (x.toEvent hx) 0 φ some
      (extend x.realValuation x.queryTime)
    have hlift : FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) (lifted φ) := by
      simpa [DyadicNormalizedFO.lifted] using hrename.mpr hsat
    have hactive := (collapsed_correct φ (x.toEvent hx)
      (extend x.realValuation x.queryTime)).mp hlift
    rw [hrep]
    exact (eval_sourceTree_iff_sat order (collapsed φ)
      (collapsed_onlyAdom φ) x hx).mpr hactive

/-- Formula-fixed source depth before normalized allocation. -/
theorem totalTree_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (totalTree order φ k).depth ≤
      1 + max (1 + max 2 Leaves.PolynomialValidator.depthBound)
        (FiniteExpansion.expansionDepth (collapsed φ) + leafDepth (collapsed φ)) := by
  exact (depth_and2_le _ _).trans (Nat.add_le_add_left
    (max_le_max (by
        exact (depth_and2_le _ _).trans (Nat.add_le_add_left
          (max_le_max (Layout.depth_paddingCircuit_le order)
            (Leaves.PolynomialValidator.depth_validator_le order)) 1))
      (by simpa [Layout.projectedEvaluator, evaluatorTree] using
        (depth_sourceTree_le order (collapsed φ) (collapsed_onlyAdom φ)
          (k := k)))) 1)

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialNormalizedFO
