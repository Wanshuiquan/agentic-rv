module

public import Extensions.UniformTC0.Routes.Formula.ExplicitStructuredFO
public import Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO

@[expose] public section

/-!
# Explicit-slot normalized real FO circuits

This normalized family uses the arithmetic slot decoder and explicit data-domain
leaves from `ExplicitStructuredFO`.  The collapse witness is selected once from
the fixed source formula; no circuit is selected at an input width.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.ExplicitNormalizedFO

open Model
open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit
open ExplicitStructuredFO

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
    (sourceTree order (collapsed φ) (N := Layout.capacity k))

/-- Canonical normalized validation conjoined with the explicit evaluator. -/
def totalTree
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    ThresholdCircuit (Layout.width σ n k) :=
  and2 (Layout.validator order) (evaluatorTree order φ k)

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
  simp only [totalTree, ThresholdCircuit.eval_and2, Layout.validator_iff_validImage,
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
      1 + max (1 + max 2 NRA.validatorDepth)
        (FiniteExpansion.expansionDepth (collapsed φ) + leafDepth (collapsed φ)) := by
  exact (depth_and2_le _ _).trans (Nat.add_le_add_left
    (max_le_max (Layout.depth_validator_le order)
      (by simpa [evaluatorTree] using
        (depth_sourceTree_le order (collapsed φ) (collapsed_onlyAdom φ)
          (N := Layout.capacity k)))) 1)

end
end RV.Extensions.UniformTC0.Routes.Formula.ExplicitNormalizedFO
