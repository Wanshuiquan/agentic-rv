module

public import Extensions.UniformTC0.Routes.Formula.DyadicStructuredFO
public import Extensions.UniformTC0.NRA.FONormalized
public import Extensions.RQC.Collapse

@[expose] public section

/-!
# Explicit normalized real-FO dyadic circuits

The RQC witness is selected once from the fixed source formula.  Every width
then uses a definitionally specified validator, projection, active-domain
source tree, and dyadic compilation.  There is no per-width circuit choice.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO

open Model
open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n : Nat}

/-- Source formula with the query-time coordinate added to its environment. -/
def lifted (φ : FOFormula σ (Fin n)) : FOFormula σ (Option (Fin n)) :=
  φ.rename some

/-- One collapse witness, fixed before the width parameter is introduced. -/
def collapsed (φ : FOFormula σ (Fin n)) : FOFormula σ (Option (Fin n)) :=
  Classical.choose (RQC.foCollapse σ (Option (Fin n)) (lifted φ))

theorem collapsed_onlyAdom (φ : FOFormula σ (Fin n)) : OnlyAdom (collapsed φ) :=
  (Classical.choose_spec (RQC.foCollapse σ (Option (Fin n)) (lifted φ))).1

theorem collapsed_correct (φ : FOFormula σ (Fin n))
    (M : EventSequence σ) (ν : Option (Fin n) → ℝ) :
    FOFormula.sat M 0 ν (lifted φ) ↔ FOFormula.sat M 0 ν (collapsed φ) :=
  (Classical.choose_spec (RQC.foCollapse σ (Option (Fin n)) (lifted φ))).2 M ν

/-- Explicit projected evaluator tree at normalized level `k`. -/
def evaluatorTree
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    ThresholdCircuit (Layout.width σ n k) :=
  Layout.projectedEvaluator order
    (DyadicStructuredFO.sourceTree (collapsed φ) (collapsed_onlyAdom φ)
      (Layout.capacity k))

/-- Validator and evaluator are joined before the final dyadic allocation. -/
def totalTree
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    ThresholdCircuit (Layout.width σ n k) :=
  and2 (Layout.validator order) (evaluatorTree order φ k)

/-- Actual normalized indexed circuit; its definition is uniform in `k`. -/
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

/-- Exact total semantics, including canonical padding and unchanged real FO
satisfaction. -/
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
    have hactive := (DyadicStructuredFO.circuit_accepts_iff_sat
      (collapsed φ) (collapsed_onlyAdom φ) x hx).mp ?_
    · have hcollapse := (collapsed_correct φ (x.toEvent hx)
          (extend x.realValuation x.queryTime)).symm
      have hrename := FOFormula.sat_rename (x.toEvent hx) 0 φ some
        (extend x.realValuation x.queryTime)
      exact hrename.mp (by simpa [lifted] using hcollapse.mp hactive)
    · rw [DyadicStructuredFO.circuit, DyadicTreeCompiler.accepts_compile]
      rw [hrep] at heval
      exact heval
  · rintro ⟨hpad, x, hx, hrep, hsat⟩
    refine ⟨⟨hpad, x, hx, hrep⟩, ?_⟩
    have hrename := FOFormula.sat_rename (x.toEvent hx) 0 φ some
      (extend x.realValuation x.queryTime)
    have hlift : FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) (lifted φ) := by
      simpa [lifted] using hrename.mpr hsat
    have hactive := (collapsed_correct φ (x.toEvent hx)
      (extend x.realValuation x.queryTime)).mp hlift
    have htree : (DyadicStructuredFO.sourceTree (collapsed φ)
        (collapsed_onlyAdom φ) (Layout.capacity k)).eval x.wireBits = true :=
      (eval_compileFO (collapsed_onlyAdom φ)
        (concreteFOLeafFamily (collapsed φ) (collapsed_onlyAdom φ)) x hx).mpr hactive
    rw [hrep]
    exact htree

/-- Depth is exactly controlled by the explicit combined source tree. -/
theorem circuit_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).DepthAtMost (totalTree order φ k).depth :=
  DyadicTreeCompiler.compile_depthAtMost (totalTree order φ k)

/-- Fixed-depth polynomial form of the dyadic allocation. -/
theorem circuit_gateCount_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).gateCount ≤
      2 ^ ((totalTree order φ k).depth + 1) *
        ((totalTree order φ k).size + 1) ^ ((totalTree order φ k).depth + 1) :=
  DyadicTreeCompiler.compile_gateCount_le_polynomial (totalTree order φ k)

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO
