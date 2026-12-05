module

public import Extensions.UniformTC0.Routes.Formula.ExplicitStructuredFO
public import Extensions.UniformTC0.Routes.Formula.FixedDyadicStructure

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.ExplicitStructuredIndexed

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.UniformTC0.Model
open ExplicitOccurrenceSlots
open ExplicitStructuredFO

noncomputable section

/-- Formula-fixed depth allowance for the complete explicit source. -/
def depthAllowance {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) : Nat :=
  FiniteExpansion.expansionDepth ψ + leafDepth ψ

/-- Radix obtained directly from the proved global source-size allowance. -/
def radix {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (N : Nat) : Nat :=
  sourceSizeBudget ψ N + 1

/-- Fully allocated indexed DAG for the explicit real active-domain source. -/
def circuit {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    IndexedCircuit (Fintype.card (Wire σ n N)) :=
  (FixedDyadicCompiler.compileAt (radix ψ N) (sourceSizeBudget ψ N)
    (by simp [radix]) (depthAllowance ψ) (sourceTree order ψ)
    (size_sourceTree_le_budget order ψ hψ)
    (depth_sourceTree_le order ψ hψ)).toCircuit

@[simp] theorem circuit_wellFormed {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    (circuit order ψ hψ N).WellFormed :=
  FixedDyadicCompiler.compileAt_wellFormed _ _ _ _ _ _ _

 theorem circuit_depthAtMost {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    (circuit order ψ hψ N).DepthAtMost (depthAllowance ψ) :=
  FixedDyadicCompiler.compileAt_depthAtMost _ _ _ _ _ _ _

@[simp] theorem circuit_gateCount {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    (circuit order ψ hψ N).gateCount =
      (radix ψ N) ^ (depthAllowance ψ + 1) := by
  rfl

/-- Exact source semantics on valid real fixed inputs. -/
theorem circuit_accepts_iff_sat {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ)
    (x : FixedInput σ n N) (hx : x.Valid) :
    (circuit order ψ hψ N).Accepts x.wireBits ↔
      FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) ψ := by
  unfold circuit
  simp only [depthAllowance]
  rw [FixedDyadicCompiler.accepts_compileAt]
  exact eval_sourceTree_iff_sat order ψ hψ x hx

end
end RV.Extensions.UniformTC0.Routes.Formula.ExplicitStructuredIndexed
