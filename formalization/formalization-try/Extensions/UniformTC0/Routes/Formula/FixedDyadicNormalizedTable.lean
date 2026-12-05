module

public import Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized
public import Extensions.UniformTC0.Routes.Formula.FixedDyadicTable

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized

open Model
open RV.Extensions

noncomputable section

variable {σ : Vocabulary} {n : Nat}

/-- Formula-fixed arithmetic output descriptor. -/
def outputAddress (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) : Nat :=
  FixedDyadicCompiler.localOutput (radix order φ k) (bounds order φ).depth
    (DyadicNormalizedFO.totalTree order φ k)

/-- Formula-fixed arithmetic kind descriptor on natural gate addresses. -/
def kindTable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k q : Nat) : GateKind (Layout.width σ n k) :=
  FixedDyadicCompiler.localKind (radix order φ k) (by simp [radix])
    (bounds order φ).depth (DyadicNormalizedFO.totalTree order φ k) q

/-- Formula-fixed arithmetic edge descriptor on natural gate addresses. -/
def edgeTable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k parent child : Nat) : Bool :=
  FixedDyadicCompiler.localEdge (radix order φ k) (by simp [radix])
    (bounds order φ).depth (DyadicNormalizedFO.totalTree order φ k) parent child

/-- The normalized circuit's output is exactly the recursive descriptor. -/
theorem circuit_output_val (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).output.val = outputAddress order φ k := by
  unfold circuit outputAddress
  exact FixedDyadicCompiler.compileAt_output_val _ _ _ _ _ _ _

/-- Gate kinds agree with the fixed-radix descriptor on every actual address. -/
theorem circuit_kind (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat)
    (q : Fin (circuit order φ k).gateCount) :
    (circuit order φ k).kind q = kindTable order φ k q.val := by
  unfold circuit kindTable
  exact FixedDyadicCompiler.compileAt_kind _ _ _ _ _ _ _ q

/-- All edges agree, including cross-block rejection and root fan-in. -/
theorem circuit_edge (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat)
    (parent child : Fin (circuit order φ k).gateCount) :
    (circuit order φ k).edge parent child =
      edgeTable order φ k parent.val child.val := by
  unfold circuit edgeTable
  exact FixedDyadicCompiler.compileAt_edge _ _ _ _ _ _ _ parent child

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized
