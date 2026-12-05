module

public import Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFOBounds
public import Extensions.UniformTC0.Routes.Formula.DyadicLocalTable

@[expose] public section

/-!
# Local-table entry point for normalized real FO

The source formula and its one RQC collapse are fixed parameters.  At level
`k`, the following functions expose the natural-address metadata consumed by a
direct-connection machine.  They contain no choice indexed by `k`.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO

open Model

noncomputable section

variable {σ : Vocabulary} {n : Nat}

/-- Natural-address gate-kind recursion for the exact normalized source tree. -/
def sourceKindTable
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k q : Nat) : GateKind (Layout.width σ n k) :=
  let T := totalTree order φ k
  DyadicTreeCompiler.localKind T.size T q

/-- Closed-form numeric output address for that source tree. -/
def sourceOutputAddress
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) : Nat :=
  let T := totalTree order φ k
  DyadicTreeCompiler.localOutput T.size T

/-- The actual compiled normalized circuit uses the stated numeric output. -/
theorem circuit_output_val
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).output.val = sourceOutputAddress order φ k := by
  exact DyadicTreeCompiler.compileWith_output_val
    (totalTree order φ k).size (totalTree order φ k) le_rfl

/-- The allocated gate count is the explicit power-of-two dyadic budget. -/
@[simp] theorem circuit_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).gateCount =
      DyadicTreeCompiler.budget (totalTree order φ k).size
        (totalTree order φ k).depth := rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO
