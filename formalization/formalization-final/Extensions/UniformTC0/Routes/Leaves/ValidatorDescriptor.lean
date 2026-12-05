module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorAllCells

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptor

open Model
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Leaves

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- The five completed non-arithmetic validator roots. -/
inductive Block where
  | allCells | uniqueQuery | nonempty | rowOwner | queryActive
deriving DecidableEq

instance : Fintype Block :=
  Fintype.ofList [.allCells, .uniqueQuery, .nonempty, .rowOwner, .queryActive]
    (by intro b; cases b <;> simp)

def root : Block →
    Sum (ValidatorDescriptorAllCells.Node σ n (Layout.capacity k))
      (ValidatorDescriptorSimple.Node σ n (Layout.capacity k))
  | .allCells => .inl .root
  | .uniqueQuery => .inr .uniqueRoot
  | .nonempty => .inr .nonemptyRoot
  | .rowOwner => .inr .rowRel
  | .queryActive => .inr .activeRoot

def realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Sum (ValidatorDescriptorAllCells.Node σ n (Layout.capacity k))
      (ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) →
        ThresholdCircuit (Layout.width σ n k)
  | .inl d => ValidatorDescriptorAllCells.realize order d
  | .inr d => ValidatorDescriptorSimple.realize order d

def blockTree (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Block → ThresholdCircuit (Layout.width σ n k)
  | .allCells => ValidatorExplicit.allCellsCanonical order
  | .uniqueQuery => ValidatorExplicit.uniqueQuery order
  | .nonempty => ValidatorExplicit.nonempty order
  | .rowOwner => ValidatorExplicit.rowOwner order
  | .queryActive => ValidatorExplicit.queryActive order

/-- Root selection is exact for every completed validator block. -/
@[simp] theorem realize_root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (b : Block) : realize order (root (σ := σ) (n := n) (k := k) b) = blockTree order b := by
  cases b <;> rfl

/-- Every all-cells transition reconstructs its original constructor. -/
theorem allCells_transition_correct
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) :
    ValidatorDescriptorAllCells.realize order d =
      ValidatorDescriptorAllCells.transition order d :=
  ValidatorDescriptorAllCells.transition_correct order d

/-- Every transition in the remaining four blocks reconstructs its original
constructor, including arity, cutoff, input coordinate, and selected child. -/
theorem simple_transition_correct
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) :
    ValidatorDescriptorSimple.realize order d =
      ValidatorDescriptorSimple.transition order d :=
  ValidatorDescriptorSimple.transition_correct order d

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptor
