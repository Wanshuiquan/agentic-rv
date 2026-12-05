module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorQueryDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorSimple

open Structured Layout Model ThresholdCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Leaves

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- Finite-control descriptors for the four non-arithmetic validator blocks.
The indices are data coordinates; the constructor set is fixed. -/
inductive Node (σ : Vocabulary) (n N : Nat) where
  | uniqueRoot | uniqueAtLeast | uniqueAtMostNeg | uniqueAtMost
  | queryInput (i : Fin N)
  | nonemptyRoot | timestampInput (i : Fin N)
  | rowRel | rowI (ri : Fin (Fintype.card σ.Rel))
  | rowJ (ri : Fin (Fintype.card σ.Rel)) (i : Fin N)
  | rowAt (ri : Fin (Fintype.card σ.Rel)) (i j : Fin N)
  | rowPresenceNeg (ri : Fin (Fintype.card σ.Rel)) (i j : Fin N)
  | rowPresence (ri : Fin (Fintype.card σ.Rel)) (i j : Fin N)
  | activeRoot | activeAt (i : Fin N)

def arity : Node σ n N → Nat
  | .uniqueRoot => 2
  | .uniqueAtLeast => N
  | .uniqueAtMostNeg => 1
  | .uniqueAtMost => N
  | .queryInput _ => 0
  | .nonemptyRoot => N
  | .timestampInput _ => 0
  | .rowRel => Fintype.card σ.Rel
  | .rowI _ => N
  | .rowJ _ _ => N
  | .rowAt _ _ _ => 2
  | .rowPresenceNeg _ _ _ => 1
  | .rowPresence _ _ _ => 0
  | .activeRoot => N
  | .activeAt _ => 2

def cutoff : Node σ n N → Nat
  | .uniqueRoot => 2
  | .uniqueAtLeast => 1
  | .uniqueAtMostNeg => 0
  | .uniqueAtMost => 2
  | .queryInput _ => 0
  | .nonemptyRoot => 1
  | .timestampInput _ => 0
  | .rowRel => Fintype.card σ.Rel
  | .rowI _ => N
  | .rowJ _ _ => N
  | .rowAt _ _ _ => 1
  | .rowPresenceNeg _ _ _ => 0
  | .rowPresence _ _ _ => 0
  | .activeRoot => 1
  | .activeAt _ => 2

def children : (d : Node σ n N) → Fin (arity d) → Node σ n N
  | .uniqueRoot => ![.uniqueAtLeast, .uniqueAtMostNeg]
  | .uniqueAtLeast => fun i => .queryInput i
  | .uniqueAtMostNeg => fun _ => .uniqueAtMost
  | .uniqueAtMost => fun i => .queryInput i
  | .queryInput _ => Fin.elim0
  | .nonemptyRoot => fun i => .timestampInput i
  | .timestampInput _ => Fin.elim0
  | .rowRel => fun ri => .rowI ri
  | .rowI ri => fun i => .rowJ ri i
  | .rowJ ri i => fun j => .rowAt ri i j
  | .rowAt ri i j => ![.rowPresenceNeg ri i j, .timestampInput i]
  | .rowPresenceNeg ri i j => fun _ => .rowPresence ri i j
  | .rowPresence _ _ _ => Fin.elim0
  | .activeRoot => fun i => .activeAt i
  | .activeAt i => ![.queryInput i, .timestampInput i]

def headKind (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (d : Node σ n (capacity k)) → GateKind (width σ n k)
  | .uniqueRoot => .threshold 2
  | .uniqueAtLeast => .threshold 1
  | .uniqueAtMostNeg => .neg
  | .uniqueAtMost => .threshold 2
  | .queryInput i => .input (rank (wireAddress order (.inr (.inr (.inr i)))))
  | .nonemptyRoot => .threshold 1
  | .timestampInput i => .input (rank (wireAddress order (.inl i)))
  | .rowRel => .threshold (Fintype.card σ.Rel)
  | .rowI _ => .threshold (capacity k)
  | .rowJ _ _ => .threshold (capacity k)
  | .rowAt _ _ _ => .threshold 1
  | .rowPresenceNeg _ _ _ => .neg
  | .rowPresence ri i j =>
      .input (rank (wireAddress order (.inr (.inr (.inl ⟨order ri, i, j⟩)))))
  | .activeRoot => .threshold 1
  | .activeAt _ => .threshold 2

def realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Node σ n (capacity k) → ThresholdCircuit (width σ n k)
  | .uniqueRoot => ValidatorExplicit.uniqueQuery order
  | .uniqueAtLeast => .threshold (capacity k) 1 fun i =>
      ValidatorExplicit.inputWire order (.inr (.inr (.inr i)))
  | .uniqueAtMostNeg => .neg (.threshold (capacity k) 2 fun i =>
      ValidatorExplicit.inputWire order (.inr (.inr (.inr i))))
  | .uniqueAtMost => .threshold (capacity k) 2 fun i =>
      ValidatorExplicit.inputWire order (.inr (.inr (.inr i)))
  | .queryInput i => ValidatorExplicit.inputWire order (.inr (.inr (.inr i)))
  | .nonemptyRoot => ValidatorExplicit.nonempty order
  | .timestampInput i => ValidatorExplicit.inputWire order (.inl i)
  | .rowRel => ValidatorExplicit.rowOwner order
  | .rowI ri => andMany fun i : Fin (capacity k) =>
      andMany fun j : Fin (capacity k) => ValidatorExplicit.rowOwnerAt order (order ri) i j
  | .rowJ ri i => andMany fun j : Fin (capacity k) =>
      ValidatorExplicit.rowOwnerAt order (order ri) i j
  | .rowAt ri i j => ValidatorExplicit.rowOwnerAt order (order ri) i j
  | .rowPresenceNeg ri i j =>
      .neg (ValidatorExplicit.inputWire order (.inr (.inr (.inl ⟨order ri, i, j⟩))))
  | .rowPresence ri i j =>
      ValidatorExplicit.inputWire order (.inr (.inr (.inl ⟨order ri, i, j⟩)))
  | .activeRoot => ValidatorExplicit.queryActive order
  | .activeAt i => and2 (ValidatorExplicit.inputWire order (.inr (.inr (.inr i))))
      (ValidatorExplicit.inputWire order (.inl i))

/-- Rebuild one source constructor from the finite transition table. -/
def transition (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (d : Node σ n (capacity k)) → ThresholdCircuit (width σ n k)
  | .uniqueRoot => .threshold 2 2 (fun i => realize order (children .uniqueRoot i))
  | .uniqueAtLeast => .threshold (capacity k) 1
      (fun i => realize order (children .uniqueAtLeast i))
  | .uniqueAtMostNeg => .neg (realize order (children .uniqueAtMostNeg ⟨0, by simp [arity]⟩))
  | .uniqueAtMost => .threshold (capacity k) 2
      (fun i => realize order (children .uniqueAtMost i))
  | .queryInput i => .input (rank (wireAddress order (.inr (.inr (.inr i)))))
  | .nonemptyRoot => .threshold (capacity k) 1
      (fun i => realize order (children .nonemptyRoot i))
  | .timestampInput i => .input (rank (wireAddress order (.inl i)))
  | .rowRel => .threshold (Fintype.card σ.Rel) (Fintype.card σ.Rel)
      (fun i => realize order (children .rowRel i))
  | .rowI ri => .threshold (capacity k) (capacity k)
      (fun i => realize order (children (.rowI ri) i))
  | .rowJ ri i => .threshold (capacity k) (capacity k)
      (fun j => realize order (children (.rowJ ri i) j))
  | .rowAt ri i j => .threshold 2 1
      (fun q => realize order (children (.rowAt ri i j) q))
  | .rowPresenceNeg ri i j =>
      .neg (realize order (children (.rowPresenceNeg ri i j) ⟨0, by simp [arity]⟩))
  | .rowPresence ri i j =>
      .input (rank (wireAddress order (.inr (.inr (.inl ⟨order ri, i, j⟩)))))
  | .activeRoot => .threshold (capacity k) 1
      (fun i => realize order (children .activeRoot i))
  | .activeAt i => .threshold 2 2
      (fun q => realize order (children (.activeAt i) q))

/-- Constructor tags, arities, cutoffs, direct input coordinates and selected
children all reconstruct the original source node. -/
theorem transition_correct (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ n (capacity k)) : realize order d = transition order d := by
  cases d <;> simp [realize, transition, children,
    ValidatorExplicit.uniqueQuery, ValidatorExplicit.nonempty,
    ValidatorExplicit.rowOwner, ValidatorExplicitLoops.rowOwners,
    ValidatorExplicit.rowOwnerAt, ValidatorExplicit.queryActive,
    ValidatorExplicit.inputWire, andMany, orMany, and2, or2]
  all_goals try { funext q; fin_cases q <;> rfl }

@[simp] theorem realize_uniqueRoot
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    realize (n := n) (k := k) order (.uniqueRoot) = ValidatorExplicit.uniqueQuery order := rfl

@[simp] theorem realize_nonemptyRoot
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    realize (n := n) (k := k) order (.nonemptyRoot) = ValidatorExplicit.nonempty order := rfl

@[simp] theorem realize_rowRel
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    realize (n := n) (k := k) order (.rowRel) = ValidatorExplicit.rowOwner order := rfl

@[simp] theorem realize_activeRoot
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    realize (n := n) (k := k) order (.activeRoot) = ValidatorExplicit.queryActive order := rfl

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorSimple
