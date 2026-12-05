module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorSimple

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorAllCells

open Structured Layout Model ThresholdCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Leaves

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- Fixed constructor set for the padded all-cells block. Dynamic coordinates
are stored as numeric indices; they do not change the control graph. -/
inductive Node (σ : Vocabulary) (n N : Nat) where
  | root | rest | timestamps | relations | relationI (ri : Fin (Fintype.card σ.Rel))
  | relationJ (ri : Fin (Fintype.card σ.Rel)) (i : Fin N)
  | relationArg (ri : Fin (Fintype.card σ.Rel)) (i j : Fin N)
  | free
  | cell (c : RatCell σ n N)
  | denomOr (c : RatCell σ n N)
  | denomInput (c : RatCell σ n N) (b : Fin N)
  | signOr (c : RatCell σ n N)
  | signNeg (c : RatCell σ n N)
  | signInput (c : RatCell σ n N)
  | numeratorOr (c : RatCell σ n N)
  | numeratorInput (c : RatCell σ n N) (b : Fin N)
  | trueLeaf

def arity : Node σ n N → Nat
  | .root | .rest | .cell _ | .signOr _ => 2
  | .timestamps | .denomOr _ | .numeratorOr _ => N
  | .relations => Fintype.card σ.Rel
  | .relationI _ | .relationJ _ _ => N
  | .relationArg _ _ _ => argumentSlots σ
  | .free => n
  | .signNeg _ => 1
  | .denomInput _ _ | .signInput _ | .numeratorInput _ _ | .trueLeaf => 0

/-- Threshold cutoff of each constructor; non-threshold nodes use zero. -/
def cutoff : Node σ n N → Nat
  | .root | .rest | .cell _ => 2
  | .timestamps => N
  | .relations => Fintype.card σ.Rel
  | .relationI _ | .relationJ _ _ => N
  | .relationArg _ _ _ => argumentSlots σ
  | .free => n
  | .denomOr _ | .signOr _ | .numeratorOr _ => 1
  | .signNeg _ | .denomInput _ _ | .signInput _ | .numeratorInput _ _ |
      .trueLeaf => 0

def children (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : (d : Node σ n N) → Fin (arity d) → Node σ n N
  | .root => ![.timestamps, .rest]
  | .rest => ![.relations, .free]
  | .timestamps => fun i => .cell (.inl i)
  | .relations => fun ri => .relationI ri
  | .relationI ri => fun i => .relationJ ri i
  | .relationJ ri i => fun j => .relationArg ri i j
  | .relationArg ri i j => fun a =>
      if ha : a.val < σ.arity (order ri) then
        .cell (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
      else .trueLeaf
  | .free => fun v => .cell (.inr (.inr v))
  | .cell c => ![.denomOr c, .signOr c]
  | .denomOr c => fun b => .denomInput c b
  | .denomInput _ _ => Fin.elim0
  | .signOr c => ![.signNeg c, .numeratorOr c]
  | .signNeg c => fun _ => .signInput c
  | .signInput _ => Fin.elim0
  | .numeratorOr c => fun b => .numeratorInput c b
  | .numeratorInput _ _ => Fin.elim0
  | .trueLeaf => Fin.elim0

def realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Node σ n (capacity k) → ThresholdCircuit (width σ n k)
  | .root => ValidatorExplicit.allCellsCanonical order
  | .rest => and2
      (andMany fun ri : Fin (Fintype.card σ.Rel) =>
        andMany fun i : Fin (capacity k) => andMany fun j : Fin (capacity k) =>
          andMany fun a : Fin (argumentSlots σ) =>
            if ha : a.val < σ.arity (order ri) then
              ValidatorExplicit.cellCanonical order
                (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
            else .const true)
      (andMany fun v : Fin n => ValidatorExplicit.cellCanonical order (.inr (.inr v)))
  | .timestamps => andMany fun i : Fin (capacity k) =>
      ValidatorExplicit.cellCanonical order (.inl i)
  | .relations => andMany fun ri : Fin (Fintype.card σ.Rel) =>
      andMany fun i : Fin (capacity k) => andMany fun j : Fin (capacity k) =>
        andMany fun a : Fin (argumentSlots σ) =>
          if ha : a.val < σ.arity (order ri) then
            ValidatorExplicit.cellCanonical order
              (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
          else .const true
  | .relationI ri => andMany fun i : Fin (capacity k) =>
      andMany fun j : Fin (capacity k) => andMany fun a : Fin (argumentSlots σ) =>
        if ha : a.val < σ.arity (order ri) then
          ValidatorExplicit.cellCanonical order
            (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
        else .const true
  | .relationJ ri i => andMany fun j : Fin (capacity k) =>
      andMany fun a : Fin (argumentSlots σ) =>
        if ha : a.val < σ.arity (order ri) then
          ValidatorExplicit.cellCanonical order
            (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
        else .const true
  | .relationArg ri i j => andMany fun a : Fin (argumentSlots σ) =>
      if ha : a.val < σ.arity (order ri) then
        ValidatorExplicit.cellCanonical order
          (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
      else .const true
  | .free => andMany fun v : Fin n => ValidatorExplicit.cellCanonical order (.inr (.inr v))
  | .cell c => ValidatorExplicit.cellCanonical order c
  | .denomOr c => orMany fun b : Fin (capacity k) =>
      ValidatorExplicit.inputWire order (.inr (.inl (c, .inr (.inr b))))
  | .denomInput c b =>
      ValidatorExplicit.inputWire order (.inr (.inl (c, .inr (.inr b))))
  | .signOr c => or2 (.neg (ValidatorExplicit.inputWire order (.inr (.inl (c, .inl ())))))
      (orMany fun b : Fin (capacity k) =>
        ValidatorExplicit.inputWire order (.inr (.inl (c, .inr (.inl b)))))
  | .signNeg c => .neg (ValidatorExplicit.inputWire order (.inr (.inl (c, .inl ()))))
  | .signInput c => ValidatorExplicit.inputWire order (.inr (.inl (c, .inl ())))
  | .numeratorOr c => orMany fun b : Fin (capacity k) =>
      ValidatorExplicit.inputWire order (.inr (.inl (c, .inr (.inl b))))
  | .numeratorInput c b =>
      ValidatorExplicit.inputWire order (.inr (.inl (c, .inr (.inl b))))
  | .trueLeaf => .const true

/-- Rebuild exactly one constructor from the descriptor transition. -/
def transition (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (d : Node σ n (capacity k)) → ThresholdCircuit (width σ n k)
  | .root => .threshold 2 2 (fun q => realize order (children order .root q))
  | .rest => .threshold 2 2 (fun q => realize order (children order .rest q))
  | .timestamps => .threshold (capacity k) (capacity k)
      (fun i => realize order (children order .timestamps i))
  | .relations => .threshold (Fintype.card σ.Rel) (Fintype.card σ.Rel)
      (fun ri => realize order (children order .relations ri))
  | .relationI ri => .threshold (capacity k) (capacity k)
      (fun i => realize order (children order (.relationI ri) i))
  | .relationJ ri i => .threshold (capacity k) (capacity k)
      (fun j => realize order (children order (.relationJ ri i) j))
  | .relationArg ri i j => .threshold (argumentSlots σ) (argumentSlots σ)
      (fun a => realize order (children order (.relationArg ri i j) a))
  | .free => .threshold n n (fun v => realize order (children order .free v))
  | .cell c => .threshold 2 2 (fun q => realize order (children order (.cell c) q))
  | .denomOr c => .threshold (capacity k) 1
      (fun b => realize order (children order (.denomOr c) b))
  | .denomInput c b =>
      ValidatorExplicit.inputWire order (.inr (.inl (c, .inr (.inr b))))
  | .signOr c => .threshold 2 1 (fun q => realize order (children order (.signOr c) q))
  | .signNeg c => .neg (realize order (children order (.signNeg c) ⟨0, by simp [arity]⟩))
  | .signInput c => ValidatorExplicit.inputWire order (.inr (.inl (c, .inl ())))
  | .numeratorOr c => .threshold (capacity k) 1
      (fun b => realize order (children order (.numeratorOr c) b))
  | .numeratorInput c b =>
      ValidatorExplicit.inputWire order (.inr (.inl (c, .inr (.inl b))))
  | .trueLeaf => .const true

/-- All five loop levels, the padded-argument branch, canonical-cell
constructors and exact direct input coordinates agree with the source tree. -/
theorem transition_correct (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ n (capacity k)) : realize order d = transition order d := by
  cases d <;> simp [realize, transition, children,
    ValidatorExplicit.allCellsCanonical, ValidatorExplicitLoops.allCells,
    ValidatorExplicit.cellCanonical, ValidatorExplicit.inputWire,
    andMany, orMany, and2, or2]
  case relationArg ri i j =>
    funext a
    by_cases h : a.val < σ.arity (order ri)
    · simp [children, realize, h]
    · simp [children, realize, h]
  all_goals try { funext q; fin_cases q <;> rfl }

@[simp] theorem realize_root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    realize (n := n) (k := k) order .root = ValidatorExplicit.allCellsCanonical order := rfl

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorAllCells
