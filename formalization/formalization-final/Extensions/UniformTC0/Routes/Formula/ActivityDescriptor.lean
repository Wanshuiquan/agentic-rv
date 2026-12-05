module
public import Extensions.UniformTC0.Routes.Formula.OccurrenceSlotQuery
public import Extensions.UniformTC0.Routes.Formula.ExplicitStructuredFO
public import Extensions.UniformTC0.Routes.Arithmetic.ValueRefDescriptorQuery

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.ActivityDescriptor
open RV.Extensions Structured ThresholdCircuit
open Arithmetic.ArithmeticSourceDescriptor
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

inductive Node (σ : Vocabulary) (k : Nat) where
  | falsity
  | time (i : Fin (Layout.capacity k))
  | both (r : Fin (Fintype.card σ.Rel)) (i j : Fin (Layout.capacity k))
  | row (r : Fin (Fintype.card σ.Rel)) (i j : Fin (Layout.capacity k))

def realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Node σ k → ThresholdCircuit (Layout.width σ n k)
  | .falsity => .const false
  | .time i => Leaves.ValidatorExplicit.inputWire order (.inl i)
  | .both r i j => and2 (Leaves.ValidatorExplicit.inputWire order (.inl i))
      (Leaves.ValidatorExplicit.inputWire order (.inr (.inr (.inl ⟨order r,i,j⟩))))
  | .row r i j => Leaves.ValidatorExplicit.inputWire order (.inr (.inr (.inl ⟨order r,i,j⟩)))

def arity : Node σ k → Nat
  | .both _ _ _ => 2 | _ => 0

def children : (d : Node σ k) → Fin (arity d) → Node σ k
  | .both r i j => ![.time i,.row r i j]
  | .falsity | .time _ | .row _ _ _ => Fin.elim0

@[simp] theorem arity_realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ k) : Arithmetic.ArithmeticSourceDescriptor.arity (realize (n := n) order d) = arity d := by
  cases d <;> rfl

theorem child_realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ k) (i : Fin (arity d)) :
    Arithmetic.ArithmeticSourceDescriptor.child (realize (n := n) order d)
      ⟨i.val, by rw [arity_realize]; exact i.isLt⟩ = realize order (children d i) := by
  cases d with
  | both r j l => fin_cases i <;> rfl
  | falsity | time _ | row _ _ _ => exact Fin.elim0 i

/-- Both active-domain and data-only activity use the same source nodes. -/
def root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (dataOnly : Bool)
    (s : Fin (ExplicitOccurrenceSlots.slotCount σ (Layout.capacity k))) : Node σ k :=
  if h : s.val < Layout.capacity k then
    if dataOnly then .falsity else .time ⟨s.val,h⟩
  else
    let p := ExplicitOccurrenceSlots.unrankData s (Nat.le_of_not_gt h)
    if p.2.2.2.val < σ.arity (order p.1) then .both p.1 p.2.1 p.2.2.1 else .falsity

theorem eval_root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (dataOnly : Bool)
    (s : Fin (ExplicitOccurrenceSlots.slotCount σ (Layout.capacity k)))
    (bits : Fin (Layout.width σ n k) → Bool) :
    (realize order (root order dataOnly s)).eval bits =
      (if dataOnly then ExplicitRelationalLeaves.dataActiveCircuit (n := n) order s
        else ExplicitStructuredFO.activeCircuit order s).eval (Layout.project order bits) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : s.val < Layout.capacity k
  · cases dataOnly <;> simp [root, h, realize, ExplicitRelationalLeaves.dataActiveCircuit,
      ExplicitStructuredFO.activeCircuit, timeMaskCircuit,
      Leaves.ValidatorExplicit.eval_inputWire_structured] <;> try rfl
  · cases dataOnly <;> simp only [root, h, ↓reduceDIte, Bool.false_eq_true,
      ↓reduceIte, ExplicitRelationalLeaves.dataActiveCircuit,
      ExplicitStructuredFO.activeCircuit]
    all_goals split <;> simp [realize, timeMaskCircuit, rowMaskCircuit,
      Leaves.ValidatorExplicit.eval_inputWire_structured] <;> try rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.ActivityDescriptor
