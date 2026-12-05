module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionSourceDescriptor
public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ValueRefDescriptor
open RV.Extensions Structured ThresholdCircuit ArithmeticSourceDescriptor
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- Every query-time bit is a parallel one-hot selection of physical bits. -/
inductive Node (σ : Vocabulary) (n k : Nat) where
  | input (index : Fin (Layout.width σ n k))
  | query (bit : RatWire (Layout.capacity k))
  | selected (bit : RatWire (Layout.capacity k)) (time : Fin (Layout.capacity k))
  | selector (time : Fin (Layout.capacity k))
  | timestamp (bit : RatWire (Layout.capacity k)) (time : Fin (Layout.capacity k))

def root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (Layout.capacity k)) (b : RatWire (Layout.capacity k)) : Node σ n k :=
  match r with
  | .inl c => .input (Layout.rank (Layout.wireAddress order (.inr (.inl (c,b)))))
  | .inr _ => .query b

def realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Node σ n k → ThresholdCircuit (Layout.width σ n k)
  | .input i => .input i
  | .query b => Leaves.ValidatorExplicit.refBit order (.inr ()) b
  | .selected b i => and2
      (Leaves.ValidatorExplicit.inputWire order (.inr (.inr (.inr i))))
      (Leaves.ValidatorExplicit.inputWire order (.inr (.inl (.inl i,b))))
  | .selector i => Leaves.ValidatorExplicit.inputWire order (.inr (.inr (.inr i)))
  | .timestamp b i => Leaves.ValidatorExplicit.inputWire order (.inr (.inl (.inl i,b)))

def arity : Node σ n k → Nat
  | .query _ => Layout.capacity k
  | .selected _ _ => 2
  | _ => 0

def cutoff : Node σ n k → Nat
  | .query _ => 1
  | .selected _ _ => 2
  | _ => 0

def tag : Node σ n k → Tag
  | .query _ | .selected _ _ => .threshold
  | _ => .input

def children : (d : Node σ n k) → Fin (arity d) → Node σ n k
  | .query b => fun i => .selected b i
  | .selected b i => ![.selector i, .timestamp b i]
  | .input _ | .selector _ | .timestamp _ _ => Fin.elim0

@[simp] theorem arity_realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ n k) : ArithmeticSourceDescriptor.arity (realize order d) = arity d := by
  cases d <;> rfl
@[simp] theorem cutoff_realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ n k) : ArithmeticSourceDescriptor.cutoff (realize order d) = cutoff d := by
  cases d <;> rfl
@[simp] theorem tag_realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ n k) : ArithmeticSourceDescriptor.tag (realize order d) = tag d := by
  cases d <;> rfl

theorem child_realize (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : Node σ n k) (i : Fin (arity d)) :
    ArithmeticSourceDescriptor.child (realize order d)
      ⟨i.val, by rw [arity_realize]; exact i.isLt⟩ = realize order (children d i) := by
  cases d with
  | query b => rfl
  | selected b j => fin_cases i <;> rfl
  | input _ | selector _ | timestamp _ _ => exact Fin.elim0 i

def child? (d : Node σ n k) (slot : Nat) : Option (Node σ n k) :=
  if h : slot < arity d then some (children d ⟨slot,h⟩) else none

def system (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    AdditionSourceDescriptor.System (Layout.width σ n k) where
  State := Node σ n k
  realize := realize order
  arity := arity
  cutoff := cutoff
  tag := tag
  child? := child?
  arity_realize := arity_realize order
  cutoff_realize := cutoff_realize order
  tag_realize := tag_realize order
  child_some_lt := by
    intro u i v h
    unfold child? at h
    split at h <;> simp_all
  child_realize := by
    intro u i v h
    unfold child? at h
    split at h
    next hi =>
      simp only [Option.some.injEq] at h
      subst v
      exact child_realize order u ⟨i,hi⟩
    next hi => simp at h

@[simp] theorem realize_root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (Layout.capacity k)) (b : RatWire (Layout.capacity k)) :
    realize order (root order r b) = Leaves.ValidatorExplicit.refBit order r b := by
  cases r <;> rfl

theorem eval_root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (Layout.capacity k)) (b : RatWire (Layout.capacity k))
    (bits : Fin (Layout.width σ n k) → Bool) :
    (realize order (root order r b)).eval bits =
      (Structured.refBitCircuit r b).eval (Layout.project order bits) := by
  rw [realize_root, Leaves.ValidatorExplicit.eval_refBit_project]

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.ValueRefDescriptor
