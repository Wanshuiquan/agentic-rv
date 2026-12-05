module

public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect
public import Extensions.UniformTC0.Routes.Formula.TreeCompilerBounds

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open RV.Extensions
open Arithmetic.ArithmeticSourceDescriptor
noncomputable section
variable {S : Type} {m n : Nat}

theorem source_arity_le_size (C : ThresholdCircuit n) : arity C ≤ C.size := by
  cases C with
  | input i => simp [arity]
  | const b => simp [arity]
  | neg C => simp [arity, ThresholdCircuit.size]
  | threshold a t cs => exact TreeCompiler.threshold_arity_le_size a t cs

theorem source_child_size_le (C : ThresholdCircuit n) (i : Fin (arity C)) :
    (child C i).size ≤ C.size := by
  cases C with
  | input j => exact Fin.elim0 i
  | const b => exact Fin.elim0 i
  | neg C => simp [child, ThresholdCircuit.size]
  | threshold a t cs => exact FixedDyadicCompiler.child_size_le cs i

/-- Restrict a descriptor's semantic relation to a fixed circuit-size allowance.
This is closed under actual child transitions and supplies radix separation. -/
def SourceContract.bounded (D : Descriptor S m) (H : SourceContract D n)
    (allowance : Nat) : SourceContract D n where
  Related C s := H.Related C s ∧ C.size ≤ allowance ∧ allowance+1 ≤ 2^D.exponent s
  tag h := H.tag h.1
  arity h := H.arity h.1
  cutoff h := H.cutoff h.1
  input h := H.input h.1
  constant h := H.constant h.1
  child h i := ⟨H.child h.1 i, (source_child_size_le _ i).trans h.2.1,
    by rw [H.exponent_child h.1 i]; exact h.2.2⟩
  exponent_child h i := H.exponent_child h.1 i

theorem SourceContract.bounded_arity (D : Descriptor S m) (H : SourceContract D n)
    (allowance : Nat) {C : ThresholdCircuit n} {s : S}
    (h : (H.bounded D allowance).Related C s) : Arithmetic.ArithmeticSourceDescriptor.arity C < 2^D.exponent s := by
  have hr := h.2.2
  exact lt_of_le_of_lt ((source_arity_le_size C).trans h.2.1) (by omega)

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
