module

public import Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptor
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionSourceDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptorAddition

open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Arithmetic
open ArithmeticSourceDescriptor
open RationalDescriptor

noncomputable section

/-- Any exact rational-equality descriptor can be used directly as a leaf
system for the explicit addition descriptor. Invalid slots are rejected by
`child?`; valid slots use the already proved total child transition. -/
def system {inputWidth k : Nat} (I : Inputs inputWidth k) :
    AdditionSourceDescriptor.System inputWidth where
  State := Node inputWidth k
  realize := realize I
  arity := arity
  cutoff := cutoff
  tag := nodeTag
  child? := fun d slot => if h : slot < arity d then some (child I d slot) else none
  arity_realize := arity_realize I
  cutoff_realize := cutoff_realize I
  tag_realize := tag_realize I
  child_some_lt := by
    intro d slot next h
    split at h
    · assumption
    · contradiction
  child_realize := by
    intro d slot next h
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      subst next
      exact child_realize I d ⟨slot, hs⟩
    next => contradiction

@[simp] theorem system_root_realize {inputWidth k : Nat} (I : Inputs inputWidth k) :
    (system I).realize (.root : Node inputWidth k) =
      SignedRationalSource.equality (leftBits I) (rightBits I) :=
  RationalDescriptor.realize_root_eq I

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.RationalDescriptorAddition
