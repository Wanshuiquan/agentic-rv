module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionWordFamily
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationWordFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.RationalOperations
open RV.Extensions Structured
open Formula Formula.BoundedWordFamily
noncomputable section
variable {σ : Vocabulary} {n v : Nat} {V : Type}

/-- The concrete word operations consumed by the normalized rational and
polynomial compiler. Both fields are actual descriptor families with total
zero-padded output queries and exact natural-number semantics. -/
def operations (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    Operations (n:=n) order vars where
  add := AdditionWordFamily.add order vars
  add_value := AdditionWordFamily.add_value order vars
  mul := MultiplicationWordFamily.mul order vars
  mul_value := MultiplicationWordFamily.mul_value order vars

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.RationalOperations
