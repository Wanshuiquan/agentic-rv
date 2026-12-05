module
public import Extensions.UniformTC0.Routes.Formula.BoundedWordFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.BoundedWordFamily
open RV.Extensions Structured Machines RefEnvironmentMachine Arithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

/-- Interface consumed by rational syntax recursion. The closed endpoint must
supply the concrete adder and multiplier descriptors in these fields. -/
structure Operations (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) where
  add {a b : Env σ n V → Nat} (L : Word order vars a) (R : Word order vars b) :
    Word order vars (fun s => Structured.Arithmetic.additionWidth (a s) (b s))
  add_value : ∀ {a b : Env σ n V → Nat} (L : Word order vars a) (R : Word order vars b)
    (s : Env σ n V) (input : Fin (Layout.width σ n s.level) → Bool),
    ((add L R).toWord order vars s).value input =
      (L.toWord order vars s).value input+(R.toWord order vars s).value input
  mul {k : Env σ n V → Nat}
    (L R : Word order vars (fun s => 2^(k s))) :
    Word order vars (fun s => DyadicExplicitMultiplication.outputWidth (k s))
  mul_value : ∀ {k : Env σ n V → Nat} (L R : Word order vars (fun s => 2^(k s)))
    (s : Env σ n V) (input : Fin (Layout.width σ n s.level) → Bool),
    ((mul L R).toWord order vars s).value input =
      (L.toWord order vars s).value input*(R.toWord order vars s).value input

end
end RV.Extensions.UniformTC0.Routes.Formula.BoundedWordFamily
