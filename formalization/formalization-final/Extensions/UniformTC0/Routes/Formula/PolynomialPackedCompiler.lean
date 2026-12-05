module
public import Extensions.UniformTC0.Routes.Formula.PolynomialPackedLeaves

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
open RV.Extensions Structured RefEnvironmentMachine Arithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def compile (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat) :
    Poly V → Packed (n := n) order vars
  | .var x => varLeaf order vars a b x
  | .const r => constant order vars a b r
  | .add p q => add order vars O (compile O a b p) (compile O a b q)
  | .sub p q => sub order vars O (compile O a b p) (compile O a b q)
  | .mul p q => mul order vars O (compile O a b p) (compile O a b q)

theorem compile_values (O : BoundedWordFamily.Operations (n := n) order vars)
    (a b : Nat) (p : Poly V) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    values (toPacked order vars (compile order vars O a b p) s) bits =
      values (PolynomialSource.compile (fun x => PolynomialSource.ofValueRef (s.value x))
        (PolynomialSource.constant _) p) (Layout.project order bits) := by
  induction p with
  | var x => exact variable_values order vars a b x s bits
  | const r => exact constant_values order vars a b r s bits _
  | add p q hp hq => simp only [compile,PolynomialSource.compile,add_values,values_add,hp,hq]
  | sub p q hp hq => simp only [compile,PolynomialSource.compile,sub,PolynomialSource.Packed.sub,
      add_values,values_add,neg_values,values_neg,hp,hq]
  | mul p q hp hq => simp only [compile,PolynomialSource.compile,mul_values,values_mul,hp,hq]
end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
