module
public import Extensions.UniformTC0.Routes.LIA.AffineCongruenceFamily
public import Extensions.UniformTC0.Routes.LIA.IntegerValidatorFamily
public import Extensions.UniformTC0.Routes.Formula.PolynomialAtomFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.ActualEndpoint
open RV.Extensions Structured
open RV.Extensions.UniformTC0.LIA
open Formula Model
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

/-- All concrete LIA leaves: the real polynomial/database implementation for
comparisons and database atoms, plus the actual finite-residue implementation
for affine congruence atoms. -/
def leaves
    (Ops : {V : Type} → {v : Nat} → (vars : Fin v ≃ V) →
      BoundedWordFamily.Operations (n := n) order vars) :
    FormulaDescriptor.Leaves order n 0 1 :=
  AtomTransport.leaves order
    (PolynomialAtomFamily.leaves order Ops 0 1)
    (AffineCongruenceFamily.leaves order 0 1)

theorem leaves_correct
    (Ops : {V : Type} → {v : Nat} → (vars : Fin v ≃ V) →
      BoundedWordFamily.Operations (n := n) order vars) :
    FormulaDescriptor.Correct order 0 1 (leaves order Ops) :=
  AtomTransport.leaves_correct order
    (PolynomialAtomFamily.leaves order Ops 0 1)
    (PolynomialAtomFamily.leaves_correct order Ops 0 1)
    (AffineCongruenceFamily.leaves order 0 1)

/-- The unchanged normalized integer language endpoints, conditional only on
the reusable actual packed-word operations and real-layout validator. -/
theorem originalEndpoints
    (Ops : {V : Type} → {v : Nat} → (vars : Fin v ≃ V) →
      BoundedWordFamily.Operations (n := n) order vars)
    (V : PolynomialFormulaEndpoint.Validator order n)
    (φ : EmbeddedFormula σ (Fin n)) :
    Model.InBinaryDirectConnectionUniformTC0 (NormalizedIntegerLanguage order φ) ∧
    Model.RandomAccess.InStandardDLogTimeUniformTC0
      (NormalizedIntegerLanguage order φ) :=
  FormulaEndpoint.originalEndpoints order (leaves order Ops) (leaves_correct order Ops)
    (IntegerValidatorFamily.validator order V) φ

end
end RV.Extensions.UniformTC0.Routes.LIA.ActualEndpoint
