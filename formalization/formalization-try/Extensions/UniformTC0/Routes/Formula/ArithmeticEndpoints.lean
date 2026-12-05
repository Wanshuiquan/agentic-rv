module
public import Extensions.UniformTC0.Routes.Formula.PolynomialAtomFamily
public import Extensions.UniformTC0.Routes.Formula.PolynomialTemporalEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.ArithmeticEndpoints
open RV.Extensions Structured Model
noncomputable section
variable {σ : Vocabulary} {n : Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
variable (Ops : {V : Type} → {v : Nat} → (vars : Fin v ≃ V) →
  BoundedWordFamily.Operations (n := n) order vars)
variable (validator : PolynomialFormulaEndpoint.Validator order n)

include Ops validator

/-- Full original FO semantics, after substituting the actual polynomial and
relational leaf compiler. Only the arithmetic primitive implementation and
legality family remain parameters of this assembly lemma. -/
theorem foEndpoints (φ : FOFormula σ (Fin n)) :
    InBinaryDirectConnectionUniformTC0 (NRA.NormalizedFORealLanguage order φ) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (NRA.NormalizedFORealLanguage order φ) :=
  PolynomialFormulaEndpoint.originalEndpoints order (PolynomialAtomFamily.leaves order Ops 0 1)
    (PolynomialAtomFamily.leaves_correct order Ops 0 1) validator φ

/-- The temporal frontend uses exactly the same concrete arithmetic/database
compiler and preserves the original unrestricted real semantics. -/
theorem nraEndpoints (φ : MFOLTL σ (Fin n)) :
    InBinaryDirectConnectionUniformTC0 (Layout.NormalizedNRALanguage order φ) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (Layout.NormalizedNRALanguage order φ) :=
  PolynomialTemporalEndpoint.originalEndpoints order (PolynomialAtomFamily.leaves order Ops 0 1)
    (PolynomialAtomFamily.leaves_correct order Ops 0 1) validator φ

end
end RV.Extensions.UniformTC0.Routes.Formula.ArithmeticEndpoints
