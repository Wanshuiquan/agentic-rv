module

public import Extensions.UniformTC0.LIA.Symbolic.Collapse
public import Extensions.UniformTC0.LIA.FormulaCircuit.Family
public import Extensions.UniformTC0.LIA.Completion

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured

noncomputable section

/-! # Integer Presburger formulas are in nonuniform TC0

The symbolic restricted-quantifier collapse produces active-domain-only
syntax. Its concrete integer leaf family supplies the fixed-depth,
polynomial-size circuits required by finite active-domain expansion.
-/

/-- Every fixed embedded Presburger formula over the denominator-one integer
encoding defines a language in nonuniform `TC0`. -/
theorem integerTotalTC0 {σ : Vocabulary} {n : Nat}
    (φ : EmbeddedFormula σ (Fin n)) :
    InNonuniformTC0 (IntegerEncodedLanguage φ) := by
  rcases symbolicPresburgerRQC φ with ⟨R⟩
  exact integerTotal_of_rqc_leafFamily φ R
    (concreteIntegerFOLeafFamily R.output R.onlyAdom)

end
end RV.Extensions.UniformTC0.LIA
