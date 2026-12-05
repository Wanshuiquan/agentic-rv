module

public import Extensions.RQC.Templates
public import Extensions.RQC.SemanticSampling
public import Extensions.RQC.Arithmetic.RootDefinability

@[expose] public section

namespace RV.Extensions.RQC

noncomputable section

namespace ObservationTemplate

/-- Reorder slots and the distinguished variable into the root-definition API. -/
def rootVariable {V : Type} {n : Nat} : Fin n ⊕ Option V → Option (Fin n ⊕ V)
  | .inl i => some (.inl i)
  | .inr none => none
  | .inr (some v) => some (.inr v)

/-- A fixed polynomial in one real variable and finitely many parameters. -/
def rootPolynomial {V : Type} (t : ObservationTemplate (Option V)) :
    Poly (Option (Fin t.slots ⊕ V)) := t.body.rename rootVariable

theorem rootPolynomial_degreeBound {V : Type} (t : ObservationTemplate (Option V)) :
    t.rootPolynomial.degreeBound = t.degreeBound := by
  simp only [rootPolynomial, Poly.degreeBound_rename, degreeBound_body]

theorem rootPolynomial_asUnivariate {V : Type} (t : ObservationTemplate (Option V))
    (ν : V → ℝ) (a : Fin t.slots → ℝ) :
    t.rootPolynomial.asUnivariate (Sum.elim a ν) = t.realize (parameterPolynomials ν) a := by
  rw [← Poly.interpret_eq_asUnivariate, rootPolynomial, Poly.interpret_rename,
    ← interpret_body]
  congr 1
  funext v
  cases v with
  | inl i => rfl
  | inr v => cases v <;> rfl

/-- Root graph formula constructed from a template, before any database is supplied.
It still has unrestricted arithmetic quantifiers and is not `OnlyAdom`. -/
def rootFormula {σ : Vocabulary} {V : Type}
    (t : ObservationTemplate (Option V)) (j : Nat) :
    FOFormula σ (Option (Fin t.slots ⊕ V)) :=
  Arithmetic.isDefaultJthRoot t.rootPolynomial j

theorem sat_rootFormula {σ : Vocabulary} {V : Type} (M : EventSequence σ)
    (t : ObservationTemplate (Option V)) (j : Nat) (ν : V → ℝ)
    (a : Fin t.slots → ℝ) (x : ℝ) :
    FOFormula.sat M 0 (extend (Sum.elim a ν) x) (t.rootFormula j) ↔
      Arithmetic.RankedRoot (fun y => (t.realize (parameterPolynomials ν) a).eval y = 0) j x ∨
        (x = 0 ∧ ¬ ∃ y, Arithmetic.RankedRoot
          (fun z => (t.realize (parameterPolynomials ν) a).eval z = 0) j y) := by
  rw [rootFormula, Arithmetic.sat_isDefaultJthRoot]
  simp only [← Poly.eval_asUnivariate, rootPolynomial_asUnivariate]

end ObservationTemplate

/-- Uniform syntactic description of every polynomial used in semantic sampling. -/
theorem mem_observations_iff_rootPolynomial {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (ν : V → ℝ) (ψ : FOFormula σ (Option V))
    (p : Polynomial ℝ) :
    p ∈ observations M (parameterPolynomials ν) ψ ↔
      ∃ t ∈ observationTemplates ψ, ∃ a : Fin t.slots → ℝ,
        (∀ i, a i ∈ M.activeDomain) ∧
        t.rootPolynomial.asUnivariate (Sum.elim a ν) = p := by
  rw [mem_observations_iff_template]
  constructor
  · rintro ⟨t, ht, hp⟩
    obtain ⟨a, ha, heq⟩ := (t.mem_instantiate_iff M (parameterPolynomials ν) p).mp hp
    exact ⟨t, ht, a, ha, (t.rootPolynomial_asUnivariate ν a).trans heq⟩
  · rintro ⟨t, ht, a, ha, heq⟩
    refine ⟨t, ht, (t.mem_instantiate_iff M (parameterPolynomials ν) p).mpr ?_⟩
    exact ⟨a, ha, (t.rootPolynomial_asUnivariate ν a).symm.trans heq⟩

end
end RV.Extensions.RQC
