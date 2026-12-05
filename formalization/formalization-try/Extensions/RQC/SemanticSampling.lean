module

public import Extensions.RQC.Observations
public import Extensions.RQC.Sampling.Basic

@[expose] public section

/-!
# Finite representative witnesses for actual active-domain formulas

This is the semantic sampling part of Libkin's RQC argument. It is valid for
arbitrary nesting of finite quantifiers and for witnesses outside the active
domain. The candidate set here depends on the database and parameter values.
Consequently these theorems do NOT yet construct the uniform `OnlyAdom` output
formula required by `RealExistsEliminationStatement`.
-/

namespace RV.Extensions.RQC

noncomputable section

/-- The distinguished real variable varies; all other variables are parameters. -/
def parameterPolynomials {V : Type} (ν : V → ℝ) : Option V → Polynomial ℝ
  | none => Polynomial.X
  | some v => Polynomial.C (ν v)

theorem eval_parameterPolynomials {V : Type} (ν : V → ℝ) (x : ℝ) :
    (fun v => (parameterPolynomials ν v).eval x) = extend ν x := by
  funext v
  cases v <;> simp [parameterPolynomials, extend]

theorem parameterPolynomials_natDegree_le {V : Type} (ν : V → ℝ)
    (v : Option V) : (parameterPolynomials ν v).natDegree ≤ 1 := by
  cases v <;> simp [parameterPolynomials]

/-- Concrete candidate set, used in the proof rather than in the target syntax. -/
def witnessCandidates {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (ν : V → ℝ) (ψ : FOFormula σ (Option V)) : Finset ℝ :=
  Sampling.samplePoints (observations M (parameterPolynomials ν) ψ)

theorem exists_equivalent_candidate {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (ν : V → ℝ) (ψ : FOFormula σ (Option V))
    (hψ : OnlyAdom ψ) (x : ℝ) :
    ∃ y ∈ witnessCandidates M ν ψ,
      (FOFormula.sat M 0 (extend ν x) ψ ↔ FOFormula.sat M 0 (extend ν y) ψ) := by
  obtain ⟨y, hy, hsign⟩ :=
    Sampling.exists_representative (observations M (parameterPolynomials ν) ψ) x
  refine ⟨y, hy, ?_⟩
  have heq := sat_iff_of_sameSigns M ψ hψ (parameterPolynomials ν) x y hsign
  simpa only [eval_parameterPolynomials] using heq

/-- One unrestricted real witness can be restricted to the explicit finite
candidate set. This is a semantic result, not yet a formula in the original
active-domain syntax: the candidates can be irrational and outside `B_M`. -/
theorem real_exists_iff_candidate {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (ν : V → ℝ) (ψ : FOFormula σ (Option V))
    (hψ : OnlyAdom ψ) :
    FOFormula.sat M 0 ν (.ex ψ) ↔
      ∃ y ∈ witnessCandidates M ν ψ, FOFormula.sat M 0 (extend ν y) ψ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, heq⟩ := exists_equivalent_candidate M ν ψ hψ x
    exact ⟨y, hy, heq.mp hx⟩
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

/-- Every observed univariate polynomial has a database-independent degree bound. -/
theorem witness_observation_degree_le {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (ν : V → ℝ) (ψ : FOFormula σ (Option V))
    {p : Polynomial ℝ} (hp : p ∈ observations M (parameterPolynomials ν) ψ) :
    p.natDegree ≤ observationDegree ψ :=
  observations_natDegree_le M ψ (parameterPolynomials ν)
    (parameterPolynomials_natDegree_le ν) p hp

end
end RV.Extensions.RQC
