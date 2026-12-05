module

public import Extensions.RQC.UniformRoots
public import Extensions.RQC.Arithmetic.OrderedRoots

@[expose] public section

/-!
# Uniformly described candidates

Templates and root-index bounds in this file depend only on the input formula.
Only the finite parameter tuples range over the database active domain.
The root graph predicates still have unrestricted arithmetic quantifiers;
these results do not claim the final `OnlyAdom` output formula.
-/
namespace RV.Extensions.RQC

noncomputable section

/-- One of the finitely many root schemas, with active-domain parameters. -/
def UniformRootAt {σ : Vocabulary} {V : Type}
    (ψ : FOFormula σ (Option V)) (M : EventSequence σ) (ν : V → ℝ) (r : ℝ) : Prop :=
  ∃ t ∈ observationTemplates ψ, ∃ a : Fin t.slots → ℝ,
    (∀ i, a i ∈ M.activeDomain) ∧
    ∃ j : Fin t.degreeBound,
      FOFormula.sat M 0 (extend (Sum.elim a ν) r) (t.rootFormula j.val)

theorem uniformRootAt_of_observed_root {σ : Vocabulary} {V : Type}
    (ψ : FOFormula σ (Option V)) (M : EventSequence σ) (ν : V → ℝ)
    (p : Polynomial ℝ) (hp : p ∈ observations M (parameterPolynomials ν) ψ)
    (hp0 : p ≠ 0) (r : ℝ) (hr : p.eval r = 0) : UniformRootAt ψ M ν r := by
  obtain ⟨t, ht, a, ha, heq⟩ := (mem_observations_iff_rootPolynomial M ν ψ p).mp hp
  have hmem : r ∈ Arithmetic.distinctRealRoots p := by
    simp [Arithmetic.distinctRealRoots, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hr]
  obtain ⟨j, hj, hrank⟩ := Arithmetic.exists_rankedRoot_of_mem_distinctRealRoots p r hmem
  have hdegree : p.natDegree ≤ t.degreeBound := by
    rw [← heq]
    simpa only [ObservationTemplate.rootPolynomial_degreeBound] using
      Poly.natDegree_asUnivariate_le (Sum.elim a ν) t.rootPolynomial
  refine ⟨t, ht, a, ha, ⟨j, hj.trans_le hdegree⟩, ?_⟩
  apply (t.sat_rootFormula M j ν a r).mpr
  left
  have hrealize : t.realize (parameterPolynomials ν) a = p :=
    (t.rootPolynomial_asUnivariate ν a).symm.trans heq
  simpa only [hrealize] using hrank

/-- A fixed menu of candidate shapes: base, root, two offsets, midpoint. -/
def UniformCandidateAt {σ : Vocabulary} {V : Type}
    (ψ : FOFormula σ (Option V)) (M : EventSequence σ) (ν : V → ℝ) (x : ℝ) : Prop :=
  x = 0 ∨ UniformRootAt ψ M ν x ∨
    (∃ r, UniformRootAt ψ M ν r ∧ x = r - 1) ∨
    (∃ r, UniformRootAt ψ M ν r ∧ x = r + 1) ∨
    (∃ r s, UniformRootAt ψ M ν r ∧ UniformRootAt ψ M ν s ∧ x = (r + s) / 2)

theorem uniformCandidateAt_of_mem {σ : Vocabulary} {V : Type}
    (ψ : FOFormula σ (Option V)) (M : EventSequence σ) (ν : V → ℝ)
    (x : ℝ) (hx : x ∈ witnessCandidates M ν ψ) : UniformCandidateAt ψ M ν x := by
  obtain ⟨l, rfl⟩ := Sampling.mem_samplePoints_iff_exists_label.mp hx
  cases l with
  | base => exact Or.inl rfl
  | root p hp hp0 r hr =>
      exact Or.inr (Or.inl (uniformRootAt_of_observed_root ψ M ν p hp hp0 r hr))
  | below p hp hp0 r hr =>
      exact Or.inr (Or.inr (Or.inl
        ⟨r, uniformRootAt_of_observed_root ψ M ν p hp hp0 r hr, rfl⟩))
  | above p hp hp0 r hr =>
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, uniformRootAt_of_observed_root ψ M ν p hp hp0 r hr, rfl⟩)))
  | between p hp hp0 r hr q hq hq0 s hs =>
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨r, s, uniformRootAt_of_observed_root ψ M ν p hp hp0 r hr,
          uniformRootAt_of_observed_root ψ M ν q hq hq0 s hs, rfl⟩)))

/-- A real witness exists iff one exists among the uniformly described candidates.
The remaining RQC task is eliminating the pure arithmetic quantifiers in the
root graphs and candidate substitution, then constructing `OnlyAdom` syntax. -/
theorem real_exists_iff_uniform_candidate {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (ν : V → ℝ) (ψ : FOFormula σ (Option V))
    (hψ : OnlyAdom ψ) :
    FOFormula.sat M 0 ν (.ex ψ) ↔
      ∃ x, UniformCandidateAt ψ M ν x ∧ FOFormula.sat M 0 (extend ν x) ψ := by
  constructor
  · intro h
    obtain ⟨x, hx, hs⟩ := (real_exists_iff_candidate M ν ψ hψ).mp h
    exact ⟨x, uniformCandidateAt_of_mem ψ M ν x hx, hs⟩
  · rintro ⟨x, _, hs⟩
    exact ⟨x, hs⟩

end
end RV.Extensions.RQC
