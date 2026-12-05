module

public import Extensions.RQC.UniformCandidates
public import Extensions.RQC.Arithmetic.RootPurity

@[expose] public section

namespace RV.Extensions.RQC

noncomputable section

/-- A finite index for one template and one bounded root rank.
The index type lives in `Type`, despite the larger universe of template syntax. -/
abbrev RootSchema {σ : Vocabulary} {V : Type} (ψ : FOFormula σ (Option V)) :=
  (i : Fin (observationTemplates ψ).length) ×
    Fin ((observationTemplates ψ).get i).degreeBound

namespace RootSchema

variable {σ : Vocabulary} {V : Type} {ψ : FOFormula σ (Option V)}

def template (s : RootSchema ψ) : ObservationTemplate (Option V) :=
  (observationTemplates ψ).get s.1

def index (s : RootSchema ψ) : Fin s.template.degreeBound := s.2

def slots (s : RootSchema ψ) : Nat := s.template.slots

def graph (s : RootSchema ψ) : FOFormula σ (Option (Fin s.slots ⊕ V)) :=
  s.template.rootFormula s.index.val

theorem template_mem (s : RootSchema ψ) : s.template ∈ observationTemplates ψ :=
  List.get_mem _ _

theorem pure_graph (s : RootSchema ψ) : Arithmetic.PureArithmetic s.graph :=
  Arithmetic.pure_isDefaultJthRoot _ _

theorem existsUnique_graph (s : RootSchema ψ) (M : EventSequence σ)
    (ν : V → ℝ) (a : Fin s.slots → ℝ) :
    ∃! r, FOFormula.sat M 0 (extend (Sum.elim a ν) r) s.graph :=
  Arithmetic.existsUnique_sat_isDefaultJthRoot M 0 (Sum.elim a ν)
    s.template.rootPolynomial s.index.val

end RootSchema

theorem uniformRootAt_iff_schema {σ : Vocabulary} {V : Type}
    (ψ : FOFormula σ (Option V)) (M : EventSequence σ) (ν : V → ℝ) (r : ℝ) :
    UniformRootAt ψ M ν r ↔
      ∃ s : RootSchema ψ, ∃ a : Fin s.slots → ℝ,
        (∀ i, a i ∈ M.activeDomain) ∧
          FOFormula.sat M 0 (extend (Sum.elim a ν) r) s.graph := by
  constructor
  · rintro ⟨t, ht, a, ha, j, hr⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨⟨i, j⟩, a, ha, hr⟩
  · rintro ⟨s, a, ha, hr⟩
    exact ⟨s.template, s.template_mem, a, ha, s.index, hr⟩

/-- The uniform candidate menu indexed entirely by finite root schemas. -/
theorem uniformCandidateAt_iff_schema {σ : Vocabulary} {V : Type}
    (ψ : FOFormula σ (Option V)) (M : EventSequence σ) (ν : V → ℝ) (x : ℝ) :
    UniformCandidateAt ψ M ν x ↔
      x = 0 ∨
      (∃ s : RootSchema ψ, ∃ a : Fin s.slots → ℝ,
        (∀ i, a i ∈ M.activeDomain) ∧
          FOFormula.sat M 0 (extend (Sum.elim a ν) x) s.graph) ∨
      (∃ s : RootSchema ψ, ∃ a : Fin s.slots → ℝ, ∃ r : ℝ,
        (∀ i, a i ∈ M.activeDomain) ∧
          FOFormula.sat M 0 (extend (Sum.elim a ν) r) s.graph ∧ x = r - 1) ∨
      (∃ s : RootSchema ψ, ∃ a : Fin s.slots → ℝ, ∃ r : ℝ,
        (∀ i, a i ∈ M.activeDomain) ∧
          FOFormula.sat M 0 (extend (Sum.elim a ν) r) s.graph ∧ x = r + 1) ∨
      (∃ s t : RootSchema ψ,
        ∃ a : Fin s.slots → ℝ, ∃ b : Fin t.slots → ℝ, ∃ r q : ℝ,
          (∀ i, a i ∈ M.activeDomain) ∧ (∀ i, b i ∈ M.activeDomain) ∧
          FOFormula.sat M 0 (extend (Sum.elim a ν) r) s.graph ∧
          FOFormula.sat M 0 (extend (Sum.elim b ν) q) t.graph ∧ x = (r + q) / 2) := by
  simp only [UniformCandidateAt, uniformRootAt_iff_schema]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨r, ⟨s, a, ha, hg⟩, hx⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨s, a, r, ha, hg, hx⟩))
    · obtain ⟨r, ⟨s, a, ha, hg⟩, hx⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, a, r, ha, hg, hx⟩)))
    · obtain ⟨r, q, ⟨s, a, ha, hg⟩, ⟨t, b, hb, hh⟩, hx⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, t, a, b, r, q, ha, hb, hg, hh, hx⟩)))
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨s, a, r, ha, hg, hx⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨r, ⟨s, a, ha, hg⟩, hx⟩))
    · obtain ⟨s, a, r, ha, hg, hx⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ⟨s, a, ha, hg⟩, hx⟩)))
    · obtain ⟨s, t, a, b, r, q, ha, hb, hg, hh, hx⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, q, ⟨s, a, ha, hg⟩, ⟨t, b, hb, hh⟩, hx⟩)))

end
end RV.Extensions.RQC
