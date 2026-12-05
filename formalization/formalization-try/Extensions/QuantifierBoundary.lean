module

public import Extensions.Targets

@[expose] public section

namespace RV.Extensions.QuantifierBoundary

/-- Rational inputs do not justify replacing unrestricted real quantifiers
by rational quantifiers: the polynomial coefficients here are integers. -/
theorem real_square_root_without_rational_witness :
    (∃ x : ℝ, x * x = 2) ∧ ¬ (∃ q : ℚ, q * q = 2) := by
  constructor
  · refine ⟨Real.sqrt 2, ?_⟩
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rintro ⟨q, hq⟩
    have hreal : (q : ℝ) * (q : ℝ) = 2 := by exact_mod_cast hq
    have habs : Real.sqrt 2 = |(q : ℝ)| := by
      rw [← hreal, Real.sqrt_mul_self_eq_abs]
    exact irrational_sqrt_two.ne_rat |q| (by simpa using habs)

/-- An existential real witness must be shared across an inner finite
universal quantifier. Reversing their order changes the truth value. -/
theorem real_exists_and_finite_forall_do_not_commute :
    (∀ y ∈ ({0, 1} : Finset ℝ), ∃ x : ℝ, x = y) ∧
      ¬ (∃ x : ℝ, ∀ y ∈ ({0, 1} : Finset ℝ), x = y) := by
  constructor
  · intro y _
    exact ⟨y, rfl⟩
  · rintro ⟨x, h⟩
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    linarith

end RV.Extensions.QuantifierBoundary
