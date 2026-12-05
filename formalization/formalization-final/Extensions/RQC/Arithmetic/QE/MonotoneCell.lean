module

public import Extensions.RQC.Arithmetic.QE.LocalDerivativeSign

@[expose] public section

/-!
# Inserting a polynomial into a derivative sign cell

On an interval where the derivative has a fixed nonzero sign, a polynomial is
strictly monotone.  Hence it has at most one root there, and (when the endpoint
values are nonzero) their signs decide exactly whether that root exists.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial Set

noncomputable section

variable {p : ℝ[X]} {a b : ℝ}

theorem strictMonoOn_eval_Icc_of_derivative_pos (_hab : a < b)
    (hder : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x) :
    StrictMonoOn p.eval (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) p.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  simpa only [Polynomial.deriv] using hder x hx

theorem strictAntiOn_eval_Icc_of_derivative_neg (_hab : a < b)
    (hder : ∀ x ∈ Ioo a b, p.derivative.eval x < 0) :
    StrictAntiOn p.eval (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) p.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  simpa only [Polynomial.deriv] using hder x hx

/-- A polynomial with positive derivative and opposite endpoint signs has a
unique root in the open cell. -/
theorem existsUnique_root_Ioo_of_derivative_pos
    (hab : a < b) (ha : p.eval a < 0) (hb : 0 < p.eval b)
    (hder : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x) :
    ∃! x, x ∈ Ioo a b ∧ p.eval x = 0 := by
  have hmono := strictMonoOn_eval_Icc_of_derivative_pos hab hder
  have hzero : (0 : ℝ) ∈ Icc (p.eval a) (p.eval b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hx, hxeval⟩ :=
    intermediate_value_Icc hab.le p.continuous.continuousOn hzero
  have hxa : a < x := by
    apply lt_of_le_of_ne hx.1
    intro hxa
    subst x
    linarith
  have hxb : x < b := by
    apply lt_of_le_of_ne hx.2
    intro hxb
    subst x
    linarith
  refine ⟨x, ⟨⟨hxa, hxb⟩, hxeval⟩, ?_⟩
  intro y hy
  symm
  apply hmono.injOn ⟨hxa.le, hxb.le⟩ ⟨hy.1.1.le, hy.1.2.le⟩
  exact hxeval.trans hy.2.symm

/-- A polynomial with negative derivative and opposite endpoint signs has a
unique root in the open cell. -/
theorem existsUnique_root_Ioo_of_derivative_neg
    (hab : a < b) (ha : 0 < p.eval a) (hb : p.eval b < 0)
    (hder : ∀ x ∈ Ioo a b, p.derivative.eval x < 0) :
    ∃! x, x ∈ Ioo a b ∧ p.eval x = 0 := by
  have hanti := strictAntiOn_eval_Icc_of_derivative_neg hab hder
  have hzero : (0 : ℝ) ∈ Icc (p.eval b) (p.eval a) := ⟨hb.le, ha.le⟩
  have himage : Icc (p.eval b) (p.eval a) ⊆ p.eval '' Icc a b :=
    intermediate_value_Icc' hab.le p.continuous.continuousOn
  obtain ⟨x, hx, hxeval⟩ := himage hzero
  have hxa : a < x := by
    apply lt_of_le_of_ne hx.1
    intro hxa
    subst x
    linarith
  have hxb : x < b := by
    apply lt_of_le_of_ne hx.2
    intro hxb
    subst x
    linarith
  refine ⟨x, ⟨⟨hxa, hxb⟩, hxeval⟩, ?_⟩
  intro y hy
  symm
  apply hanti.injOn ⟨hxa.le, hxb.le⟩ ⟨hy.1.1.le, hy.1.2.le⟩
  exact hxeval.trans hy.2.symm

/-- On a positive-derivative cell with nonzero endpoint values, a root exists
exactly when the endpoint signs are negative then positive. -/
theorem exists_root_Ioo_iff_of_derivative_pos
    (hab : a < b) (_ha : p.eval a ≠ 0) (_hb : p.eval b ≠ 0)
    (hder : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x) :
    (∃ x ∈ Ioo a b, p.eval x = 0) ↔ p.eval a < 0 ∧ 0 < p.eval b := by
  have hmono := strictMonoOn_eval_Icc_of_derivative_pos hab hder
  constructor
  · rintro ⟨x, hx, hroot⟩
    have hax := hmono ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hxb := hmono ⟨hx.1.le, hx.2.le⟩ ⟨hab.le, le_rfl⟩ hx.2
    change p.eval a < p.eval x at hax
    change p.eval x < p.eval b at hxb
    rw [hroot] at hax hxb
    exact ⟨hax, hxb⟩
  · rintro ⟨ha', hb'⟩
    obtain ⟨x, hx, _⟩ := existsUnique_root_Ioo_of_derivative_pos hab ha' hb' hder
    exact ⟨x, hx⟩

/-- On a negative-derivative cell with nonzero endpoint values, a root exists
exactly when the endpoint signs are positive then negative. -/
theorem exists_root_Ioo_iff_of_derivative_neg
    (hab : a < b) (_ha : p.eval a ≠ 0) (_hb : p.eval b ≠ 0)
    (hder : ∀ x ∈ Ioo a b, p.derivative.eval x < 0) :
    (∃ x ∈ Ioo a b, p.eval x = 0) ↔ 0 < p.eval a ∧ p.eval b < 0 := by
  have hanti := strictAntiOn_eval_Icc_of_derivative_neg hab hder
  constructor
  · rintro ⟨x, hx, hroot⟩
    have hax := hanti ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hxb := hanti ⟨hx.1.le, hx.2.le⟩ ⟨hab.le, le_rfl⟩ hx.2
    change p.eval x < p.eval a at hax
    change p.eval b < p.eval x at hxb
    rw [hroot] at hax hxb
    exact ⟨hax, hxb⟩
  · rintro ⟨ha', hb'⟩
    obtain ⟨x, hx, _⟩ := existsUnique_root_Ioo_of_derivative_neg hab ha' hb' hder
    exact ⟨x, hx⟩

end

end RV.Extensions.RQC.Arithmetic.QE
