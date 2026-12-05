module

public import Extensions.RQC.Arithmetic.FamilyStrata
public import TauCeti.Algebra.Polynomial.Eval.Infinity
public import Mathlib.Analysis.Polynomial.Order

@[expose] public section

/-!
# Signs of parameterized polynomials at infinity

The right-tail sign is the leading-coefficient sign.  The left-tail sign
also includes the parity of the specialized degree.  TauCeti supplies the
ordered-field tail bounds; this file packages them for finite parameterized
families and proves simultaneous realization, including zero specializations.
-/

namespace RV.Extensions.RQC.Arithmetic.Infinity

noncomputable section

/-- Sign of a specialized polynomial on its sufficiently large right tail. -/
def rightTailSign {V : Type} (P : Polynomial (MvPolynomial V ℚ))
    (ν : V → ℝ) : SignType :=
  SignType.sign (specialize ν P).leadingCoeff

/-- Sign of a specialized polynomial on its sufficiently small left tail. -/
def leftTailSign {V : Type} (P : Polynomial (MvPolynomial V ℚ))
    (ν : V → ℝ) : SignType :=
  SignType.sign ((specialize ν P).leadingCoeff *
    (-1 : ℝ) ^ (specialize ν P).natDegree)

/-- The left-tail rule in the explicit form `(-1)^degree * sign(lc)`. -/
theorem leftTailSign_eq_negOnePow_mul {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) :
    leftTailSign P ν =
      (-1 : SignType) ^ (specialize ν P).natDegree * rightTailSign P ν := by
  simp [leftTailSign, rightTailSign, sign_mul, sign_pow,
    mul_comm]

@[simp] theorem rightTailSign_zero {V : Type} (ν : V → ℝ) :
    rightTailSign (0 : Polynomial (MvPolynomial V ℚ)) ν = 0 := by
  simp [rightTailSign, specialize]

@[simp] theorem leftTailSign_zero {V : Type} (ν : V → ℝ) :
    leftTailSign (0 : Polynomial (MvPolynomial V ℚ)) ν = 0 := by
  simp [leftTailSign, specialize]

/-- Beyond every root, a nonzero real polynomial has the sign of its leading
coefficient. -/
theorem sign_eval_eq_sign_leadingCoeff_of_roots_lt
    {q : Polynomial ℝ} {y : ℝ} (hq : q ≠ 0)
    (hroots : ∀ r, q.IsRoot r → r < y) :
    SignType.sign (q.eval y) = SignType.sign q.leadingCoeff := by
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  rcases lt_or_gt_of_ne hlc with hlcneg | hlcpos
  · rw [sign_neg (Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      hroots hlcneg.le), sign_neg hlcneg]
  · rw [sign_pos (Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      hroots hlcpos.le), sign_pos hlcpos]

/-- Before every root, a nonzero real polynomial has its parity-adjusted
leading-coefficient sign. -/
theorem sign_eval_eq_sign_leadingCoeff_mul_negOnePow_of_lt_roots
    {q : Polynomial ℝ} {y : ℝ} (hq : q ≠ 0)
    (hroots : ∀ r, q.IsRoot r → y < r) :
    SignType.sign (q.eval y) =
      SignType.sign (q.leadingCoeff * (-1 : ℝ) ^ q.natDegree) := by
  have hcomp : q.comp (-Polynomial.X) ≠ 0 := by
    simpa using hq
  have hrootsComp : ∀ r, (q.comp (-Polynomial.X)).IsRoot r → r < -y := by
    intro r hr
    have hqr : q.IsRoot (-r) := by
      rw [Polynomial.IsRoot.def] at hr ⊢
      simpa [Polynomial.eval_comp] using hr
    linarith [hroots (-r) hqr]
  have h := sign_eval_eq_sign_leadingCoeff_of_roots_lt hcomp hrootsComp
  simpa [Polynomial.eval_comp,
    Polynomial.leadingCoeff_comp (by simp : (-Polynomial.X : Polynomial ℝ).natDegree ≠ 0),
    Polynomial.natDegree_comp] using h

/-- Root-relative right-tail bridge for a specialized parameter family. -/
theorem sign_eval_eq_rightTailSign_of_roots_lt {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) (y : ℝ)
    (hP : specialize ν P ≠ 0)
    (hroots : ∀ r, (specialize ν P).IsRoot r → r < y) :
    SignType.sign ((specialize ν P).eval y) = rightTailSign P ν := by
  exact sign_eval_eq_sign_leadingCoeff_of_roots_lt hP hroots

/-- Root-relative left-tail bridge for a specialized parameter family. -/
theorem sign_eval_eq_leftTailSign_of_lt_roots {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) (y : ℝ)
    (hP : specialize ν P ≠ 0)
    (hroots : ∀ r, (specialize ν P).IsRoot r → y < r) :
    SignType.sign ((specialize ν P).eval y) = leftTailSign P ν := by
  exact sign_eval_eq_sign_leadingCoeff_mul_negOnePow_of_lt_roots hP hroots

/-- One common right-tail bound works for a finite parameterized family. -/
theorem exists_common_rightTail {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) :
    ∃ B : ℝ, ∀ i x, B < x →
      SignType.sign ((specialize ν (P i)).eval x) = rightTailSign (P i) ν := by
  classical
  let cs : List (Polynomial ℝ) := Finset.univ.toList.map (fun i => specialize ν (P i))
  obtain ⟨B, hB⟩ := List.exists_signs_atTop cs
  refine ⟨B, fun i x hx => ?_⟩
  exact hB (specialize ν (P i)) (by simp [cs]) x hx

/-- One common left-tail bound works for a finite parameterized family. -/
theorem exists_common_leftTail {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) :
    ∃ B : ℝ, ∀ i x, x < B →
      SignType.sign ((specialize ν (P i)).eval x) = leftTailSign (P i) ν := by
  classical
  let cs : List (Polynomial ℝ) := Finset.univ.toList.map (fun i => specialize ν (P i))
  obtain ⟨B, hB⟩ := List.exists_signs_atBot cs
  refine ⟨B, fun i x hx => ?_⟩
  exact hB (specialize ν (P i)) (by simp [cs]) x hx

/-- The complete right-tail sign word of a finite specialized family is
simultaneously attained at one real point. -/
theorem exists_realize_rightTailSigns {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) :
    ∃ x : ℝ, ∀ i,
      SignType.sign ((specialize ν (P i)).eval x) = rightTailSign (P i) ν := by
  obtain ⟨B, hB⟩ := exists_common_rightTail P ν
  exact ⟨B + 1, fun i => hB i (B + 1) (by linarith)⟩

/-- The complete left-tail sign word of a finite specialized family is
simultaneously attained at one real point. -/
theorem exists_realize_leftTailSigns {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) :
    ∃ x : ℝ, ∀ i,
      SignType.sign ((specialize ν (P i)).eval x) = leftTailSign (P i) ν := by
  obtain ⟨B, hB⟩ := exists_common_leftTail P ν
  exact ⟨B - 1, fun i => hB i (B - 1) (by linarith)⟩

/-- Specializing the coefficient family of project syntax agrees with its
ordinary univariate interpretation. -/
theorem specialize_asFamily {V : Type} (p : Poly (Option V)) (ν : V → ℝ) :
    specialize ν p.asFamily = p.asUnivariate ν :=
  p.map_asFamily ν

/-- Project-syntax version of simultaneous right-tail realization. -/
theorem exists_realize_poly_rightTailSigns {I V : Type} [Fintype I]
    (p : I → Poly (Option V)) (ν : V → ℝ) :
    ∃ x : ℝ, ∀ i,
      SignType.sign ((p i).eval (extend ν x)) =
        rightTailSign (p i).asFamily ν := by
  obtain ⟨x, hx⟩ := exists_realize_rightTailSigns (fun i => (p i).asFamily) ν
  refine ⟨x, fun i => ?_⟩
  rw [← Poly.eval_asUnivariate, ← specialize_asFamily]
  exact hx i

/-- Project-syntax version of simultaneous left-tail realization. -/
theorem exists_realize_poly_leftTailSigns {I V : Type} [Fintype I]
    (p : I → Poly (Option V)) (ν : V → ℝ) :
    ∃ x : ℝ, ∀ i,
      SignType.sign ((p i).eval (extend ν x)) =
        leftTailSign (p i).asFamily ν := by
  obtain ⟨x, hx⟩ := exists_realize_leftTailSigns (fun i => (p i).asFamily) ν
  refine ⟨x, fun i => ?_⟩
  rw [← Poly.eval_asUnivariate, ← specialize_asFamily]
  exact hx i

end

end RV.Extensions.RQC.Arithmetic.Infinity
