module

public import Extensions.RQC.Arithmetic.QE.SignedPseudoRemainder
public import Mathlib.Analysis.Polynomial.SignRight

@[expose] public section

/-!
# Sign certificates at polynomial roots

The iterated pseudo-remainder carries an exact `SignType` certificate.  This
form keeps the parity of the number of cancellation steps explicit, which is
the information a finite symbolic branch tree needs when the divisor's
leading coefficient is negative.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial SignType

noncomputable section

variable {p q : ℝ[X]} {x : ℝ}

/-- Exact sign relation between a polynomial and its lower-degree reduction
at a root of the divisor. -/
theorem sign_eval_signedPseudoRemainder_at_root
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0) :
    sign ((signedPseudoRemainder p q).1.eval x) =
      sign q.leadingCoeff ^ (signedPseudoRemainder p q).2 * sign (p.eval x) := by
  rw [eval_signedPseudoRemainder_at_root hq hroot, sign_mul, sign_pow]

/-- Reduction preserves whether the dividend vanishes at a divisor root. -/
theorem eval_signedPseudoRemainder_eq_zero_iff
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0) :
    (signedPseudoRemainder p q).1.eval x = 0 ↔ p.eval x = 0 := by
  rw [eval_signedPseudoRemainder_at_root hq hroot, mul_eq_zero]
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  simp [hlc]

/-- On the positive-leading-coefficient branch, every number of pseudo-steps
preserves strict positivity. -/
theorem eval_signedPseudoRemainder_pos_iff_of_leadingCoeff_pos
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0)
    (hlc : 0 < q.leadingCoeff) :
    0 < (signedPseudoRemainder p q).1.eval x ↔ 0 < p.eval x := by
  rw [eval_signedPseudoRemainder_at_root hq hroot]
  exact mul_pos_iff_of_pos_left (pow_pos hlc _)

/-- On the positive-leading-coefficient branch, every number of pseudo-steps
also preserves strict negativity. -/
theorem eval_signedPseudoRemainder_neg_iff_of_leadingCoeff_pos
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0)
    (hlc : 0 < q.leadingCoeff) :
    (signedPseudoRemainder p q).1.eval x < 0 ↔ p.eval x < 0 := by
  rw [eval_signedPseudoRemainder_at_root hq hroot]
  have hpow : 0 < q.leadingCoeff ^ (signedPseudoRemainder p q).2 := pow_pos hlc _
  rw [mul_neg_iff]
  simp [hpow, not_lt_of_ge hpow.le]

/-- With a negative leading coefficient and an even number of cancellation
steps, strict positivity is preserved. -/
theorem eval_signedPseudoRemainder_pos_iff_of_leadingCoeff_neg_of_even
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0)
    (hlc : q.leadingCoeff < 0)
    (heven : Even (signedPseudoRemainder p q).2) :
    0 < (signedPseudoRemainder p q).1.eval x ↔ 0 < p.eval x := by
  rw [eval_signedPseudoRemainder_at_root hq hroot]
  exact mul_pos_iff_of_pos_left (heven.pow_pos hlc.ne)

/-- With a negative leading coefficient and an even number of cancellation
steps, strict negativity is preserved. -/
theorem eval_signedPseudoRemainder_neg_iff_of_leadingCoeff_neg_of_even
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0)
    (hlc : q.leadingCoeff < 0)
    (heven : Even (signedPseudoRemainder p q).2) :
    (signedPseudoRemainder p q).1.eval x < 0 ↔ p.eval x < 0 := by
  rw [eval_signedPseudoRemainder_at_root hq hroot, mul_neg_iff]
  have hpow : 0 < q.leadingCoeff ^ (signedPseudoRemainder p q).2 :=
    heven.pow_pos hlc.ne
  simp [hpow, not_lt_of_ge hpow.le]

/-- With a negative leading coefficient and an odd number of cancellation
steps, strict positivity is reversed. -/
theorem eval_signedPseudoRemainder_pos_iff_of_leadingCoeff_neg_of_odd
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0)
    (hlc : q.leadingCoeff < 0)
    (hodd : Odd (signedPseudoRemainder p q).2) :
    0 < (signedPseudoRemainder p q).1.eval x ↔ p.eval x < 0 := by
  rw [eval_signedPseudoRemainder_at_root hq hroot, mul_pos_iff]
  have hpow : q.leadingCoeff ^ (signedPseudoRemainder p q).2 < 0 :=
    hodd.pow_neg hlc
  simp [hpow, not_lt_of_ge hpow.le]

/-- With a negative leading coefficient and an odd number of cancellation
steps, strict negativity is reversed. -/
theorem eval_signedPseudoRemainder_neg_iff_of_leadingCoeff_neg_of_odd
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0)
    (hlc : q.leadingCoeff < 0)
    (hodd : Odd (signedPseudoRemainder p q).2) :
    (signedPseudoRemainder p q).1.eval x < 0 ↔ 0 < p.eval x := by
  rw [eval_signedPseudoRemainder_at_root hq hroot, mul_neg_iff]
  have hpow : q.leadingCoeff ^ (signedPseudoRemainder p q).2 < 0 :=
    hodd.pow_neg hlc
  simp [hpow, not_lt_of_ge hpow.le]

end

end RV.Extensions.RQC.Arithmetic.QE
