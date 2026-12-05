module

public import Mathlib.Algebra.Polynomial.CancelLeads

public import Mathlib.Basic.Real.Basic
@[expose] public section

/-!
# A denominator-free polynomial reduction step

`pseudoStep p q` cancels the leading term of the dividend `p` using the
divisor `q`, without division by `q.leadingCoeff`.  Its degree falls whenever
`q` has no larger degree than `p`.  At every root of `q`, its value is exactly
`q.leadingCoeff * p.eval x`; consequently all sign information about `p` is
preserved or reversed according to the sign of that leading coefficient.

These facts are the algebraic step needed by a signed pseudo-remainder
sequence whose branching conditions mention only polynomial coefficients.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- Cancel the leading term of `p` with `q`, avoiding coefficient division. -/
def pseudoStep (p q : R[X]) : R[X] := q.cancelLeads p

theorem eval_pseudoStep (p q : R[X]) (x : R) :
    (pseudoStep p q).eval x =
      q.leadingCoeff * x ^ (q.natDegree - p.natDegree) * p.eval x -
        p.leadingCoeff * x ^ (p.natDegree - q.natDegree) * q.eval x := by
  simp [pseudoStep, Polynomial.cancelLeads]

/-- At a root of `q`, a pseudo-step scales evaluation by `q.leadingCoeff`. -/
theorem eval_pseudoStep_at_root {p q : R[X]} {x : R}
    (hdeg : q.natDegree ≤ p.natDegree) (hroot : q.eval x = 0) :
    (pseudoStep p q).eval x = q.leadingCoeff * p.eval x := by
  rw [eval_pseudoStep, hroot, mul_zero, sub_zero]
  simp [Nat.sub_eq_zero_of_le hdeg]

/-- A pseudo-step strictly lowers the degree of a nonconstant dividend. -/
theorem natDegree_pseudoStep_lt {p q : R[X]}
    (hdeg : q.natDegree ≤ p.natDegree) (hp : 0 < p.natDegree) :
    (pseudoStep p q).natDegree < p.natDegree := by
  exact Polynomial.natDegree_cancelLeads_lt_of_natDegree_le_natDegree hdeg hp

section Real

variable {p q : ℝ[X]} {x : ℝ}

theorem eval_pseudoStep_eq_zero_iff (hdeg : q.natDegree ≤ p.natDegree)
    (hroot : q.eval x = 0) (hlc : q.leadingCoeff ≠ 0) :
    (pseudoStep p q).eval x = 0 ↔ p.eval x = 0 := by
  rw [eval_pseudoStep_at_root hdeg hroot, mul_eq_zero]
  simp [hlc]

theorem eval_pseudoStep_pos_iff_of_pos (hdeg : q.natDegree ≤ p.natDegree)
    (hroot : q.eval x = 0) (hlc : 0 < q.leadingCoeff) :
    0 < (pseudoStep p q).eval x ↔ 0 < p.eval x := by
  rw [eval_pseudoStep_at_root hdeg hroot]
  exact mul_pos_iff_of_pos_left hlc

theorem eval_pseudoStep_neg_iff_of_pos (hdeg : q.natDegree ≤ p.natDegree)
    (hroot : q.eval x = 0) (hlc : 0 < q.leadingCoeff) :
    (pseudoStep p q).eval x < 0 ↔ p.eval x < 0 := by
  rw [eval_pseudoStep_at_root hdeg hroot]
  simpa only [mul_neg_iff] using (show
    q.leadingCoeff * p.eval x < 0 ↔ p.eval x < 0 from by
      rw [mul_neg_iff]
      simp [hlc, not_lt_of_ge hlc.le])

theorem eval_pseudoStep_pos_iff_of_neg (hdeg : q.natDegree ≤ p.natDegree)
    (hroot : q.eval x = 0) (hlc : q.leadingCoeff < 0) :
    0 < (pseudoStep p q).eval x ↔ p.eval x < 0 := by
  rw [eval_pseudoStep_at_root hdeg hroot, mul_pos_iff]
  simp [hlc, not_lt_of_ge hlc.le]

theorem eval_pseudoStep_neg_iff_of_neg (hdeg : q.natDegree ≤ p.natDegree)
    (hroot : q.eval x = 0) (hlc : q.leadingCoeff < 0) :
    (pseudoStep p q).eval x < 0 ↔ 0 < p.eval x := by
  rw [eval_pseudoStep_at_root hdeg hroot, mul_neg_iff]
  simp [hlc, not_lt_of_ge hlc.le]

end Real

end

end RV.Extensions.RQC.Arithmetic.QE
