module

public import Extensions.RQC.Arithmetic.QE.PseudoRemainder

@[expose] public section

/-!
# Iterated pseudo-remainder with a root-evaluation certificate

Repeated leading-term cancellation computes a polynomial of degree below a
given nonconstant divisor.  Along with that polynomial we record how often
the divisor's leading coefficient was introduced.  At a root of the divisor,
the returned polynomial evaluates to that power of the leading coefficient
times the original dividend.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- Repeatedly cancel the leading term of `p` with the nonconstant `q`.
The natural number counts the cancellation steps. -/
def signedPseudoRemainder (p q : R[X]) : R[X] × Nat :=
  if hq : 0 < q.natDegree then
    if hdeg : q.natDegree ≤ p.natDegree then
      let out := signedPseudoRemainder (pseudoStep p q) q
      (out.1, out.2 + 1)
    else
      (p, 0)
  else
    (p, 0)
termination_by p.natDegree
decreasing_by
  exact natDegree_pseudoStep_lt hdeg (lt_of_lt_of_le hq hdeg)

theorem signedPseudoRemainder_degree_lt {p q : R[X]}
    (hq : 0 < q.natDegree) :
    (signedPseudoRemainder p q).1.natDegree < q.natDegree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
      rw [signedPseudoRemainder]
      simp only [hq, ↓reduceDIte]
      split
      next hdeg =>
        simp only
        apply ih (pseudoStep p q).natDegree
        · simpa only [hn] using natDegree_pseudoStep_lt hdeg (lt_of_lt_of_le hq hdeg)
        · rfl
      next hdeg =>
        simpa only using Nat.lt_of_not_ge hdeg

/-- The returned exponent exactly accounts for evaluation at roots of `q`. -/
theorem eval_signedPseudoRemainder_at_root {p q : R[X]} {x : R}
    (hq : 0 < q.natDegree) (hroot : q.eval x = 0) :
    (signedPseudoRemainder p q).1.eval x =
      q.leadingCoeff ^ (signedPseudoRemainder p q).2 * p.eval x := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
      rw [signedPseudoRemainder]
      simp only [hq, ↓reduceDIte]
      split
      next hdeg =>
        let step := pseudoStep p q
        have hlt : step.natDegree < n := by
          simpa only [step, hn] using
            natDegree_pseudoStep_lt hdeg (lt_of_lt_of_le hq hdeg)
        have hrec := ih step.natDegree hlt rfl
        have hstep : step.eval x = q.leadingCoeff * p.eval x :=
          eval_pseudoStep_at_root hdeg hroot
        dsimp only
        rw [hrec, hstep, pow_succ]
        ring
      next hdeg =>
        simp

end

end RV.Extensions.RQC.Arithmetic.QE
