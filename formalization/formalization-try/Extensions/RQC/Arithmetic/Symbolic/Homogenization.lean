module

public import Extensions.RQC.Arithmetic.Interface
public import Extensions.RQC.Polynomial

import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public section

/-!
# Division-free substitution at a linear root

The recursive construction in this file homogenizes a syntactic polynomial
with respect to its distinguished variable.  Substituting the numerator
`-b` and denominator `a` gives a polynomial in the parameter variables
whose value is `a ^ degree * p(-b/a)`.  The generated syntax contains no
division.
-/

namespace Polynomial

/-- Specialization of mathlib's polynomial homogenization identity to the
numerator and denominator of the root of `a * X + b`. -/
theorem eval_homogenize_neg_div {K : Type*} [Field K]
    (p : K[X]) (n : Nat) (hn : p.natDegree ≤ n)
    (a b : K) (ha : a ≠ 0) :
    MvPolynomial.eval ![-b, a] (p.homogenize n) =
      p.eval (-b / a) * a ^ n := by
  simpa using p.eval_homogenize hn ![-b, a] ha

end Polynomial

namespace RV.Poly

/-- Syntactic natural power. -/
def power {V : Type} (p : Poly V) : Nat → Poly V
  | 0 => .one
  | n + 1 => .mul p (power p n)

@[simp] theorem eval_power {V : Type} (ν : V → ℝ)
    (p : Poly V) (n : Nat) :
    (power p n).eval ν = (p.eval ν) ^ n := by
  induction n with
  | zero => simp [power, one, eval]
  | succ n ih => simp [power, eval, ih, pow_succ, mul_comm]

/-- Homogenize `p` and substitute the numerator `-b` and denominator
`a` of the linear root.  Addition and subtraction are padded to their
common syntactic degree. -/
def linearClear {V : Type} (a b : Poly V) : Poly (Option V) → Poly V
  | .var none => b.neg
  | .var (some v) => .mul (.var v) a
  | .const c => .const c
  | .add p q =>
      let d := max p.degreeBound q.degreeBound
      .add
        (.mul (linearClear a b p) (power a (d - p.degreeBound)))
        (.mul (linearClear a b q) (power a (d - q.degreeBound)))
  | .sub p q =>
      let d := max p.degreeBound q.degreeBound
      .sub
        (.mul (linearClear a b p) (power a (d - p.degreeBound)))
        (.mul (linearClear a b q) (power a (d - q.degreeBound)))
  | .mul p q => .mul (linearClear a b p) (linearClear a b q)


/-- Evaluation of the division-free substitution. -/
theorem eval_linearClear {V : Type} (ν : V → ℝ) (a b : Poly V)
    (p : Poly (Option V)) (ha : a.eval ν ≠ 0) :
    (linearClear a b p).eval ν =
      (a.eval ν) ^ p.degreeBound *
        p.eval (extend ν (-b.eval ν / a.eval ν)) := by
  induction p with
  | var v =>
      cases v with
      | none =>
          simp [linearClear, degreeBound, eval, neg]
          field_simp
      | some v =>
          simp [linearClear, degreeBound, eval]
          ring
  | const c =>
      simp [linearClear, degreeBound, eval]
  | add p q ihp ihq =>
      simp only [linearClear, eval, eval_power, ihp, ihq, degreeBound]
      let A := a.eval ν
      let P := p.eval (extend ν (-b.eval ν / a.eval ν))
      let Q := q.eval (extend ν (-b.eval ν / a.eval ν))
      let dp := p.degreeBound
      let dq := q.degreeBound
      let d := max dp dq
      change A ^ dp * P * A ^ (d - dp) +
          A ^ dq * Q * A ^ (d - dq) = A ^ d * (P + Q)
      have hp : A ^ dp * A ^ (d - dp) = A ^ d := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left dp dq)]
      have hq : A ^ dq * A ^ (d - dq) = A ^ d := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right dp dq)]
      calc
        A ^ dp * P * A ^ (d - dp) + A ^ dq * Q * A ^ (d - dq) =
            (A ^ dp * A ^ (d - dp)) * P +
              (A ^ dq * A ^ (d - dq)) * Q := by ring
        _ = A ^ d * P + A ^ d * Q := by rw [hp, hq]
        _ = A ^ d * (P + Q) := by ring
  | sub p q ihp ihq =>
      simp only [linearClear, eval, eval_power, ihp, ihq, degreeBound]
      let A := a.eval ν
      let P := p.eval (extend ν (-b.eval ν / a.eval ν))
      let Q := q.eval (extend ν (-b.eval ν / a.eval ν))
      let dp := p.degreeBound
      let dq := q.degreeBound
      let d := max dp dq
      change A ^ dp * P * A ^ (d - dp) -
          A ^ dq * Q * A ^ (d - dq) = A ^ d * (P - Q)
      have hp : A ^ dp * A ^ (d - dp) = A ^ d := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left dp dq)]
      have hq : A ^ dq * A ^ (d - dq) = A ^ d := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right dp dq)]
      calc
        A ^ dp * P * A ^ (d - dp) - A ^ dq * Q * A ^ (d - dq) =
            (A ^ dp * A ^ (d - dp)) * P -
              (A ^ dq * A ^ (d - dq)) * Q := by ring
        _ = A ^ d * P - A ^ d * Q := by rw [hp, hq]
        _ = A ^ d * (P - Q) := by ring
  | mul p q ihp ihq =>
      simp only [linearClear, eval, ihp, ihq, degreeBound]
      rw [pow_add]
      ring

end RV.Poly
