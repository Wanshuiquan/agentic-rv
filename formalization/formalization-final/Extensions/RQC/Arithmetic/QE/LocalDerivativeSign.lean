module

public import Extensions.RQC.Arithmetic.QE.RootSignReduction

@[expose] public section

/-!
# Local signs from a bounded derivative tower

For a nonzero real polynomial, its sign immediately to the right of a point
is the sign of the first iterated derivative that does not vanish there.  The
index of that derivative is bounded by the polynomial's degree.  Thus local
cell signs require only finitely many polynomial evaluations.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial SignType

noncomputable section

/-- If the first `n` derivatives vanish at `x`, taking those derivatives does
not change the eventual sign immediately to the right of `x`. -/
theorem signRight_eq_iterate_derivative_of_forall {p : ℝ[X]} {x : ℝ} {n : Nat}
    (hzero : ∀ k < n, (derivative^[k] p).eval x = 0) :
    signRight x p = signRight x (derivative^[n] p) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      calc
        signRight x p = signRight x p.derivative :=
          signRight_of_eval_eq_zero (hzero 0 (Nat.zero_lt_succ n))
        _ = signRight x (derivative^[n] p.derivative) := by
          apply ih
          intro k hk
          rw [← Function.iterate_succ_apply]
          exact hzero (k + 1) (Nat.succ_lt_succ hk)

/-- Once the first nonzero derivative is reached, its value computes the
eventual sign immediately to the right. -/
theorem signRight_eq_sign_eval_iterate_derivative {p : ℝ[X]} {x : ℝ} {n : Nat}
    (hzero : ∀ k < n, (derivative^[k] p).eval x = 0)
    (hne : (derivative^[n] p).eval x ≠ 0) :
    signRight x p = sign ((derivative^[n] p).eval x) := by
  rw [signRight_eq_iterate_derivative_of_forall hzero,
    signRight_of_eval_ne_zero hne]

/-- A nonzero polynomial has a nonvanishing derivative evaluation by the
time its degree is reached. -/
theorem exists_iterate_derivative_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    ∃ k ≤ p.natDegree, (derivative^[k] p).eval x ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : ∀ k < p.natDegree + 1, (derivative^[k] p).eval x = 0 := by
    intro k hk
    exact h k (Nat.lt_succ_iff.mp hk)
  have hs := signRight_eq_iterate_derivative_of_forall hzero
  have hderiv : derivative^[p.natDegree + 1] p = 0 :=
    iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree)
  rw [hderiv, signRight_zero] at hs
  exact signRight_ne_zero hp hs

/-- The local right sign is witnessed by one derivative evaluation whose
index is bounded by the degree, with all preceding evaluations equal to zero. -/
theorem exists_bounded_derivative_sign_certificate {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    ∃ k ≤ p.natDegree,
      (∀ j < k, (derivative^[j] p).eval x = 0) ∧
      (derivative^[k] p).eval x ≠ 0 ∧
      signRight x p = sign ((derivative^[k] p).eval x) := by
  obtain ⟨m, hmle, hm⟩ := exists_iterate_derivative_eval_ne_zero hp x
  let hex : ∃ k, (derivative^[k] p).eval x ≠ 0 := ⟨m, hm⟩
  let k := Nat.find hex
  have hk : (derivative^[k] p).eval x ≠ 0 := Nat.find_spec hex
  have hkle : k ≤ p.natDegree := (Nat.find_min' hex hm).trans hmle
  have hprev : ∀ j < k, (derivative^[j] p).eval x = 0 := by
    intro j hj
    exact not_ne_iff.mp (Nat.find_min hex hj)
  exact ⟨k, hkle, hprev, hk,
    signRight_eq_sign_eval_iterate_derivative hprev hk⟩

end

end RV.Extensions.RQC.Arithmetic.QE
