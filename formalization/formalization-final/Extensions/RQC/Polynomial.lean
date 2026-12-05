module

public import Logic

@[expose] public section

namespace RV.Poly

/-- A syntactic degree bound, independent of the values of all parameters. -/
def degreeBound {V : Type} : Poly V → Nat
  | .var _ => 1
  | .const _ => 0
  | .add p q => max p.degreeBound q.degreeBound
  | .sub p q => max p.degreeBound q.degreeBound
  | .mul p q => p.degreeBound + q.degreeBound

/-- Interpret the distinguished variable as `X` and the parameters as constants. -/
noncomputable def asUnivariate {V : Type} (ν : V → ℝ) :
    Poly (Option V) → Polynomial ℝ
  | .var none => Polynomial.X
  | .var (some v) => Polynomial.C (ν v)
  | .const c => Polynomial.C (c : ℝ)
  | .add p q => asUnivariate ν p + asUnivariate ν q
  | .sub p q => asUnivariate ν p - asUnivariate ν q
  | .mul p q => asUnivariate ν p * asUnivariate ν q

theorem eval_asUnivariate {V : Type} (ν : V → ℝ)
    (p : Poly (Option V)) (x : ℝ) :
    (p.asUnivariate ν).eval x = p.eval (extend ν x) := by
  induction p with
  | var v => cases v <;> simp [asUnivariate, eval, extend]
  | const c => simp [asUnivariate, eval]
  | add p q ihp ihq => simp [asUnivariate, eval, ihp, ihq]
  | sub p q ihp ihq => simp [asUnivariate, eval, ihp, ihq]
  | mul p q ihp ihq => simp [asUnivariate, eval, ihp, ihq]

theorem natDegree_asUnivariate_le {V : Type} (ν : V → ℝ)
    (p : Poly (Option V)) :
    (p.asUnivariate ν).natDegree ≤ p.degreeBound := by
  induction p with
  | var v => cases v <;> simp [asUnivariate, degreeBound]
  | const c => simp [asUnivariate, degreeBound]
  | add p q ihp ihq =>
      exact (Polynomial.natDegree_add_le _ _).trans (max_le_max ihp ihq)
  | sub p q ihp ihq =>
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le_max ihp ihq)
  | mul p q ihp ihq =>
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ihp ihq)

theorem degreeBound_rename {V W : Type} (f : V → W) (p : Poly V) :
    (p.rename f).degreeBound = p.degreeBound := by
  induction p with
  | var v => rfl
  | const c => rfl
  | add p q ihp ihq => simp [rename, degreeBound, ihp, ihq]
  | sub p q ihp ihq => simp [rename, degreeBound, ihp, ihq]
  | mul p q ihp ihq => simp [rename, degreeBound, ihp, ihq]

/-- Polynomial substitution used when collecting observations under binders. -/
noncomputable def interpret {V : Type} (ρ : V → Polynomial ℝ) : Poly V → Polynomial ℝ
  | .var v => ρ v
  | .const c => Polynomial.C (c : ℝ)
  | .add p q => interpret ρ p + interpret ρ q
  | .sub p q => interpret ρ p - interpret ρ q
  | .mul p q => interpret ρ p * interpret ρ q

theorem eval_interpret {V : Type} (ρ : V → Polynomial ℝ) (p : Poly V) (x : ℝ) :
    (p.interpret ρ).eval x = p.eval (fun v => (ρ v).eval x) := by
  induction p with
  | var v => rfl
  | const c => simp [interpret, eval]
  | add p q ihp ihq => simp [interpret, eval, ihp, ihq]
  | sub p q ihp ihq => simp [interpret, eval, ihp, ihq]
  | mul p q ihp ihq => simp [interpret, eval, ihp, ihq]

theorem interpret_eq_asUnivariate {V : Type} (ν : V → ℝ) (p : Poly (Option V)) :
    p.interpret (fun v => match v with
      | none => Polynomial.X
      | some w => Polynomial.C (ν w)) = p.asUnivariate ν := by
  induction p with
  | var v => cases v <;> rfl
  | const c => rfl
  | add p q ihp ihq => simp [interpret, asUnivariate, ihp, ihq]
  | sub p q ihp ihq => simp [interpret, asUnivariate, ihp, ihq]
  | mul p q ihp ihq => simp [interpret, asUnivariate, ihp, ihq]

/-- Degree bounds survive specializing all variables to affine polynomials. -/
theorem natDegree_interpret_le {V : Type} (ρ : V → Polynomial ℝ)
    (hρ : ∀ v, (ρ v).natDegree ≤ 1) (p : Poly V) :
    (p.interpret ρ).natDegree ≤ p.degreeBound := by
  induction p with
  | var v => exact hρ v
  | const c => simp [interpret, degreeBound]
  | add p q ihp ihq =>
      exact (Polynomial.natDegree_add_le _ _).trans (max_le_max ihp ihq)
  | sub p q ihp ihq =>
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le_max ihp ihq)
  | mul p q ihp ihq =>
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ihp ihq)

theorem interpret_rename {V W : Type} (f : V → W) (p : Poly V)
    (ρ : W → Polynomial ℝ) :
    (p.rename f).interpret ρ = p.interpret (fun v => ρ (f v)) := by
  induction p with
  | var v => rfl
  | const c => rfl
  | add p q ihp ihq => simp [rename, interpret, ihp, ihq]
  | sub p q ihp ihq => simp [rename, interpret, ihp, ihq]
  | mul p q ihp ihq => simp [rename, interpret, ihp, ihq]

end RV.Poly

namespace RV.ArithAtom

/-- Each comparison observes the sign of its left side minus its right side. -/
def difference {V : Type} : ArithAtom V → Poly V
  | .eq p q | .ne p q | .lt p q | .le p q | .gt p q | .ge p q => .sub p q

theorem eval_iff_of_difference_sign {V : Type} (a : ArithAtom V)
    (ν μ : V → ℝ)
    (hzero : a.difference.eval ν = 0 ↔ a.difference.eval μ = 0)
    (hpos : 0 < a.difference.eval ν ↔ 0 < a.difference.eval μ) :
    a.eval ν ↔ a.eval μ := by
  have hnonpos : a.difference.eval ν ≤ 0 ↔ a.difference.eval μ ≤ 0 := by
    simpa only [not_lt] using not_congr hpos
  have hneg : a.difference.eval ν < 0 ↔ a.difference.eval μ < 0 := by
    constructor
    · intro h
      exact lt_of_le_of_ne (hnonpos.mp h.le) ((not_congr hzero).mp h.ne)
    · intro h
      exact lt_of_le_of_ne (hnonpos.mpr h.le) ((not_congr hzero).mpr h.ne)
  have hnonneg : 0 ≤ a.difference.eval ν ↔ 0 ≤ a.difference.eval μ := by
    simpa only [not_lt] using not_congr hneg
  cases a with
  | eq p q => simpa only [eval, difference, Poly.eval, sub_eq_zero] using hzero
  | ne p q => simpa only [eval, difference, Poly.eval, sub_eq_zero] using not_congr hzero
  | lt p q => simpa only [eval, difference, Poly.eval, sub_lt_zero] using hneg
  | le p q => simpa only [eval, difference, Poly.eval, sub_nonpos] using hnonpos
  | gt p q => simpa only [eval, difference, Poly.eval, sub_pos] using hpos
  | ge p q => simpa only [eval, difference, Poly.eval, sub_nonneg] using hnonneg

end RV.ArithAtom
