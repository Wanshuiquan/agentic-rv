module

public import Extensions.RQC.Polynomial
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

namespace RV.Poly

noncomputable section

/-- The exact rational multivariate polynomial represented by the syntax. -/
def toMvPolynomial {V : Type} : Poly V → MvPolynomial V ℚ
  | .var v => .X v
  | .const c => .C c
  | .add p q => p.toMvPolynomial + q.toMvPolynomial
  | .sub p q => p.toMvPolynomial - q.toMvPolynomial
  | .mul p q => p.toMvPolynomial * q.toMvPolynomial

theorem eval_toMvPolynomial {V : Type} (ν : V → ℝ) (p : Poly V) :
    MvPolynomial.eval₂ (Rat.castHom ℝ) ν p.toMvPolynomial = p.eval ν := by
  induction p <;> simp_all [toMvPolynomial, eval]

/-- Every rational multivariate polynomial is expressible in the original syntax. -/
theorem toMvPolynomial_surjective {V : Type} :
    Function.Surjective (toMvPolynomial : Poly V → MvPolynomial V ℚ) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨.const c, rfl⟩
  | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      exact ⟨.add p' q', rfl⟩
  | mul_X p v hp =>
      obtain ⟨p', rfl⟩ := hp
      exact ⟨.mul p' (.var v), rfl⟩

def ofMvPolynomial {V : Type} (p : MvPolynomial V ℚ) : Poly V :=
  Classical.choose (toMvPolynomial_surjective p)

theorem toMvPolynomial_ofMvPolynomial {V : Type} (p : MvPolynomial V ℚ) :
    (ofMvPolynomial p).toMvPolynomial = p :=
  Classical.choose_spec (toMvPolynomial_surjective p)

theorem eval_ofMvPolynomial {V : Type} (ν : V → ℝ) (p : MvPolynomial V ℚ) :
    (ofMvPolynomial p).eval ν = MvPolynomial.eval₂ (Rat.castHom ℝ) ν p := by
  rw [← eval_toMvPolynomial, toMvPolynomial_ofMvPolynomial]

/-- A polynomial in the eliminated variable with rational-polynomial coefficients. -/
def asFamily {V : Type} : Poly (Option V) → Polynomial (MvPolynomial V ℚ)
  | .var none => .X
  | .var (some v) => .C (.X v)
  | .const c => .C (.C c)
  | .add p q => p.asFamily + q.asFamily
  | .sub p q => p.asFamily - q.asFamily
  | .mul p q => p.asFamily * q.asFamily

theorem map_asFamily {V : Type} (ν : V → ℝ) (p : Poly (Option V)) :
    p.asFamily.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) ν) = p.asUnivariate ν := by
  induction p with
  | var v => cases v <;> simp [asFamily, asUnivariate]
  | const c => simp [asFamily, asUnivariate]
  | add p q hp hq => simp [asFamily, asUnivariate, hp, hq]
  | sub p q hp hq => simp [asFamily, asUnivariate, hp, hq]
  | mul p q hp hq => simp [asFamily, asUnivariate, hp, hq]

theorem eval_asFamily {V : Type} (ν : V → ℝ) (p : Poly (Option V)) (x : ℝ) :
    (p.asFamily.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) ν)).eval x =
      p.eval (extend ν x) := by
  rw [map_asFamily, eval_asUnivariate]

end

end RV.Poly
