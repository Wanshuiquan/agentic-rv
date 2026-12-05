module

public import Extensions.Route2.ActiveDomain

@[expose] public section

namespace RV

namespace Poly

/-- Exact evaluation of polynomial syntax over a rational valuation. -/
def evalRat {V : Type} (ν : V → ℚ) : Poly V → ℚ
  | .var x => ν x
  | .const q => q
  | .add p q => evalRat ν p + evalRat ν q
  | .sub p q => evalRat ν p - evalRat ν q
  | .mul p q => evalRat ν p * evalRat ν q

/-- Exact rational polynomial evaluation commutes with the canonical embedding
into the real semantics used by the logic. -/
@[simp] theorem cast_evalRat {V : Type} (ν : V → ℚ) (p : Poly V) :
    ((evalRat ν p : ℚ) : ℝ) = eval (fun x => ((ν x : ℚ) : ℝ)) p := by
  induction p with
  | var x => rfl
  | const q => rfl
  | add p q ihp ihq => simp [evalRat, eval, ihp, ihq]
  | sub p q ihp ihq => simp [evalRat, eval, ihp, ihq]
  | mul p q ihp ihq => simp [evalRat, eval, ihp, ihq]

end Poly

namespace ArithAtom

/-- Exact rational truth definition for arithmetic atoms. -/
def evalRat {V : Type} (ν : V → ℚ) : ArithAtom V → Prop
  | .eq p q => Poly.evalRat ν p = Poly.evalRat ν q
  | .ne p q => Poly.evalRat ν p ≠ Poly.evalRat ν q
  | .lt p q => Poly.evalRat ν p < Poly.evalRat ν q
  | .le p q => Poly.evalRat ν p ≤ Poly.evalRat ν q
  | .gt p q => Poly.evalRat ν p > Poly.evalRat ν q
  | .ge p q => Poly.evalRat ν p ≥ Poly.evalRat ν q

/-- Rational comparison and real comparison agree after casting the complete
valuation. This covers all six arithmetic atom constructors. -/
@[simp] theorem evalRat_iff_eval {V : Type} (ν : V → ℚ)
    (a : ArithAtom V) :
    evalRat ν a ↔ eval (fun x => ((ν x : ℚ) : ℝ)) a := by
  cases a with
  | eq p q =>
      simp only [evalRat, eval]
      rw [← Poly.cast_evalRat ν p, ← Poly.cast_evalRat ν q]
      exact Rat.cast_inj.symm
  | ne p q =>
      simp only [evalRat, eval]
      rw [← Poly.cast_evalRat ν p, ← Poly.cast_evalRat ν q]
      exact not_congr Rat.cast_inj.symm
  | lt p q =>
      simp only [evalRat, eval]
      rw [← Poly.cast_evalRat ν p, ← Poly.cast_evalRat ν q]
      exact Rat.cast_lt.symm
  | le p q =>
      simp only [evalRat, eval]
      rw [← Poly.cast_evalRat ν p, ← Poly.cast_evalRat ν q]
      exact Rat.cast_le.symm
  | gt p q =>
      simp only [evalRat, eval]
      rw [← Poly.cast_evalRat ν p, ← Poly.cast_evalRat ν q]
      exact Rat.cast_lt.symm
  | ge p q =>
      simp only [evalRat, eval]
      rw [← Poly.cast_evalRat ν p, ← Poly.cast_evalRat ν q]
      exact Rat.cast_le.symm

end ArithAtom

end RV
