module

public import Extensions.UniformTC0.LIA.Embedded

@[expose] public section

/-!
# Scaled affine substitution

An integer represented by `D * x = t` cannot in general be substituted by an
affine quotient `t / D`: that quotient is not an affine term.  This module
instead multiplies every arithmetic atom through by the fixed positive scale
`D`.  It is the arithmetic core of symbolic cut-and-residue sampling.
-/

namespace RV.Extensions.UniformTC0.LIA

namespace Affine

/-- Replace every source variable by a numerator.  Constants are multiplied
by the common denominator, so the result denotes `D` times the source term. -/
def scaledMap {S : Type u} {T : Type v} (D : Nat) (ρ : S → Affine T) :
    Affine S → Affine T
  | .const z => .const ((D : Int) * z)
  | .var x => ρ x
  | .add p q => .add (scaledMap D ρ p) (scaledMap D ρ q)
  | .neg p => .neg (scaledMap D ρ p)
  | .smul a p => .smul a (scaledMap D ρ p)

@[simp] theorem eval_scaledMap {S : Type u} {T : Type v} (D : Nat)
    (ρ : S → Affine T) (μ : S → Int) (ν : T → Int)
    (hρ : ∀ x, (ρ x).eval ν = (D : Int) * μ x) (p : Affine S) :
    (scaledMap D ρ p).eval ν = (D : Int) * p.eval μ := by
  induction p with
  | const z => simp [scaledMap, eval]
  | var x => simpa [scaledMap, eval] using hρ x
  | add p q ihp ihq => simp [scaledMap, eval, ihp, ihq, mul_add]
  | neg p ih => simp [scaledMap, eval, ih]
  | smul a p ih => simp [scaledMap, eval, ih]; ring

end Affine

namespace Congruence

/-- Multiply a congruence through by the common denominator. -/
def scaledMap {S : Type u} {T : Type v} (D : Nat) (hD : 0 < D)
    (ρ : S → Affine T) (c : Congruence S) : Congruence T where
  modulus := D * c.modulus
  positive := Nat.mul_pos hD c.positive
  residue := (D : Int) * c.residue
  term := c.term.scaledMap D ρ

private theorem int_mul_dvd_mul_iff {D q z : Int} (hD : D ≠ 0) :
    D * q ∣ D * z ↔ q ∣ z := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ hD
    simpa [mul_assoc] using hk
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

theorem eval_scaledMap {S : Type u} {T : Type v} (D : Nat) (hD : 0 < D)
    (ρ : S → Affine T) (c : Congruence S) (μ : S → Int) (ν : T → Int)
    (hρ : ∀ x, (ρ x).eval ν = (D : Int) * μ x) :
    (c.scaledMap D hD ρ).eval ν ↔ c.eval μ := by
  simp only [eval, scaledMap, Affine.eval_scaledMap D ρ μ ν hρ]
  rw [show ((D * c.modulus : Nat) : Int) = (D : Int) * (c.modulus : Int) by simp]
  rw [show (D : Int) * c.term.eval μ - (D : Int) * c.residue =
      (D : Int) * (c.term.eval μ - c.residue) by ring]
  exact int_mul_dvd_mul_iff (by exact_mod_cast (ne_of_gt hD))

end Congruence

namespace Atom

/-- Scale an arithmetic atom after replacing variables by their numerators. -/
def scaledMap {S : Type u} {T : Type v} (D : Nat) (hD : 0 < D)
    (ρ : S → Affine T) : Atom S → Atom T
  | .eq p q => .eq (p.scaledMap D ρ) (q.scaledMap D ρ)
  | .le p q => .le (p.scaledMap D ρ) (q.scaledMap D ρ)
  | .lt p q => .lt (p.scaledMap D ρ) (q.scaledMap D ρ)
  | .congr c => .congr (c.scaledMap D hD ρ)

theorem eval_scaledMap {S : Type u} {T : Type v} (D : Nat) (hD : 0 < D)
    (ρ : S → Affine T) (a : Atom S) (μ : S → Int) (ν : T → Int)
    (hρ : ∀ x, (ρ x).eval ν = (D : Int) * μ x) :
    (a.scaledMap D hD ρ).eval ν ↔ a.eval μ := by
  cases a with
  | eq p q =>
      simp only [scaledMap, eval, Affine.eval_scaledMap D ρ μ ν hρ]
      constructor
      · intro h
        exact mul_left_cancel₀
          (show (D : Int) ≠ 0 by exact_mod_cast (ne_of_gt hD)) h
      · exact congrArg (fun z : Int => (D : Int) * z)
  | le p q =>
      simp only [scaledMap, eval, Affine.eval_scaledMap D ρ μ ν hρ]
      have hD' : (0 : Int) < D := by exact_mod_cast hD
      constructor <;> intro h <;> nlinarith
  | lt p q =>
      simp only [scaledMap, eval, Affine.eval_scaledMap D ρ μ ν hρ]
      have hD' : (0 : Int) < D := by exact_mod_cast hD
      constructor <;> intro h <;> nlinarith
  | congr c => exact Congruence.eval_scaledMap D hD ρ c μ ν hρ

end Atom

end RV.Extensions.UniformTC0.LIA
