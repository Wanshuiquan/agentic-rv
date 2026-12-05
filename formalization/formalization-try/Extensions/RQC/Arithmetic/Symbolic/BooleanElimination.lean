module

public import Extensions.RQC.Arithmetic.Symbolic.LinearElimination

@[expose] public section

/-!
# Eliminating a nondegenerate affine equation from a Boolean body

Every arithmetic atom in a quantifier-free body is denominator-cleared at
the unique root of `a * z + b`.  The sign of `a` selects the positive or
negative atom translation.  Since the source formula explicitly assumes
`a != 0`, these two branches give an unconditional elimination theorem.

DeepSeek Flash identified the `Prop`-to-`Type` elimination restriction for a
proof-indexed translator and proposed recursion on formula syntax.  The
implementation below adapts that pattern to the project syntax and proofs.
-/

namespace RV.Extensions.RQC.Arithmetic.Symbolic

noncomputable section

variable {σ : Vocabulary}

/-- Clear the denominator in every atom of a quantifier-free formula when
the coefficient of the selected affine equation is positive. -/
def clearQFPositive {V : Type} (a b : Poly V) :
    FOFormula σ (Option V) → FOFormula σ V
  | .atom atom => .atom (clearAtomPositive a b atom)
  | .neg φ => .neg (clearQFPositive a b φ)
  | .conj φ ψ => .conj (clearQFPositive a b φ) (clearQFPositive a b ψ)
  | _ => .falsity

/-- Clear the denominator in every atom of a quantifier-free formula when
the coefficient of the selected affine equation is negative. -/
def clearQFNegative {V : Type} (a b : Poly V) :
    FOFormula σ (Option V) → FOFormula σ V
  | .atom atom => .atom (clearAtomNegative a b atom)
  | .neg φ => .neg (clearQFNegative a b φ)
  | .conj φ ψ => .conj (clearQFNegative a b φ) (clearQFNegative a b ψ)
  | _ => .falsity

theorem clearQFPositive_qf {V : Type} (a b : Poly V)
    {φ : FOFormula σ (Option V)} (hφ : QuantifierFreeArithmetic φ) :
    QuantifierFreeArithmetic (clearQFPositive a b φ) := by
  induction hφ with
  | atom atom => simpa [clearQFPositive] using
      (QuantifierFreeArithmetic.atom (σ := σ) (clearAtomPositive a b atom))
  | neg h ih => simpa [clearQFPositive] using
      (QuantifierFreeArithmetic.neg ih)
  | conj h k ih ik => simpa [clearQFPositive] using
      (QuantifierFreeArithmetic.conj ih ik)

theorem clearQFNegative_qf {V : Type} (a b : Poly V)
    {φ : FOFormula σ (Option V)} (hφ : QuantifierFreeArithmetic φ) :
    QuantifierFreeArithmetic (clearQFNegative a b φ) := by
  induction hφ with
  | atom atom => simpa [clearQFNegative] using
      (QuantifierFreeArithmetic.atom (σ := σ) (clearAtomNegative a b atom))
  | neg h ih => simpa [clearQFNegative] using
      (QuantifierFreeArithmetic.neg ih)
  | conj h k ih ik => simpa [clearQFNegative] using
      (QuantifierFreeArithmetic.conj ih ik)

theorem sat_clearQFPositive {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) {φ : FOFormula σ (Option V)}
    (hφ : QuantifierFreeArithmetic φ) (ha : 0 < a.eval ν) :
    FOFormula.sat M t ν (clearQFPositive a b φ) ↔
      FOFormula.sat M t (extend ν (-b.eval ν / a.eval ν)) φ := by
  induction hφ with
  | atom atom => simpa [clearQFPositive, FOFormula.sat] using
      (eval_clearAtomPositive ν a b atom ha)
  | neg h ih => simpa [clearQFPositive, FOFormula.sat] using not_congr ih
  | conj h k ih ik =>
      simpa [clearQFPositive, FOFormula.sat] using and_congr ih ik

theorem sat_clearQFNegative {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) {φ : FOFormula σ (Option V)}
    (hφ : QuantifierFreeArithmetic φ) (ha : a.eval ν < 0) :
    FOFormula.sat M t ν (clearQFNegative a b φ) ↔
      FOFormula.sat M t (extend ν (-b.eval ν / a.eval ν)) φ := by
  induction hφ with
  | atom atom => simpa [clearQFNegative, FOFormula.sat] using
      (eval_clearAtomNegative ν a b atom ha)
  | neg h ih => simpa [clearQFNegative, FOFormula.sat] using not_congr ih
  | conj h k ih ik =>
      simpa [clearQFNegative, FOFormula.sat] using and_congr ih ik

/-- The coefficient condition `a != 0`, lifted under the eliminated binder. -/
def coefficientNonzero {V : Type} (a : Poly V) :
    FOFormula σ (Option V) :=
  .atom (.ne (liftParameter a) .zero)

@[simp] theorem sat_coefficientNonzero {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ) (x : ℝ)
    (a : Poly V) :
    FOFormula.sat M t (extend ν x) (coefficientNonzero a) ↔
      a.eval ν ≠ 0 := by
  simp [coefficientNonzero, FOFormula.sat, ArithAtom.eval,
    Poly.eval, Poly.zero]

/-- The quantifier-free result of eliminating `z` from a nondegenerate
affine equation conjoined with an arbitrary quantifier-free arithmetic body. -/
def eliminateNonzeroAffineQF {V : Type} (a b : Poly V)
    (φ : FOFormula σ (Option V)) :
    FOFormula σ V :=
  let positive :=
    .conj (.atom (.gt a .zero)) (clearQFPositive a b φ)
  let negative :=
    .conj (.atom (.lt a .zero)) (clearQFNegative a b φ)
  FOFormula.or positive negative

theorem eliminateNonzeroAffineQF_qf {V : Type} (a b : Poly V)
    {φ : FOFormula σ (Option V)} (hφ : QuantifierFreeArithmetic φ) :
    QuantifierFreeArithmetic (eliminateNonzeroAffineQF a b φ) := by
  apply qf_or
  · exact .conj (.atom _) (clearQFPositive_qf a b hφ)
  · exact .conj (.atom _) (clearQFNegative_qf a b hφ)

theorem sat_eliminateNonzeroAffineQF {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) (φ : FOFormula σ (Option V)) :
    FOFormula.sat M t ν (eliminateNonzeroAffineQF a b φ) ↔
      ((0 < a.eval ν ∧
          FOFormula.sat M t ν (clearQFPositive a b φ)) ∨
        (a.eval ν < 0 ∧
          FOFormula.sat M t ν (clearQFNegative a b φ))) := by
  simp [eliminateNonzeroAffineQF, FOFormula.or, FOFormula.sat,
    ArithAtom.eval, Poly.eval, Poly.zero]
  tauto

/-- The source fragment: `exists z, a != 0 and a*z+b=0 and φ(z)`. -/
def existsNonzeroAffineQF {V : Type} (a b : Poly V)
    (φ : FOFormula σ (Option V)) : FOFormula σ V :=
  .ex (.conj (coefficientNonzero a) (.conj (affineEquation a b) φ))

theorem sat_existsNonzeroAffineQF {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) (φ : FOFormula σ (Option V)) :
    FOFormula.sat M t ν (existsNonzeroAffineQF a b φ) ↔
      ∃ x : ℝ, a.eval ν ≠ 0 ∧
        (a.eval ν * x + b.eval ν = 0 ∧
          FOFormula.sat M t (extend ν x) φ) := by
  simp [existsNonzeroAffineQF, FOFormula.sat, sat_affineEquation]

/-- Exact, division-free quantifier elimination for an existential containing
an explicit nonzero affine equation and an arbitrary quantifier-free body. -/
theorem eliminate_exists_nonzero_affineQF {V : Type}
    (a b : Poly V) {φ : FOFormula σ (Option V)}
    (hφ : QuantifierFreeArithmetic φ) :
    QuantifierFreeArithmetic (eliminateNonzeroAffineQF a b φ) ∧
      ∀ (M : EventSequence σ) (t : ℝ) (ν : V → ℝ),
        FOFormula.sat M t ν (existsNonzeroAffineQF a b φ) ↔
          FOFormula.sat M t ν (eliminateNonzeroAffineQF a b φ) := by
  refine ⟨eliminateNonzeroAffineQF_qf a b hφ, ?_⟩
  intro M t ν
  rw [sat_existsNonzeroAffineQF, sat_eliminateNonzeroAffineQF]
  constructor
  · rintro ⟨x, ha0, hlinear, hbody⟩
    have hx := eq_neg_div_of_mul_add_eq_zero ha0 hlinear
    rcases lt_or_gt_of_ne ha0 with ha | ha
    · right
      refine ⟨ha, (sat_clearQFNegative M t ν a b hφ ha).mpr ?_⟩
      rwa [← hx]
    · left
      refine ⟨ha, (sat_clearQFPositive M t ν a b hφ ha).mpr ?_⟩
      rwa [← hx]
  · rintro (hpositive | hnegative)
    · obtain ⟨ha, hbody⟩ := hpositive
      refine ⟨-b.eval ν / a.eval ν, ha.ne',
        mul_neg_div_add_eq_zero ha.ne', ?_⟩
      exact (sat_clearQFPositive M t ν a b hφ ha).mp hbody
    · obtain ⟨ha, hbody⟩ := hnegative
      refine ⟨-b.eval ν / a.eval ν, ha.ne,
        mul_neg_div_add_eq_zero ha.ne, ?_⟩
      exact (sat_clearQFNegative M t ν a b hφ ha).mp hbody


/-- A real affine equation is solvable exactly when its coefficient is
nonzero or its constant term is zero. -/
theorem exists_mul_add_eq_zero_iff {A B : ℝ} :
    (∃ x : ℝ, A * x + B = 0) ↔ A ≠ 0 ∨ B = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hA : A = 0
    · right
      simpa [hA] using hx
    · exact Or.inl hA
  · rintro (hA | hB)
    · exact ⟨-B / A, mul_neg_div_add_eq_zero hA⟩
    · exact ⟨0, by simp [hB]⟩

/-- Eliminate an affine equation when the remaining body does not mention
the eliminated variable.  This includes the degenerate `a = 0` branch. -/
def eliminateAffineIndependent {V : Type} (a b : Poly V)
    (ψ : FOFormula σ V) : FOFormula σ V :=
  .conj
    (FOFormula.or (.atom (.ne a .zero)) (.atom (.eq b .zero)))
    ψ

theorem eliminateAffineIndependent_qf {V : Type} (a b : Poly V)
    {ψ : FOFormula σ V} (hψ : QuantifierFreeArithmetic ψ) :
    QuantifierFreeArithmetic (eliminateAffineIndependent a b ψ) :=
  .conj (qf_or (.atom _) (.atom _)) hψ

/-- Source syntax for an affine equation conjoined with a body lifted from
the parameter context. -/
def existsAffineIndependent {V : Type} (a b : Poly V)
    (ψ : FOFormula σ V) : FOFormula σ V :=
  .ex (.conj (affineEquation a b) (FOFormula.rename some ψ))

theorem sat_existsAffineIndependent {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) (ψ : FOFormula σ V) :
    FOFormula.sat M t ν (existsAffineIndependent a b ψ) ↔
      ∃ x : ℝ, a.eval ν * x + b.eval ν = 0 ∧
        FOFormula.sat M t ν ψ := by
  simp [existsAffineIndependent, FOFormula.sat, sat_affineEquation,
    FOFormula.sat_rename]

theorem sat_eliminateAffineIndependent {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) (ψ : FOFormula σ V) :
    FOFormula.sat M t ν (eliminateAffineIndependent a b ψ) ↔
      (a.eval ν ≠ 0 ∨ b.eval ν = 0) ∧ FOFormula.sat M t ν ψ := by
  simp [eliminateAffineIndependent, FOFormula.or, FOFormula.sat,
    ArithAtom.eval, Poly.eval, Poly.zero]
  tauto

/-- Exact elimination for an affine equation whose other conjunct is
independent of the eliminated variable, including `a = 0`. -/
theorem eliminate_exists_affineIndependent {V : Type}
    (a b : Poly V) {ψ : FOFormula σ V}
    (hψ : QuantifierFreeArithmetic ψ) :
    QuantifierFreeArithmetic (eliminateAffineIndependent a b ψ) ∧
      ∀ (M : EventSequence σ) (t : ℝ) (ν : V → ℝ),
        FOFormula.sat M t ν (existsAffineIndependent a b ψ) ↔
          FOFormula.sat M t ν (eliminateAffineIndependent a b ψ) := by
  refine ⟨eliminateAffineIndependent_qf a b hψ, ?_⟩
  intro M t ν
  rw [sat_existsAffineIndependent, sat_eliminateAffineIndependent]
  constructor
  · rintro ⟨x, hlinear, hψsat⟩
    exact ⟨exists_mul_add_eq_zero_iff.mp ⟨x, hlinear⟩, hψsat⟩
  · rintro ⟨hsolvable, hψsat⟩
    obtain ⟨x, hlinear⟩ := exists_mul_add_eq_zero_iff.mpr hsolvable
    exact ⟨x, hlinear, hψsat⟩

end

end RV.Extensions.RQC.Arithmetic.Symbolic
