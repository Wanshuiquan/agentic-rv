module

public import Extensions.RQC.Arithmetic.Symbolic.Atoms

@[expose] public section

/-!
# A linear-equation step for pure quantifier elimination

For nonzero leading coefficient, `a * z + b = 0` has the unique solution
`-b/a`; the translated atoms contain no division.  When `a = b = 0`, the
linear equation disappears, so the remaining existential atom is passed to a
quantifier-free residual supplied by the next QE step.
-/

namespace RV.Extensions.RQC.Arithmetic.Symbolic

noncomputable section

variable {σ : Vocabulary}

/-- Lift a parameter polynomial under one ordinary real binder. -/
def liftParameter {V : Type} (p : Poly V) : Poly (Option V) :=
  p.rename some

@[simp] theorem eval_liftParameter {V : Type} (p : Poly V)
    (ν : V → ℝ) (x : ℝ) :
    (liftParameter p).eval (extend ν x) = p.eval ν := by
  rw [liftParameter, Poly.eval_rename]
  rfl

/-- The division-free syntax `a * z + b`. -/
def affinePolynomial {V : Type} (a b : Poly V) : Poly (Option V) :=
  .add (.mul (liftParameter a) (.var none)) (liftParameter b)

@[simp] theorem eval_affinePolynomial {V : Type} (a b : Poly V)
    (ν : V → ℝ) (x : ℝ) :
    (affinePolynomial a b).eval (extend ν x) =
      a.eval ν * x + b.eval ν := by
  simp [affinePolynomial, Poly.eval]

/-- Formula asserting the selected affine equation. -/
def affineEquation {V : Type} (a b : Poly V) :
    FOFormula σ (Option V) :=
  .atom (.eq (affinePolynomial a b) .zero)

@[simp] theorem sat_affineEquation {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ) (x : ℝ)
    (a b : Poly V) :
    FOFormula.sat M t (extend ν x) (affineEquation a b) ↔
      a.eval ν * x + b.eval ν = 0 := by
  simp [affineEquation, FOFormula.sat, ArithAtom.eval, Poly.eval, Poly.zero]

/-- Quantifier-free formulas are closed under the encoded disjunction. -/
theorem qf_or {V : Type} {φ ψ : FOFormula σ V}
    (hφ : QuantifierFreeArithmetic φ)
    (hψ : QuantifierFreeArithmetic ψ) :
    QuantifierFreeArithmetic (FOFormula.or φ ψ) :=
  .neg (.conj (.neg hφ) (.neg hψ))

/-- The three coefficient branches.  The only input not constructed here is
the residual for the degenerate branch `a = b = 0`. -/
def eliminateLinearAtom {V : Type} (a b : Poly V)
    (atom : ArithAtom (Option V)) (residual : FOFormula σ V) :
    FOFormula σ V :=
  let degenerate :=
    .conj (.atom (.eq a .zero))
      (.conj (.atom (.eq b .zero)) residual)
  let positive :=
    .conj (.atom (.gt a .zero))
      (.atom (clearAtomPositive a b atom))
  let negative :=
    .conj (.atom (.lt a .zero))
      (.atom (clearAtomNegative a b atom))
  FOFormula.or degenerate (FOFormula.or positive negative)

theorem eliminateLinearAtom_qf {V : Type} (a b : Poly V)
    (atom : ArithAtom (Option V)) {residual : FOFormula σ V}
    (hresidual : QuantifierFreeArithmetic residual) :
    QuantifierFreeArithmetic
      (eliminateLinearAtom a b atom residual) := by
  apply qf_or
  · exact .conj (.atom _) (.conj (.atom _) hresidual)
  · apply qf_or
    · exact .conj (.atom _) (.atom _)
    · exact .conj (.atom _) (.atom _)

theorem sat_eliminateLinearAtom {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) (atom : ArithAtom (Option V))
    (residual : FOFormula σ V) :
    FOFormula.sat M t ν (eliminateLinearAtom a b atom residual) ↔
      ((a.eval ν = 0 ∧ b.eval ν = 0 ∧
          FOFormula.sat M t ν residual) ∨
        ((0 < a.eval ν ∧ (clearAtomPositive a b atom).eval ν) ∨
          (a.eval ν < 0 ∧ (clearAtomNegative a b atom).eval ν))) := by
  simp [eliminateLinearAtom, FOFormula.or, FOFormula.sat,
    ArithAtom.eval, Poly.eval, Poly.zero]
  tauto

theorem sat_exists_affineAtom {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (a b : Poly V) (atom : ArithAtom (Option V)) :
    FOFormula.sat M t ν
        (.ex (.conj (affineEquation a b) (.atom atom))) ↔
      ∃ x : ℝ, a.eval ν * x + b.eval ν = 0 ∧
        atom.eval (extend ν x) := by
  simp [FOFormula.sat, sat_affineEquation]

theorem eq_neg_div_of_mul_add_eq_zero {A B x : ℝ}
    (hA : A ≠ 0) (h : A * x + B = 0) :
    x = -B / A := by
  apply (eq_div_iff hA).2
  nlinarith

theorem mul_neg_div_add_eq_zero {A B : ℝ} (hA : A ≠ 0) :
    A * (-B / A) + B = 0 := by
  field_simp
  ring

/-- One exact QE reduction step.  The result is quantifier-free and contains
no division.  The residual equivalence is needed only when the selected
linear equation degenerates to `0 = 0`. -/
theorem eliminate_exists_affineAtom {V : Type}
    (a b : Poly V) (atom : ArithAtom (Option V))
    (residual : FOFormula σ V)
    (hresidualQF : QuantifierFreeArithmetic residual)
    (hresidual : ∀ (M : EventSequence σ) (t : ℝ) (ν : V → ℝ),
      FOFormula.sat M t ν residual ↔
        ∃ x : ℝ, atom.eval (extend ν x)) :
    QuantifierFreeArithmetic
        (eliminateLinearAtom a b atom residual) ∧
      ∀ (M : EventSequence σ) (t : ℝ) (ν : V → ℝ),
        FOFormula.sat M t ν
            (.ex (.conj (affineEquation a b) (.atom atom))) ↔
          FOFormula.sat M t ν
            (eliminateLinearAtom a b atom residual) := by
  refine ⟨eliminateLinearAtom_qf a b atom hresidualQF, ?_⟩
  intro M t ν
  rw [sat_exists_affineAtom, sat_eliminateLinearAtom]
  constructor
  · rintro ⟨x, hlinear, hatom⟩
    by_cases ha0 : a.eval ν = 0
    · left
      refine ⟨ha0, ?_, (hresidual M t ν).mpr ⟨x, hatom⟩⟩
      simpa [ha0] using hlinear
    · rcases lt_or_gt_of_ne ha0 with ha | ha
      · right; right
        refine ⟨ha, ?_⟩
        apply (eval_clearAtomNegative ν a b atom ha).mpr
        have hx := eq_neg_div_of_mul_add_eq_zero ha0 hlinear
        rwa [← hx]
      · right; left
        refine ⟨ha, ?_⟩
        apply (eval_clearAtomPositive ν a b atom ha).mpr
        have hx := eq_neg_div_of_mul_add_eq_zero ha0 hlinear
        rwa [← hx]
  · rintro (hdegenerate | hnonzero)
    · obtain ⟨ha0, hb0, hres⟩ := hdegenerate
      obtain ⟨x, hx⟩ := (hresidual M t ν).mp hres
      exact ⟨x, by simp [ha0, hb0], hx⟩
    · rcases hnonzero with hpositive | hnegative
      · obtain ⟨ha, hatom⟩ := hpositive
        refine ⟨-b.eval ν / a.eval ν,
          mul_neg_div_add_eq_zero ha.ne', ?_⟩
        exact (eval_clearAtomPositive ν a b atom ha).mp hatom
      · obtain ⟨ha, hatom⟩ := hnegative
        refine ⟨-b.eval ν / a.eval ν,
          mul_neg_div_add_eq_zero ha.ne, ?_⟩
        exact (eval_clearAtomNegative ν a b atom ha).mp hatom

end

end RV.Extensions.RQC.Arithmetic.Symbolic
