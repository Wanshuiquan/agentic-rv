import CrvBlock6.Hormander1D
import Mathlib.NumberTheory.Real.Irrational

open Set

theorem sqrtTwoExists : ∃ x : ℝ, x * x = 2 := by
  refine ⟨Real.sqrt 2, ?_⟩
  rw [← pow_two]
  exact Real.sq_sqrt (by norm_num)

theorem polynomialZeroBetween (p : Polynomial ℝ) (a b : ℝ)
    (hab : a ≤ b) (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) :
    ∃ x ∈ Icc a b, p.eval x = 0 := by
  exact intermediate_value_Icc hab p.continuous.continuousOn ⟨ha, hb⟩

theorem hornerListZeroBetween (p : List ℚ) (a b : ℝ)
    (hab : a ≤ b) (ha : CRV.evalPolyR a p ≤ 0) (hb : 0 ≤ CRV.evalPolyR b p) :
    ∃ x ∈ Icc a b, CRV.evalPolyR x p = 0 := by
  rw [← CRV.toRealPoly_eval] at ha hb
  obtain ⟨x, hx, hr⟩ := polynomialZeroBetween (CRV.toRealPoly p) a b hab ha hb
  exact ⟨x, hx, by simpa only [CRV.toRealPoly_eval] using hr⟩

theorem rationalSquareTwoImpossible : ¬ (∃ q : ℚ, q * q = 2) := by
  rintro ⟨q, hq⟩
  have hqr : (q : ℝ) ^ 2 = 2 := by
    exact_mod_cast ((pow_two q).trans hq)
  have heq : Real.sqrt 2 = |(q : ℝ)| := by
    rw [← hqr, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|q|, by simpa only [Rat.cast_abs] using heq.symm⟩

theorem sqrtTwoContract :
    CRV.nraDecide1 CRV.sqrt2Formula = true ∧ (∃ z : ℝ, z * z = 2 ∧ z > 1) := by
  simpa only [pow_two, sub_eq_zero] using CRV.nra_sqrt2_example

def hornerQ (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c + x * hornerQ x cs

theorem hornerQ_cast (x : ℚ) (p : List ℚ) :
    (hornerQ x p : ℝ) = CRV.evalPolyR x p := by
  induction p <;> simp [hornerQ, CRV.evalPolyR, *]

def checkBracket (p : List ℚ) (a b : ℚ) : Bool :=
  decide (a ≤ b ∧ hornerQ a p ≤ 0 ∧ 0 ≤ hornerQ b p)

theorem checkBracket_iff (p : List ℚ) (a b : ℚ) :
    checkBracket p a b = true ↔
      (a : ℝ) ≤ b ∧ CRV.evalPolyR a p ≤ 0 ∧ 0 ≤ CRV.evalPolyR b p := by
  simp only [checkBracket, decide_eq_true_eq, ← hornerQ_cast]
  norm_cast

theorem checkBracket_sound (p : List ℚ) (a b : ℚ) (h : checkBracket p a b = true) :
    CRV.nraDecide1 (.atom p .eq) = true := by
  obtain ⟨hab, ha, hb⟩ := (checkBracket_iff p a b).mp h
  obtain ⟨x, _, hx⟩ := hornerListZeroBetween p a b hab ha hb
  apply (CRV.nraDecide1_sound _).mpr
  exact ⟨x, by simpa [CRV.BoolNRA.eval, CRV.CmpOp.eval] using hx⟩

example : CRV.nraDecide1 (.atom [-2, 0, 1] .eq) = true :=
  checkBracket_sound _ 1 2 (by norm_num [checkBracket, hornerQ])

open Lean in
run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``checkBracket_iff, ``checkBracket_sound, ``sqrtTwoContract, ``sqrtTwoExists, ``polynomialZeroBetween,
      ``hornerListZeroBetween, ``rationalSquareTwoImpossible] do
    let unexpected := (← Lean.collectAxioms theoremName).filter fun name => !allowed.contains name
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {theoremName}: {unexpected}"

#print axioms sqrtTwoExists
#print axioms polynomialZeroBetween
#print axioms hornerListZeroBetween
#print axioms rationalSquareTwoImpossible

#print axioms sqrtTwoContract
#print axioms checkBracket_sound
