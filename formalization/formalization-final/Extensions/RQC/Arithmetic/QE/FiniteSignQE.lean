module

public import Extensions.RQC.Arithmetic.QE.CriticalPointSampling
public import Extensions.RQC.Arithmetic.QE.FiniteSignRoot
public import Extensions.RQC.Arithmetic.Infinity.Definability

@[expose] public section

/-!
# Finite polynomial sign elimination

Every sign word realized by a finite parameterized polynomial family is
realized at a root of the product of its nonzero members, at a root of that
product's derivative, or on one of the two unbounded tails.  The preceding
root-sign and tail-sign compilers make this finite alternative quantifier-free.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial

noncomputable section

variable {σ : Vocabulary} {V : Type} {n : Nat}

/-- The finite collection of sample locations used to decide a sign condition. -/
def SignSampleCondition
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (condition : (Fin n → SignType) → Prop) (ν : V → ℝ) : Prop :=
  (condition (fun i => Infinity.leftTailSign (Q i) ν) ∨
      condition (fun i => Infinity.rightTailSign (Q i) ν)) ∨
    ∃ s : Finset (Fin n), NonzeroStratum Q s ν ∧
      (RootCondition (∏ i ∈ s, Q i) Q condition ν ∨
        RootCondition (∏ i ∈ s, Q i).derivative Q condition ν)

/-- The finite sample condition is quantifier-free definable over the original
rational parameter language. -/
theorem qfDefinable_signSampleCondition
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (condition : (Fin n → SignType) → Prop) :
    QFDefinable σ (SignSampleCondition Q condition) := by
  classical
  have hleft := Infinity.qfDefinable_of_leftTailSigns (σ := σ) Q condition
  have hright := Infinity.qfDefinable_of_rightTailSigns (σ := σ) Q condition
  have hinterior := QFDefinable.exists_fintype (σ := σ)
    (fun s : Finset (Fin n) => fun ν => NonzeroStratum Q s ν ∧
      (RootCondition (∏ i ∈ s, Q i) Q condition ν ∨
        RootCondition (∏ i ∈ s, Q i).derivative Q condition ν))
    (fun s => (QFDefinable.nonzeroStratum Q s).and
      ((qfDefinable_rootCondition (∏ i ∈ s, Q i) Q condition).or
        (qfDefinable_rootCondition (∏ i ∈ s, Q i).derivative Q condition)))
  exact ((hleft.or hright).or hinterior).congr (fun _ => Iff.rfl)

/-- Critical-point sampling is semantically complete for every fixed condition
on the sign word of a finite parameterized family. -/
theorem exists_eval_sign_iff_signSampleCondition
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (condition : (Fin n → SignType) → Prop) (ν : V → ℝ) :
    (∃ x : ℝ, condition (fun i =>
      SignType.sign ((specialize ν (Q i)).eval x))) ↔
      SignSampleCondition Q condition ν := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := exists_nonzeroStratum Q ν
    let P : Polynomial (MvPolynomial V ℚ) := ∏ i ∈ s, Q i
    let ps : Finset (Polynomial ℝ) :=
      Finset.univ.image (fun i => specialize ν (Q i))
    have hP : specialize ν P ≠ 0 := by
      simpa only [P] using specialize_product_ne_zero Q hs
    have hmem (i : Fin n) : specialize ν (Q i) ∈ ps := by
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hP_root : ∀ z, (specialize ν P).eval z = 0 ↔
        ∃ p ∈ ps, p ≠ 0 ∧ p.eval z = 0 := by
      intro z
      rw [show P = ∏ i ∈ s, Q i from rfl,
        eval_specialize_product_eq_zero_iff Q hs z]
      constructor
      · rintro ⟨i, hi, hiz⟩
        exact ⟨specialize ν (Q i), hmem i, hi, hiz⟩
      · rintro ⟨p, hp, hp0, hpz⟩
        rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩
        exact ⟨i, hp0, hpz⟩
    obtain ⟨y, hxy, hlocation⟩ :=
      exists_criticalPoint_representative_of_root_iff ps (specialize ν P)
        hP hP_root x
    have hcondition : condition (fun i =>
        SignType.sign ((specialize ν (Q i)).eval y)) := by
      have heq : (fun i => SignType.sign ((specialize ν (Q i)).eval y)) =
          (fun i => SignType.sign ((specialize ν (Q i)).eval x)) := by
        funext i
        exact (Sampling.SameComparisons.sign_eq hxy (hmem i)).symm
      rw [heq]
      exact hx
    cases hlocation with
    | root hy =>
        exact Or.inr ⟨s, hs, Or.inl ⟨hP, y, hy, hcondition⟩⟩
    | critical hder hy =>
        have hmap : specialize ν P.derivative = (specialize ν P).derivative := by
          simp [specialize]
        exact Or.inr ⟨s, hs, Or.inr
          ⟨by simpa only [P, hmap] using hder,
            y, by simpa only [P, hmap] using hy, hcondition⟩⟩
    | leftTail hroots =>
        apply Or.inl
        apply Or.inl
        have heq : (fun i => SignType.sign ((specialize ν (Q i)).eval y)) =
            (fun i => Infinity.leftTailSign (Q i) ν) := by
          funext i
          by_cases hi : specialize ν (Q i) = 0
          · simp [hi, Infinity.leftTailSign]
          · apply Infinity.sign_eval_eq_leftTailSign_of_lt_roots (Q i) ν y hi
            intro r hr
            apply hroots r
            apply (hP_root r).mpr
            refine ⟨specialize ν (Q i), hmem i, hi, ?_⟩
            simpa only [Polynomial.IsRoot.def] using hr
        rw [← heq]
        exact hcondition
    | rightTail hroots =>
        apply Or.inl
        apply Or.inr
        have heq : (fun i => SignType.sign ((specialize ν (Q i)).eval y)) =
            (fun i => Infinity.rightTailSign (Q i) ν) := by
          funext i
          by_cases hi : specialize ν (Q i) = 0
          · simp [hi, Infinity.rightTailSign]
          · apply Infinity.sign_eval_eq_rightTailSign_of_roots_lt (Q i) ν y hi
            intro r hr
            apply hroots r
            apply (hP_root r).mpr
            refine ⟨specialize ν (Q i), hmem i, hi, ?_⟩
            simpa only [Polynomial.IsRoot.def] using hr
        rw [← heq]
        exact hcondition
  · intro h
    rcases h with (⟨hleft | hright⟩ | ⟨s, hs, hroot | hderivative⟩)
    · exact Infinity.exists_of_leftTailCondition Q ν condition hleft
    · exact Infinity.exists_of_rightTailCondition Q ν condition hright
    · rcases hroot with ⟨-, x, -, hx⟩
      exact ⟨x, hx⟩
    · rcases hderivative with ⟨-, x, -, hx⟩
      exact ⟨x, hx⟩

/-- Existence of a point satisfying any fixed finite sign condition is
quantifier-free definable. -/
theorem qfDefinable_exists_eval_sign
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (condition : (Fin n → SignType) → Prop) :
    QFDefinable σ (fun ν => ∃ x : ℝ, condition (fun i =>
      SignType.sign ((specialize ν (Q i)).eval x))) :=
  (qfDefinable_signSampleCondition Q condition).congr
    (fun ν => (exists_eval_sign_iff_signSampleCondition Q condition ν).symm)

/-- Unconditional finite-sign quantifier elimination for rational polynomial
families in one eliminated real variable. -/
theorem finiteSignQE (σ : Vocabulary) : FiniteSignQEStatement σ := by
  intro V n p condition
  let Q : Fin n → Polynomial (MvPolynomial V ℚ) := fun i => (p i).asFamily
  obtain ⟨χ, hχ, hχsat⟩ :=
    qfDefinable_exists_eval_sign (σ := σ) Q condition
  refine ⟨χ, hχ, ?_⟩
  intro M ν
  have heval :
      (∃ x : ℝ, condition (fun i =>
        SignType.sign ((p i).eval (extend ν x)))) ↔
      (∃ x : ℝ, condition (fun i =>
        SignType.sign ((specialize ν (Q i)).eval x))) := by
    apply exists_congr
    intro x
    have hfun : (fun i => SignType.sign ((p i).eval (extend ν x))) =
        (fun i => SignType.sign ((specialize ν (Q i)).eval x)) := by
      funext i
      congr 1
      simpa only [Q, specialize] using (p i).eval_asFamily ν x |>.symm
    rw [hfun]
  exact heval.trans (hχsat M ν).symm

/-- Full pure-real quantifier elimination, obtained from finite sign
elimination and the checked Boolean/clause reductions. -/
theorem pureRealQE (σ : Vocabulary) : PureRealQEStatement σ :=
  pureRealQE_of_finiteSignQE (finiteSignQE σ)

end

end RV.Extensions.RQC.Arithmetic.QE
