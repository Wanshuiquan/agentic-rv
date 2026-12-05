module

public import Extensions.RQC.Arithmetic.Infinity.TailSigns

@[expose] public section

/-!
# Quantifier-free definability of tail signs

Specialization can lower degree.  We therefore split into the finitely many
possible specialized degrees.  On degree `d`, the right-tail sign is the sign
of coefficient `d`, while the left-tail sign is the sign of that coefficient
multiplied by `(-1)^d`.  All coefficient expressions remain rational
multivariate polynomials.
-/

namespace RV.Extensions.RQC.Arithmetic.Infinity

noncomputable section

/-- Rational parameter polynomial representing the parity-adjusted
coefficient used at negative infinity. -/
def parityCoefficient {V : Type} (P : Polynomial (MvPolynomial V ℚ))
    (d : Nat) : MvPolynomial V ℚ :=
  .C ((-1 : ℚ) ^ d) * P.coeff d

@[simp] theorem eval_parityCoefficient {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (d : Nat) (ν : V → ℝ) :
    MvPolynomial.eval₂ (Rat.castHom ℝ) ν (parityCoefficient P d) =
      MvPolynomial.eval₂ (Rat.castHom ℝ) ν (P.coeff d) * (-1 : ℝ) ^ d := by
  simp [parityCoefficient, mul_comm]

/-- Degree-stratified characterization of a right-tail sign. -/
theorem rightTailSign_eq_iff {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) (s : SignType) :
    rightTailSign P ν = s ↔
      ∃ d : Fin (P.natDegree + 1),
        (specialize ν P).natDegree = d.val ∧
          SignType.sign
            (MvPolynomial.eval₂ (Rat.castHom ℝ) ν (P.coeff d.val)) = s := by
  have hdeg : (specialize ν P).natDegree ≤ P.natDegree := by
    exact Polynomial.natDegree_map_le
  constructor
  · intro hs
    let d : Fin (P.natDegree + 1) :=
      ⟨(specialize ν P).natDegree, Nat.lt_succ_iff.mpr hdeg⟩
    refine ⟨d, rfl, ?_⟩
    rw [← specialize_coeff]
    simpa only [rightTailSign, Polynomial.leadingCoeff] using hs
  · rintro ⟨d, hd, hs⟩
    rw [rightTailSign, Polynomial.leadingCoeff, hd, specialize_coeff]
    exact hs

/-- Degree-stratified characterization of a left-tail sign. -/
theorem leftTailSign_eq_iff {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) (s : SignType) :
    leftTailSign P ν = s ↔
      ∃ d : Fin (P.natDegree + 1),
        (specialize ν P).natDegree = d.val ∧
          SignType.sign
            (MvPolynomial.eval₂ (Rat.castHom ℝ) ν
              (parityCoefficient P d.val)) = s := by
  have hdeg : (specialize ν P).natDegree ≤ P.natDegree := by
    exact Polynomial.natDegree_map_le
  constructor
  · intro hs
    let d : Fin (P.natDegree + 1) :=
      ⟨(specialize ν P).natDegree, Nat.lt_succ_iff.mpr hdeg⟩
    refine ⟨d, rfl, ?_⟩
    rw [eval_parityCoefficient, ← specialize_coeff]
    simpa only [leftTailSign, Polynomial.leadingCoeff] using hs
  · rintro ⟨d, hd, hs⟩
    rw [leftTailSign, Polynomial.leadingCoeff, hd, specialize_coeff]
    simpa only [eval_parityCoefficient] using hs

/-- Equality to a prescribed right-tail sign is quantifier-free definable
over the original rational parameter language. -/
theorem qfDefinable_rightTailSign_eq {σ : Vocabulary} {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (s : SignType) :
    QFDefinable σ (fun ν => rightTailSign P ν = s) := by
  classical
  have h := QFDefinable.exists_fintype (σ := σ)
    (fun d : Fin (P.natDegree + 1) => fun ν =>
      (specialize ν P).natDegree = d.val ∧
        SignType.sign
          (MvPolynomial.eval₂ (Rat.castHom ℝ) ν (P.coeff d.val)) = s)
    (fun d => (QFDefinable.specialize_natDegree_eq P d.val).and
      (QFDefinable.polynomial_sign (P.coeff d.val) s))
  exact h.congr (fun ν => (rightTailSign_eq_iff P ν s).symm)

/-- Equality to a prescribed left-tail sign is quantifier-free definable
over the original rational parameter language. -/
theorem qfDefinable_leftTailSign_eq {σ : Vocabulary} {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (s : SignType) :
    QFDefinable σ (fun ν => leftTailSign P ν = s) := by
  classical
  have h := QFDefinable.exists_fintype (σ := σ)
    (fun d : Fin (P.natDegree + 1) => fun ν =>
      (specialize ν P).natDegree = d.val ∧
        SignType.sign
          (MvPolynomial.eval₂ (Rat.castHom ℝ) ν
            (parityCoefficient P d.val)) = s)
    (fun d => (QFDefinable.specialize_natDegree_eq P d.val).and
      (QFDefinable.polynomial_sign (parityCoefficient P d.val) s))
  exact h.congr (fun ν => (leftTailSign_eq_iff P ν s).symm)

/-- Any condition on the complete right-tail sign word of a finite family is
quantifier-free definable. -/
theorem qfDefinable_of_rightTailSigns {σ : Vocabulary} {I V : Type}
    [Fintype I] (P : I → Polynomial (MvPolynomial V ℚ))
    (condition : (I → SignType) → Prop) :
    QFDefinable σ (fun ν => condition (fun i => rightTailSign (P i) ν)) := by
  classical
  have h := QFDefinable.exists_fintype (σ := σ)
    (fun signs : I → SignType => fun ν =>
      condition signs ∧ ∀ i, rightTailSign (P i) ν = signs i)
    (fun signs => (QFDefinable.const (condition signs)).and
      (QFDefinable.forall_fintype _
        (fun i => qfDefinable_rightTailSign_eq (P i) (signs i))))
  apply h.congr
  intro ν
  constructor
  · rintro ⟨signs, hs, heq⟩
    simpa only [funext heq] using hs
  · intro hν
    exact ⟨_, hν, fun _ => rfl⟩

/-- Any condition on the complete left-tail sign word of a finite family is
quantifier-free definable. -/
theorem qfDefinable_of_leftTailSigns {σ : Vocabulary} {I V : Type}
    [Fintype I] (P : I → Polynomial (MvPolynomial V ℚ))
    (condition : (I → SignType) → Prop) :
    QFDefinable σ (fun ν => condition (fun i => leftTailSign (P i) ν)) := by
  classical
  have h := QFDefinable.exists_fintype (σ := σ)
    (fun signs : I → SignType => fun ν =>
      condition signs ∧ ∀ i, leftTailSign (P i) ν = signs i)
    (fun signs => (QFDefinable.const (condition signs)).and
      (QFDefinable.forall_fintype _
        (fun i => qfDefinable_leftTailSign_eq (P i) (signs i))))
  apply h.congr
  intro ν
  constructor
  · rintro ⟨signs, hs, heq⟩
    simpa only [funext heq] using hs
  · intro hν
    exact ⟨_, hν, fun _ => rfl⟩

/-- A condition true of the right-tail word is realized by evaluations at one
finite point. -/
theorem exists_of_rightTailCondition {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ)
    (condition : (I → SignType) → Prop)
    (h : condition (fun i => rightTailSign (P i) ν)) :
    ∃ x : ℝ, condition (fun i =>
      SignType.sign ((specialize ν (P i)).eval x)) := by
  obtain ⟨x, hx⟩ := exists_realize_rightTailSigns P ν
  exact ⟨x, by simpa only [funext hx] using h⟩

/-- A condition true of the left-tail word is realized by evaluations at one
finite point. -/
theorem exists_of_leftTailCondition {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ)
    (condition : (I → SignType) → Prop)
    (h : condition (fun i => leftTailSign (P i) ν)) :
    ∃ x : ℝ, condition (fun i =>
      SignType.sign ((specialize ν (P i)).eval x)) := by
  obtain ⟨x, hx⟩ := exists_realize_leftTailSigns P ν
  exact ⟨x, by simpa only [funext hx] using h⟩

end

end RV.Extensions.RQC.Arithmetic.Infinity
