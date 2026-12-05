module

public import Extensions.RQC.Arithmetic.FamilyStrata
public import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic.ParameterQuery

noncomputable section

open Polynomial

variable {σ : Vocabulary} {V : Type}

private abbrev coeffEval (ν : V → ℝ) : MvPolynomial V ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) ν

/-- A prescribed permanences-minus-variations value of finitely many rational
parameter polynomials is quantifier-free definable. -/
theorem qfDefinable_permanencesMinusVariations
    (l : List (MvPolynomial V ℚ)) (c : ℤ) :
    QFDefinable σ (fun ν =>
      (l.map (MvPolynomial.eval₂ (Rat.castHom ℝ) ν)).permanencesMinusVariations = c) := by
  let p : Fin l.length → MvPolynomial V ℚ := fun i => l[i]
  refine (QFDefinable.of_polynomial_signs p
    (fun s => (List.ofFn s).permanencesMinusVariations = c)).congr ?_
  intro ν
  have h : (l.map (MvPolynomial.eval₂ (Rat.castHom ℝ) ν)).permanencesMinusVariations =
      (List.ofFn fun i : Fin l.length =>
        SignType.sign (MvPolynomial.eval₂ (Rat.castHom ℝ) ν l[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map l _).symm
  rw [← h]

private theorem tarskiQuery_map_eq_integralNormalization
    {P : Polynomial (MvPolynomial V ℚ)} (Q : Polynomial (MvPolynomial V ℚ))
    {ν : V → ℝ} {d : ℕ} (hP : P.map (coeffEval ν) ≠ 0)
    (hd : (P.map (coeffEval ν)).natDegree = d) :
    tarskiQuery (P.map (coeffEval ν)) (Q.map (coeffEval ν)) =
      tarskiQuery ((P.reductum (d + 1)).integralNormalization.map (coeffEval ν))
        ((C ((P.reductum (d + 1)).leadingCoeff ^ Q.natDegree) *
          Q.scaleRoots (P.reductum (d + 1)).leadingCoeff).map (coeffEval ν)) := by
  let a := (P.reductum (d + 1)).leadingCoeff
  have hmap : (P.reductum (d + 1)).map (coeffEval ν) = P.map (coeffEval ν) := by
    simpa only [hd] using map_reductum_natDegree_map_add_one (coeffEval ν) P
  have hdeg : ((P.reductum (d + 1)).map (coeffEval ν)).natDegree =
      (P.reductum (d + 1)).natDegree := by
    have h := natDegree_reductum_natDegree_map_add_one (coeffEval ν) P
    rw [hd] at h
    rw [h, hmap, hd]
  have hlc : (P.map (coeffEval ν)).leadingCoeff = coeffEval ν a := by
    simp only [← hmap, a, leadingCoeff, coeff_map, hdeg]
  have ha : coeffEval ν a ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr hP
  rw [← integralNormalization_map _ _ ha, hmap,
    tarskiQuery_integralNormalization fun z _ => ?_]
  rw [hlc, eval_map, sign_eval₂_C_pow_mul_scaleRoots _ _ ha, eval_map]

/-- The fiber of a Tarski query for a monic rational parameter family is
quantifier-free definable. -/
private theorem qfDefinable_tarskiQuery_map_eq_of_monic
    (P Q : Polynomial (MvPolynomial V ℚ)) (hP : P.Monic) (c : ℤ) :
    QFDefinable σ (fun ν =>
      tarskiQuery (P.map (coeffEval ν)) (Q.map (coeffEval ν)) = c) := by
  let H : Polynomial (MvPolynomial V ℚ) := (P.derivative * Q) %ₘ P
  let s : ℕ → ℕ → MvPolynomial V ℚ := fun e =>
    signedPsc P (H.reductum (e + 1)) P.natDegree e
  have hH (ν : V → ℝ) : H.map (coeffEval ν) =
      ((P.map (coeffEval ν)).derivative * Q.map (coeffEval ν)) %
        P.map (coeffEval ν) := by
    dsimp only [H]
    rw [map_modByMonic _ hP,
      modByMonic_eq_mod _ (hP.map (coeffEval ν))]
    congr 1
    rw [Polynomial.map_mul, derivative_map]
  have hquery (ν : V → ℝ) {e : ℕ} (he : (H.map (coeffEval ν)).natDegree = e) :
      tarskiQuery (P.map (coeffEval ν)) (Q.map (coeffEval ν)) =
        (((List.range (P.natDegree + 1)).reverse.map (s e)).map
          (MvPolynomial.eval₂ (Rat.castHom ℝ) ν)).permanencesMinusVariations := by
    rw [tarskiQuery_eq_permanencesMinusVariations_signedPsc,
      hP.natDegree_map, ← hH, he]
    have hred := map_reductum_natDegree_map_add_one (coeffEval ν) H
    rw [he] at hred
    rw [← hred]
    have hs : signedPsc (P.map (coeffEval ν))
        ((H.reductum (e + 1)).map (coeffEval ν)) P.natDegree e =
          fun j => coeffEval ν (s e j) :=
      funext fun j => signedPsc_map_map _ _ _ _ _ _
    rw [hs, List.map_map]
    rfl
  let F : Fin (H.natDegree + 1) → (V → ℝ) → Prop := fun e ν =>
    (H.map (coeffEval ν)).natDegree = e.val ∧
      ((((List.range (P.natDegree + 1)).reverse.map (s e.val)).map
        (MvPolynomial.eval₂ (Rat.castHom ℝ) ν)).permanencesMinusVariations = c)
  have hdef : ∀ e, QFDefinable σ (F e) := fun e =>
    (QFDefinable.specialize_natDegree_eq H e.val).and
      (qfDefinable_permanencesMinusVariations
        ((List.range (P.natDegree + 1)).reverse.map (s e.val)) c)
  refine (QFDefinable.exists_fintype F hdef).congr ?_
  intro ν
  constructor
  · rintro ⟨e, he, hc⟩
    rwa [hquery ν he]
  · intro hc
    let e : Fin (H.natDegree + 1) :=
      ⟨(H.map (coeffEval ν)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩
    refine ⟨e, rfl, ?_⟩
    rwa [← hquery ν rfl]

/-- **Rational parameter Tarski-query fibers.** For arbitrary rational
polynomial families `P` and `Q`, the parameters where the Tarski query of `Q`
at the distinct real roots of `P` has value `c` are definable by the original
rational-coefficient quantifier-free syntax. Degree drops and the identically
zero specialization are included. -/
theorem qfDefinable_tarskiQuery_map_eq
    (P Q : Polynomial (MvPolynomial V ℚ)) (c : ℤ) :
    QFDefinable σ (fun ν =>
      tarskiQuery (specialize ν P) (specialize ν Q) = c) := by
  let zeroPiece : (V → ℝ) → Prop := fun ν => P.map (coeffEval ν) = 0 ∧ c = 0
  let piece : Fin (P.natDegree + 1) → (V → ℝ) → Prop := fun d ν =>
    P.map (coeffEval ν) ≠ 0 ∧
      (P.map (coeffEval ν)).natDegree = d.val ∧
        tarskiQuery (P.map (coeffEval ν)) (Q.map (coeffEval ν)) = c
  have hpiece : ∀ d, QFDefinable σ (piece d) := by
    intro d
    by_cases hPd : P.reductum (d.val + 1) = 0
    · refine QFDefinable.false.congr ?_
      intro ν
      constructor
      · intro h
        exact h.elim
      · rintro ⟨hP, hd, -⟩
        exfalso
        apply hP
        rw [← map_reductum_natDegree_map_add_one (coeffEval ν) P, hd, hPd,
          Polynomial.map_zero]
    · let a := (P.reductum (d.val + 1)).leadingCoeff
      have hquery := qfDefinable_tarskiQuery_map_eq_of_monic (σ := σ)
        (P.reductum (d.val + 1)).integralNormalization
        (C (a ^ Q.natDegree) * Q.scaleRoots a)
        (monic_integralNormalization hPd) c
      have hdef := ((QFDefinable.specialize_zero (σ := σ) P).not.and
        (QFDefinable.specialize_natDegree_eq P d.val)).and hquery
      refine hdef.congr ?_
      intro ν
      constructor
      · rintro ⟨⟨hP, hd⟩, hq⟩
        refine ⟨hP, hd, ?_⟩
        rw [tarskiQuery_map_eq_integralNormalization Q hP hd]
        exact hq
      · rintro ⟨hP, hd, hq⟩
        refine ⟨⟨hP, hd⟩, ?_⟩
        rw [← tarskiQuery_map_eq_integralNormalization Q hP hd]
        exact hq
  have hzero : QFDefinable σ zeroPiece :=
    (QFDefinable.specialize_zero P).and (QFDefinable.const (c = 0))
  have hnonzero : QFDefinable σ (fun ν => ∃ d, piece d ν) :=
    QFDefinable.exists_fintype piece hpiece
  refine (hzero.or hnonzero).congr ?_
  intro ν
  dsimp only [zeroPiece, piece]
  change ((P.map (coeffEval ν) = 0 ∧ c = 0) ∨
      ∃ d : Fin (P.natDegree + 1), P.map (coeffEval ν) ≠ 0 ∧
        (P.map (coeffEval ν)).natDegree = d.val ∧
          tarskiQuery (P.map (coeffEval ν)) (Q.map (coeffEval ν)) = c) ↔
    tarskiQuery (P.map (coeffEval ν)) (Q.map (coeffEval ν)) = c
  by_cases hP : P.map (coeffEval ν) = 0
  · constructor
    · rintro (⟨-, hc⟩ | ⟨d, hn, hd, hq⟩)
      · simpa [hP] using hc.symm
      · exact (hn hP).elim
    · intro hq
      left
      exact ⟨hP, by simpa [hP] using hq.symm⟩
  · constructor
    · rintro (⟨hp, -⟩ | ⟨d, hn, hd, hq⟩)
      · exact (hP hp).elim
      · exact hq
    · intro hq
      right
      exact ⟨⟨_, Nat.lt_succ_of_le natDegree_map_le⟩, hP, rfl, hq⟩

end

end RV.Extensions.RQC.Arithmetic.ParameterQuery
