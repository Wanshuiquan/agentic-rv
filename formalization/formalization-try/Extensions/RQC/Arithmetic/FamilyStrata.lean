module

public import Extensions.RQC.Arithmetic.Definability

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

noncomputable section

/-- Specialize only the free parameters, retaining the eliminated variable. -/
def specialize {V : Type} (ν : V → ℝ) (P : Polynomial (MvPolynomial V ℚ)) :
    Polynomial ℝ := P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) ν)

theorem specialize_coeff {V : Type} (ν : V → ℝ)
    (P : Polynomial (MvPolynomial V ℚ)) (i : Nat) :
    (specialize ν P).coeff i = MvPolynomial.eval₂ (Rat.castHom ℝ) ν (P.coeff i) := by
  simp [specialize]

theorem specialize_eq_zero_iff {V : Type} (P : Polynomial (MvPolynomial V ℚ))
    (ν : V → ℝ) : specialize ν P = 0 ↔
      ∀ i : Fin (P.natDegree + 1),
        MvPolynomial.eval₂ (Rat.castHom ℝ) ν (P.coeff i) = 0 := by
  constructor
  · intro h i
    simpa [specialize_coeff] using congrArg (fun Q : Polynomial ℝ => Q.coeff i) h
  · intro h
    ext i
    rw [Polynomial.coeff_zero, specialize_coeff]
    by_cases hi : i < P.natDegree + 1
    · exact h ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

theorem QFDefinable.specialize_zero {σ : Vocabulary} {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) :
    QFDefinable σ (fun ν => specialize ν P = 0) :=
  (QFDefinable.forall_fintype _ (fun i : Fin (P.natDegree + 1) =>
    QFDefinable.polynomial_eq_zero (P.coeff i))).congr
      (fun ν => (specialize_eq_zero_iff P ν).symm)

theorem specialize_natDegree_le_iff {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) (d : Nat) :
    (specialize ν P).natDegree ≤ d ↔
      ∀ i : Fin (P.natDegree + 1), d < i.val →
        MvPolynomial.eval₂ (Rat.castHom ℝ) ν (P.coeff i) = 0 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i hi
    simpa only [specialize_coeff] using h i hi
  · intro h i hi
    rw [specialize_coeff]
    by_cases hib : i < P.natDegree + 1
    · exact h ⟨i, hib⟩ hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

theorem QFDefinable.specialize_natDegree_le {σ : Vocabulary} {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (d : Nat) :
    QFDefinable σ (fun ν => (specialize ν P).natDegree ≤ d) := by
  classical
  have h := QFDefinable.forall_fintype (σ := σ)
    (fun i : Fin (P.natDegree + 1) => fun ν => d < i.val →
      MvPolynomial.eval₂ (Rat.castHom ℝ) ν (P.coeff i) = 0)
    (fun i => ((QFDefinable.const (d < i.val)).not.or
      (QFDefinable.polynomial_eq_zero (P.coeff i))).congr (fun _ => by tauto))
  exact h.congr (fun ν => (specialize_natDegree_le_iff P ν d).symm)

theorem QFDefinable.specialize_natDegree_eq {σ : Vocabulary} {V : Type}
    (P : Polynomial (MvPolynomial V ℚ)) (d : Nat) :
    QFDefinable σ (fun ν => (specialize ν P).natDegree = d) := by
  cases d with
  | zero => exact (specialize_natDegree_le P 0).congr (fun _ => Nat.le_zero)
  | succ d =>
      exact ((specialize_natDegree_le P (d + 1)).and
        (specialize_natDegree_le P d).not).congr (fun _ => by omega)

/-- A fixed index subset records precisely which input polynomials remain nonzero. -/
def NonzeroStratum {I V : Type} [Fintype I] (P : I → Polynomial (MvPolynomial V ℚ))
    (s : Finset I) (ν : V → ℝ) : Prop :=
  ∀ i, i ∈ s ↔ specialize ν (P i) ≠ 0

theorem QFDefinable.nonzeroStratum {σ : Vocabulary} {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (s : Finset I) :
    QFDefinable σ (NonzeroStratum P s) := by
  classical
  apply QFDefinable.forall_fintype
  intro i
  by_cases hi : i ∈ s
  · exact (specialize_zero (P i)).not.congr (fun _ => by simp [hi])
  · exact (specialize_zero (P i)).congr (fun _ => by simp [hi])

theorem exists_nonzeroStratum {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) (ν : V → ℝ) :
    ∃ s : Finset I, NonzeroStratum P s ν := by
  classical
  exact ⟨Finset.univ.filter (fun i => specialize ν (P i) ≠ 0), fun i => by simp⟩

theorem specialize_product_ne_zero {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) {s : Finset I} {ν : V → ℝ}
    (h : NonzeroStratum P s ν) : specialize ν (∏ i ∈ s, P i) ≠ 0 := by
  classical
  simp only [specialize, Polynomial.map_prod, Finset.prod_ne_zero_iff]
  exact fun i hi => (h i).mp hi

theorem eval_specialize_product_eq_zero_iff {I V : Type} [Fintype I]
    (P : I → Polynomial (MvPolynomial V ℚ)) {s : Finset I} {ν : V → ℝ}
    (h : NonzeroStratum P s ν) (x : ℝ) :
    (specialize ν (∏ i ∈ s, P i)).eval x = 0 ↔
      ∃ i, specialize ν (P i) ≠ 0 ∧ (specialize ν (P i)).eval x = 0 := by
  classical
  simp only [specialize, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, (h i).mp hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, (h i).mpr hi, hx⟩

end
end RV.Extensions.RQC.Arithmetic
