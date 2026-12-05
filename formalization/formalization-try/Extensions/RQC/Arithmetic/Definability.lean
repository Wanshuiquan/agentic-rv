module

public import Extensions.RQC.Arithmetic.PolynomialRepresentation
public import Extensions.RQC.Arithmetic.SignConditions

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

noncomputable section

/-- Definability by the project's original rational-coefficient, quantifier-free syntax. -/
def QFDefinable (σ : Vocabulary) {V : Type} (P : (V → ℝ) → Prop) : Prop :=
  ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
    ∀ (M : EventSequence σ) (ν : V → ℝ), FOFormula.sat M 0 ν χ ↔ P ν

namespace QFDefinable

variable {σ : Vocabulary} {V : Type} {P Q : (V → ℝ) → Prop}

theorem congr (h : QFDefinable σ P) (he : ∀ ν, P ν ↔ Q ν) : QFDefinable σ Q := by
  obtain ⟨χ, hχ, hsat⟩ := h
  exact ⟨χ, hχ, fun M ν => (hsat M ν).trans (he ν)⟩

theorem not (h : QFDefinable σ P) : QFDefinable σ (fun ν => ¬ P ν) := by
  obtain ⟨χ, hχ, hsat⟩ := h
  exact ⟨.neg χ, .neg hχ, fun M ν => not_congr (hsat M ν)⟩

theorem and (h : QFDefinable σ P) (k : QFDefinable σ Q) :
    QFDefinable σ (fun ν => P ν ∧ Q ν) := by
  obtain ⟨χ, hχ, hsat⟩ := h
  obtain ⟨θ, hθ, hθsat⟩ := k
  exact ⟨.conj χ θ, .conj hχ hθ, fun M ν => and_congr (hsat M ν) (hθsat M ν)⟩

theorem or (h : QFDefinable σ P) (k : QFDefinable σ Q) :
    QFDefinable σ (fun ν => P ν ∨ Q ν) := by
  classical
  exact ((h.not.and k.not).not).congr (fun _ => by tauto)

theorem false : QFDefinable σ (fun _ : V → ℝ => False) := by
  refine ⟨FOFormula.falsity, .atom _, ?_⟩
  intro M ν
  simp [FOFormula.falsity, FOFormula.sat, ArithAtom.eval, Poly.eval]

theorem true : QFDefinable σ (fun _ : V → ℝ => True) := by
  refine ⟨FOFormula.truth, .atom _, ?_⟩
  intro M ν
  simp [FOFormula.truth, FOFormula.sat, ArithAtom.eval, Poly.eval]

theorem const (b : Prop) : QFDefinable σ (fun _ : V → ℝ => b) := by
  classical
  by_cases h : b
  · exact QFDefinable.true.congr (fun _ => by simp [h])
  · exact QFDefinable.false.congr (fun _ => by simp [h])

theorem exists_finset {I : Type} (s : Finset I) (F : I → (V → ℝ) → Prop)
    (h : ∀ i ∈ s, QFDefinable σ (F i)) :
    QFDefinable σ (fun ν => ∃ i ∈ s, F i ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact QFDefinable.false.congr (fun _ => by simp)
  | @insert i s hi ih =>
      have hf := h i (Finset.mem_insert_self i s)
      have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      exact (hf.or hs).congr (fun _ => by simp)

theorem exists_fintype {I : Type} [Fintype I] (F : I → (V → ℝ) → Prop)
    (h : ∀ i, QFDefinable σ (F i)) : QFDefinable σ (fun ν => ∃ i, F i ν) := by
  classical
  exact (exists_finset Finset.univ F (fun i _ => h i)).congr (fun _ => by simp)

theorem forall_fintype {I : Type} [Fintype I] (F : I → (V → ℝ) → Prop)
    (h : ∀ i, QFDefinable σ (F i)) : QFDefinable σ (fun ν => ∀ i, F i ν) := by
  classical
  exact ((exists_fintype (fun i ν => ¬ F i ν) (fun i => (h i).not)).not).congr
    (fun _ => by simp)

theorem polynomial_eq_zero (p : MvPolynomial V ℚ) :
    QFDefinable σ (fun ν => MvPolynomial.eval₂ (Rat.castHom ℝ) ν p = 0) := by
  refine ⟨.atom (.eq (Poly.ofMvPolynomial p) (.const 0)), .atom _, ?_⟩
  intro M ν
  simp [FOFormula.sat, ArithAtom.eval, Poly.eval_ofMvPolynomial, Poly.eval]

theorem polynomial_pos (p : MvPolynomial V ℚ) :
    QFDefinable σ (fun ν => 0 < MvPolynomial.eval₂ (Rat.castHom ℝ) ν p) := by
  refine ⟨.atom (.gt (Poly.ofMvPolynomial p) (.const 0)), .atom _, ?_⟩
  intro M ν
  simp [FOFormula.sat, ArithAtom.eval, Poly.eval_ofMvPolynomial, Poly.eval]

theorem polynomial_neg (p : MvPolynomial V ℚ) :
    QFDefinable σ (fun ν => MvPolynomial.eval₂ (Rat.castHom ℝ) ν p < 0) := by
  refine ⟨.atom (.lt (Poly.ofMvPolynomial p) (.const 0)), .atom _, ?_⟩
  intro M ν
  simp [FOFormula.sat, ArithAtom.eval, Poly.eval_ofMvPolynomial, Poly.eval]

theorem polynomial_sign (p : MvPolynomial V ℚ) (s : SignType) :
    QFDefinable σ (fun ν => SignType.sign (MvPolynomial.eval₂ (Rat.castHom ℝ) ν p) = s) := by
  cases s with
  | zero => exact (polynomial_eq_zero p).congr (fun _ => sign_eq_zero_iff.symm)
  | neg => exact (polynomial_neg p).congr (fun _ => sign_eq_neg_one_iff.symm)
  | pos => exact (polynomial_pos p).congr (fun _ => sign_eq_one_iff.symm)

/-- Finite-valued observations with definable fibers support every fixed condition.
This is used for bounded integer Tarski queries as well as sign vectors. -/
theorem of_finite_fibers {I A : Type} [Fintype I]
    (f : I → (V → ℝ) → A) (values : I → Finset A)
    (hvalues : ∀ i ν, f i ν ∈ values i)
    (hf : ∀ i a, a ∈ values i → QFDefinable σ (fun ν => f i ν = a))
    (condition : (I → A) → Prop) :
    QFDefinable σ (fun ν => condition (fun i => f i ν)) := by
  classical
  have h := exists_fintype (σ := σ)
    (fun s : (i : I) → {a // a ∈ values i} => fun ν =>
      condition (fun i => (s i).val) ∧ ∀ i, f i ν = (s i).val)
    (fun s => (const (condition (fun i => (s i).val))).and
      (forall_fintype _ (fun i => hf i (s i).val (s i).property)))
  apply h.congr
  intro ν
  constructor
  · rintro ⟨s, hs, he⟩
    simpa only [funext he] using hs
  · intro hν
    exact ⟨fun i => ⟨f i ν, hvalues i ν⟩, hν, fun _ => rfl⟩

/-- Any condition on finitely many signs can be compiled without new coefficients. -/
theorem of_polynomial_signs {I : Type} [Fintype I] (p : I → MvPolynomial V ℚ)
    (condition : (I → SignType) → Prop) :
    QFDefinable σ (fun ν => condition (fun i =>
      SignType.sign (MvPolynomial.eval₂ (Rat.castHom ℝ) ν (p i)))) := by
  classical
  have h := exists_fintype (σ := σ)
    (fun s : I → SignType => fun ν => condition s ∧
      ∀ i, SignType.sign (MvPolynomial.eval₂ (Rat.castHom ℝ) ν (p i)) = s i)
    (fun s => (const (condition s)).and
      (forall_fintype _ (fun i => polynomial_sign (p i) (s i))))
  apply h.congr
  intro ν
  constructor
  · rintro ⟨s, hs, he⟩
    simpa only [funext he] using hs
  · intro hν
    exact ⟨_, hν, fun _ => rfl⟩

end QFDefinable
end
end RV.Extensions.RQC.Arithmetic
