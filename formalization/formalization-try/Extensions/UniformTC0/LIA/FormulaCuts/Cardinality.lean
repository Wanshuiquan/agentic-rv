module

public import Extensions.UniformTC0.LIA.FormulaCuts.Semantics
public import Extensions.UniformTC0.LIA.SamplingCardinality

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

variable {σ : Vocabulary}

theorem card_affineLeCuts_le_one (a b : Int) :
    (affineLeCuts a b).card ≤ 1 := by
  unfold affineLeCuts
  by_cases hp : 0 < a
  · simp [hp]
  · simp [hp]
    by_cases hn : a < 0 <;> simp [hn]

theorem card_boundLeCuts_le_one {V : Type u} (ν : V → Int)
    (p : Affine (Option V)) : (p.boundLeCuts ν).card ≤ 1 := by
  exact card_affineLeCuts_le_one _ _

theorem card_atom_focusCuts_le_two {W : Type u} {V : Type v}
    (a : Atom W) (ν : V → Int) (ρ : W → Option V) :
    (a.focusCuts ν ρ).card ≤ 2 := by
  cases a with
  | eq p q =>
      calc
        _ ≤ (((p.rename ρ).sub (q.rename ρ)).boundLeCuts ν).card +
            (((q.rename ρ).sub (p.rename ρ)).boundLeCuts ν).card :=
          Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add
          (card_boundLeCuts_le_one _ _) (card_boundLeCuts_le_one _ _)
        _ = 2 := rfl
  | le p q => exact le_trans (card_boundLeCuts_le_one _ _) (by omega)
  | lt p q => exact le_trans (card_boundLeCuts_le_one _ _) (by omega)
  | congr c => simp [Atom.focusCuts]

namespace EmbeddedFormula

theorem card_focusCuts_exAdom_le {W : Type u} {V : Type v}
    (body : EmbeddedFormula σ (Option W)) (M : IntEventDatabase σ)
    (ν : V → Int) (ρ : W → Option V) :
    (focusCuts M ν ρ (.exAdom body)).card ≤
      ∑ a ∈ M.activeDomain,
        (focusCuts M (extendInt ν a) (liftFocus ρ) body).card := by
  exact Finset.card_biUnion_le

/-- The number of instantiated numeric cuts is polynomial in active-domain
size. The constants depend only on the fixed restricted formula. -/
theorem exists_focusCuts_poly {W : Type u} {φ : EmbeddedFormula σ W}
    (hφ : φ.OnlyAdom) :
    ∃ c k : Nat, ∀ {V : Type v} (M : IntEventDatabase σ)
      (ν : V → Int) (ρ : W → Option V),
      (focusCuts M ν ρ φ).card ≤
        c * (M.activeDomain.card + 1) ^ k := by
  induction hφ with
  | atom a =>
      exact ⟨2, 0, fun M ν ρ => by
        simpa only [focusCuts, pow_zero, mul_one] using card_atom_focusCuts_le_two a ν ρ⟩
  | rel r z xs =>
      exact ⟨1, 1, fun M ν ρ => by simp [focusCuts]⟩
  | time w =>
      exact ⟨1, 1, fun M ν ρ => by simp [focusCuts]⟩
  | data w =>
      exact ⟨1, 1, fun M ν ρ => by simp [focusCuts]⟩
  | neg h ih =>
      rcases ih with ⟨c, k, hk⟩
      exact ⟨c, k, fun M ν ρ => hk M ν ρ⟩
  | conj hψ hχ ihψ ihχ =>
      rcases ihψ with ⟨c, k, hk⟩
      rcases ihχ with ⟨d, l, hl⟩
      refine ⟨c + d, k + l, ?_⟩
      intro V M ν ρ
      let P := M.activeDomain.card + 1
      have hP : 0 < P := by simp [P]
      have hpk : P ^ k ≤ P ^ (k + l) :=
        Nat.pow_le_pow_right hP (Nat.le_add_right k l)
      have hpl : P ^ l ≤ P ^ (k + l) :=
        Nat.pow_le_pow_right hP (Nat.le_add_left l k)
      calc
        (focusCuts M ν ρ _).card
            ≤ (focusCuts M ν ρ _).card + (focusCuts M ν ρ _).card :=
          Finset.card_union_le _ _
        _ ≤ c * P ^ k + d * P ^ l :=
          Nat.add_le_add (hk M ν ρ) (hl M ν ρ)
        _ ≤ c * P ^ (k + l) + d * P ^ (k + l) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left c hpk)
            (Nat.mul_le_mul_left d hpl)
        _ = (c + d) * P ^ (k + l) := by ring
  | exAdom h ih =>
      rcases ih with ⟨c, k, hk⟩
      refine ⟨c, k + 1, ?_⟩
      intro V M ν ρ
      let A := M.activeDomain.card
      let P := A + 1
      calc
        (focusCuts M ν ρ _).card
            ≤ ∑ a ∈ M.activeDomain,
                (focusCuts M (extendInt ν a) (liftFocus ρ) _).card :=
          card_focusCuts_exAdom_le _ M ν ρ
        _ ≤ ∑ _a ∈ M.activeDomain, c * P ^ k := by
          apply Finset.sum_le_sum
          intro a ha
          simpa [A, P] using hk M (extendInt ν a) (liftFocus ρ)
        _ = A * (c * P ^ k) := by simp [A]
        _ ≤ P * (c * P ^ k) := by
          exact Nat.mul_le_mul_right (c * P ^ k) (by simp [P])
        _ = c * P ^ (k + 1) := by
          simp only [pow_succ]
          ring

theorem exists_formulaCuts_poly {V : Type u}
    {φ : EmbeddedFormula σ (Option V)} (hφ : φ.OnlyAdom) :
    ∃ c k : Nat, ∀ (M : IntEventDatabase σ) (ν : V → Int),
      (formulaCuts hφ M ν).card ≤
        c * (M.activeDomain.card + 1) ^ k := by
  rcases exists_focusCuts_poly hφ with ⟨c, k, hk⟩
  exact ⟨c, k, fun M ν => hk M ν id⟩

end EmbeddedFormula

end
end RV.Extensions.UniformTC0.LIA
