module

public import Extensions.UniformTC0.LIA.FormulaCuts.Basic

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

variable {σ : Vocabulary}

namespace EmbeddedFormula

theorem sameCutOrder_symm {s : Finset Int} {x y : Int}
    (h : SameCutOrder s x y) : SameCutOrder s y x := by
  intro k hk
  have hk' := h k hk
  exact ⟨hk'.1.symm, hk'.2.symm⟩

theorem focusedEnv_eq_of_active {W : Type u} {V : Type v}
    (M : IntEventDatabase σ) (ν : V → Int) (ρ : W → Option V)
    {x y : Int} (horder : SameCutOrder M.activeDomain x y)
    (w : W) (hw : focusedEnv ν x ρ w ∈ M.activeDomain) :
    focusedEnv ν y ρ w = focusedEnv ν x ρ w := by
  cases hρ : ρ w with
  | none =>
      have hx : x ∈ M.activeDomain := by
        simpa [focusedEnv, hρ] using hw
      have hyx := eq_of_mem_of_sameCutOrder hx horder
      simp [focusedEnv, hρ, hyx]
  | some v => simp [focusedEnv, hρ]

end EmbeddedFormula

namespace Atom

theorem eval_focus_invariant {W : Type u} {V : Type v}
    (a : Atom W) (ν : V → Int) (ρ : W → Option V)
    {period x y : Int} (hcommon : a.CommonPeriod period)
    (horder : SameCutOrder (a.focusCuts ν ρ) x y)
    (hmod : x % period = y % period) :
    a.eval (focusedEnv ν x ρ) ↔ a.eval (focusedEnv ν y ρ) := by
  change a.eval (fun w => extendInt ν x (ρ w)) ↔
    a.eval (fun w => extendInt ν y (ρ w))
  cases a with
  | eq p q =>
      have h₁ := Affine.eval_le_zero_invariant ν
        ((p.rename ρ).sub (q.rename ρ))
        (EmbeddedFormula.sameCutOrder_union_left horder)
      have h₂ := Affine.eval_le_zero_invariant ν
        ((q.rename ρ).sub (p.rename ρ))
        (EmbeddedFormula.sameCutOrder_union_right horder)
      simp only [Atom.eval]
      simp only [Affine.eval_sub, Affine.eval_rename] at h₁ h₂
      omega
  | le p q =>
      have h := Affine.eval_le_zero_invariant ν
        ((p.rename ρ).sub (q.rename ρ)) horder
      simp only [Atom.eval]
      simp only [Affine.eval_sub, Affine.eval_rename] at h
      omega
  | lt p q =>
      have h := Affine.eval_le_zero_invariant ν
        (((p.rename ρ).sub (q.rename ρ)).addOne) horder
      simp only [Atom.eval]
      simp only [Affine.addOne, Affine.eval, Affine.eval_sub, Affine.eval_rename] at h
      omega
  | congr c =>
      simpa only [Atom.eval, Congruence.eval_rename] using
        (c.rename ρ).eval_extend_invariant_of_emod_eq ν hcommon hmod

end Atom

namespace EmbeddedFormula

/-- Truth of an active-domain-only formula is determined by its explicit
order cuts and a common fixed residue period. The focus map is what makes the
statement stable under nested active-domain binders. -/
theorem sat_focus_invariant {W : Type u} {φ : EmbeddedFormula σ W}
    (hφ : φ.OnlyAdom) {V : Type v} (M : IntEventDatabase σ)
    (ν : V → Int) (ρ : W → Option V) {period x y : Int}
    (hcommon : φ.CommonPeriod period)
    (horder : SameCutOrder (focusCuts M ν ρ φ) x y)
    (hmod : x % period = y % period) :
    sat M (focusedEnv ν x ρ) φ ↔ sat M (focusedEnv ν y ρ) φ := by
  induction hφ generalizing V with
  | atom a => exact a.eval_focus_invariant ν ρ hcommon horder hmod
  | rel r z xs =>
      simp only [sat]
      constructor
      · intro hr
        have ha := M.holds_active hr
        have hz := focusedEnv_eq_of_active M ν ρ horder z ha.1
        have hxs : (fun i => focusedEnv ν y ρ (xs i)) =
            (fun i => focusedEnv ν x ρ (xs i)) := by
          funext i
          exact focusedEnv_eq_of_active M ν ρ horder (xs i) (ha.2 i)
        simpa [hz, hxs] using hr
      · intro hr
        have ha := M.holds_active hr
        have ho := sameCutOrder_symm horder
        have hz := focusedEnv_eq_of_active M ν ρ ho z ha.1
        have hxs : (fun i => focusedEnv ν x ρ (xs i)) =
            (fun i => focusedEnv ν y ρ (xs i)) := by
          funext i
          exact focusedEnv_eq_of_active M ν ρ ho (xs i) (ha.2 i)
        simpa [hz, hxs] using hr
  | time w =>
      simp only [sat]
      constructor
      · intro hw
        have ha := M.time_active hw
        rw [focusedEnv_eq_of_active M ν ρ horder w ha]
        exact hw
      · intro hw
        have ha := M.time_active hw
        rw [focusedEnv_eq_of_active M ν ρ (sameCutOrder_symm horder) w ha]
        exact hw
  | data w =>
      simp only [sat]
      constructor
      · intro hw
        have ha := M.data_active hw
        rw [focusedEnv_eq_of_active M ν ρ horder w ha]
        exact hw
      · intro hw
        have ha := M.data_active hw
        rw [focusedEnv_eq_of_active M ν ρ (sameCutOrder_symm horder) w ha]
        exact hw
  | neg h ih =>
      exact not_congr (ih ν ρ hcommon horder)
  | conj hψ hχ ihψ ihχ =>
      exact and_congr
        (ihψ ν ρ hcommon.1 (sameCutOrder_union_left horder))
        (ihχ ν ρ hcommon.2 (sameCutOrder_union_right horder))
  | exAdom h ih =>
      simp only [sat]
      apply exists_congr
      intro a
      constructor
      · rintro ⟨ha, hs⟩
        refine ⟨ha, ?_⟩
        rw [← focusedEnv_liftFocus ν x a ρ] at hs
        rw [← focusedEnv_liftFocus ν y a ρ]
        exact (ih (extendInt ν a) (liftFocus ρ) hcommon (by
          intro k hk
          exact horder k (by
            simp only [focusCuts, Finset.mem_biUnion]
            exact ⟨a, ha, hk⟩))).mp hs
      · rintro ⟨ha, hs⟩
        refine ⟨ha, ?_⟩
        rw [← focusedEnv_liftFocus ν y a ρ] at hs
        rw [← focusedEnv_liftFocus ν x a ρ]
        exact (ih (extendInt ν a) (liftFocus ρ) hcommon (by
          intro k hk
          exact horder k (by
            simp only [focusCuts, Finset.mem_biUnion]
            exact ⟨a, ha, hk⟩))).mpr hs

/-- Specialized semantic invariance for the actual distinguished-variable
cuts of a one-variable body. -/
theorem sat_formulaCuts_invariant {V : Type u}
    {φ : EmbeddedFormula σ (Option V)} (hφ : φ.OnlyAdom)
    (M : IntEventDatabase σ) (ν : V → Int) {period x y : Int}
    (hcommon : φ.CommonPeriod period)
    (horder : SameCutOrder (formulaCuts hφ M ν) x y)
    (hmod : x % period = y % period) :
    sat M (extendInt ν x) φ ↔ sat M (extendInt ν y) φ := by
  change sat M (focusedEnv ν x id) φ ↔ sat M (focusedEnv ν y id) φ
  exact sat_focus_invariant hφ M ν id hcommon horder hmod

end EmbeddedFormula

end
end RV.Extensions.UniformTC0.LIA
