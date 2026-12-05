module

public import Extensions.UniformTC0.LIA.Symbolic.ScaledArithmetic

@[expose] public section

/-!
# Symbolic substitution of a scaled integer candidate

`compile D t rho phi` evaluates `phi` after replacing every variable marked
by `rho = none` with the integer `y` characterized by `D * y = t`.
Database predicates mentioning the candidate use an active-domain witness
guarded by `D * w = t`.  No unrestricted integer quantifier is introduced.
-/

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

namespace ScaledSubstitution

variable {σ : Vocabulary}

def numerator {S : Type u} {T : Type v} (D : Nat) (t : Affine T)
    (ρ : S → Option T) (x : S) : Affine T :=
  match ρ x with
  | none => t
  | some v => .smul (D : Int) (.var v)

def extendMap {S : Type u} {T : Type v} (ρ : S → Option T) :
    Option S → Option (Option T)
  | none => some none
  | some x => (ρ x).map some

def directValue {T : Type v} (o : Option T) (h : o ≠ none) : T :=
  match o with
  | some v => v
  | none => (h rfl).elim

theorem directValue_spec {T : Type v} (o : Option T) (h : o ≠ none) :
    o = some (directValue o h) := by
  cases o with
  | none => exact (h rfl).elim
  | some v => rfl

def guardedRel {S : Type u} {T : Type v} (D : Nat) (t : Affine T)
    (ρ : S → Option T) (r : σ.Rel) (z : S) (xs : Fin (σ.arity r) → S) :
    EmbeddedFormula σ T := by
  classical
  by_cases h : ρ z = none ∨ ∃ i, ρ (xs i) = none
  · exact .exAdom (.conj
      (.atom (.eq (.smul (D : Int) (.var none)) (t.rename some)))
      (.rel r (ρ z) (fun i => ρ (xs i))))
  · have hz : ρ z ≠ none := fun hz => h (Or.inl hz)
    have hxs : ∀ i, ρ (xs i) ≠ none := by
      intro i hi
      exact h (Or.inr ⟨i, hi⟩)
    exact .rel r (directValue (ρ z) hz)
      (fun i => directValue (ρ (xs i)) (hxs i))

def guardedTime {S : Type u} {T : Type v} (D : Nat) (t : Affine T)
    (ρ : S → Option T) (x : S) : EmbeddedFormula σ T :=
  match ρ x with
  | none => .exAdom (.conj
      (.atom (.eq (.smul (D : Int) (.var none)) (t.rename some)))
      (.time none))
  | some v => .time v

def guardedData {S : Type u} {T : Type v} (D : Nat) (t : Affine T)
    (ρ : S → Option T) (x : S) : EmbeddedFormula σ T :=
  match ρ x with
  | none => .exAdom (.conj
      (.atom (.eq (.smul (D : Int) (.var none)) (t.rename some)))
      (.data none))
  | some v => .data v

/-- Compile an active-domain-only formula at a scaled candidate. -/
def compile {S : Type u} {T : Type v} (D : Nat) (hD : 0 < D)
    (t : Affine T) (ρ : S → Option T) :
    EmbeddedFormula σ S → EmbeddedFormula σ T
  | .atom a => .atom (a.scaledMap D hD (numerator D t ρ))
  | .rel r z xs => guardedRel D t ρ r z xs
  | .time x => guardedTime D t ρ x
  | .data x => guardedData D t ρ x
  | .neg φ => .neg (compile D hD t ρ φ)
  | .conj φ ψ => .conj (compile D hD t ρ φ) (compile D hD t ρ ψ)
  | .ex φ => .ex (compile D hD (t.rename some) (extendMap ρ) φ)
  | .exAdom φ => .exAdom (compile D hD (t.rename some) (extendMap ρ) φ)

theorem compile_onlyAdom {S : Type u} {T : Type v} (D : Nat) (hD : 0 < D)
    (t : Affine T) (ρ : S → Option T) {φ : EmbeddedFormula σ S}
    (hφ : φ.OnlyAdom) : (compile D hD t ρ φ).OnlyAdom := by
  induction hφ generalizing T with
  | atom a => exact .atom _
  | rel r z xs =>
      classical
      simp only [compile, guardedRel]
      split
      · exact .exAdom (.conj (.atom _) (.rel _ _ _))
      · exact .rel _ _ _
  | time x =>
      simp only [compile, guardedTime]
      split
      · exact .exAdom (.conj (.atom _) (.time _))
      · exact .time _
  | data x =>
      simp only [compile, guardedData]
      split
      · exact .exAdom (.conj (.atom _) (.data _))
      · exact .data _
  | neg h ih => exact .neg (ih _ _)
  | conj h k ih ik => exact .conj (ih _ _) (ik _ _)
  | exAdom h ih => exact .exAdom (ih _ _)

private theorem numerator_eval {S : Type u} {T : Type v}
    (D : Nat) (t : Affine T) (ρ : S → Option T)
    (μ : S → Int) (ν : T → Int) (y : Int)
    (ht : (D : Int) * y = t.eval ν)
    (hρ : ∀ x, μ x = match ρ x with | none => y | some v => ν v) :
    ∀ x, (numerator D t ρ x).eval ν = (D : Int) * μ x := by
  intro x
  specialize hρ x
  simp only [numerator]
  split <;> simp_all [Affine.eval]

private theorem scaled_eq_unique (D : Nat) (hD : 0 < D) {w y t : Int}
    (hw : (D : Int) * w = t) (hy : (D : Int) * y = t) : w = y := by
  apply mul_left_cancel₀ (show (D : Int) ≠ 0 by exact_mod_cast (ne_of_gt hD))
  omega

/-- Semantic correctness of scaled symbolic substitution. -/
theorem compile_correct {S : Type u} {T : Type v} (D : Nat) (hD : 0 < D)
    (t : Affine T) (ρ : S → Option T) {φ : EmbeddedFormula σ S}
    (hφ : φ.OnlyAdom) (M : IntEventDatabase σ)
    (μ : S → Int) (ν : T → Int) (y : Int)
    (ht : (D : Int) * y = t.eval ν)
    (hρ : ∀ x, μ x = match ρ x with | none => y | some v => ν v) :
    EmbeddedFormula.sat M ν (compile D hD t ρ φ) ↔
      EmbeddedFormula.sat M μ φ := by
  induction hφ generalizing T with
  | atom a =>
      simp only [compile, EmbeddedFormula.sat]
      exact Atom.eval_scaledMap D hD _ a μ ν
        (numerator_eval D t ρ μ ν y ht hρ)
  | rel r z xs =>
      classical
      simp only [compile, guardedRel]
      by_cases huse : ρ z = none ∨ ∃ i, ρ (xs i) = none
      · simp only [huse, ↓reduceDIte, EmbeddedFormula.sat, Affine.eval,
          Affine.eval_rename, extendInt_none, extendInt_some]
        have hext (o : Option T) :
            extendInt ν y o = match o with | none => y | some v => ν v := by
          cases o <;> rfl
        constructor
        · rintro ⟨w, _hwmem, hscale, hrel⟩
          change (D : Int) * w = (t.rename some).eval (extendInt ν w) at hscale
          have hscale' : (D : Int) * w = t.eval ν := by simpa using hscale
          have hwy : w = y := scaled_eq_unique D hD hscale' ht
          subst w
          simpa only [hext, hρ] using hrel
        · intro hrel
          have hyactive : y ∈ M.activeDomain := by
            have ha := M.holds_active hrel
            rcases huse with hz | hxs
            · simpa [hρ, hz] using ha.1
            · rcases hxs with ⟨i, hi⟩
              simpa [hρ, hi] using ha.2 i
          have ht' : Atom.eval (extendInt ν y)
              (.eq (.smul (D : Int) (.var none)) (t.rename some)) := by
            simpa [Atom.eval, Affine.eval] using ht
          refine ⟨y, hyactive, ht', ?_⟩
          simpa only [hext, hρ] using hrel
      · simp only [huse, ↓reduceDIte, EmbeddedFormula.sat]
        have hz : ρ z ≠ none := fun hz => huse (Or.inl hz)
        have hxs : ∀ i, ρ (xs i) ≠ none := by
          intro i hi
          exact huse (Or.inr ⟨i, hi⟩)
        have hzval : ν (directValue (ρ z) hz) = μ z := by
          have hs := hρ z
          rw [directValue_spec (ρ z) hz] at hs
          exact hs.symm
        have hargs : (fun i => ν (directValue (ρ (xs i)) (hxs i))) =
            (fun i => μ (xs i)) := by
          funext i
          have hs := hρ (xs i)
          rw [directValue_spec (ρ (xs i)) (hxs i)] at hs
          exact hs.symm
        rw [hzval, hargs]
  | time x =>
      simp only [compile, guardedTime]
      cases hx : ρ x with
      | none =>
          simp only [EmbeddedFormula.sat, Affine.eval, Affine.eval_rename,
            extendInt_none, extendInt_some]
          constructor
          · rintro ⟨w, _hwmem, hscale, hwtime⟩
            change (D : Int) * w = (t.rename some).eval (extendInt ν w) at hscale
            have hscale' : (D : Int) * w = t.eval ν := by simpa using hscale
            have hwy := scaled_eq_unique D hD hscale' ht
            simpa [hρ, hx, hwy] using hwtime
          · intro hytime
            have hytime' : y ∈ M.times := by simpa [hρ, hx] using hytime
            have ht' : Atom.eval (extendInt ν y)
                (.eq (.smul (D : Int) (.var none)) (t.rename some)) := by
              simpa [Atom.eval, Affine.eval] using ht
            exact ⟨y, M.time_active hytime', ht', hytime'⟩
      | some v => simpa [EmbeddedFormula.sat, hρ, hx]
  | data x =>
      simp only [compile, guardedData]
      cases hx : ρ x with
      | none =>
          simp only [EmbeddedFormula.sat, Affine.eval, Affine.eval_rename,
            extendInt_none, extendInt_some]
          constructor
          · rintro ⟨w, _hwmem, hscale, hwdata⟩
            change (D : Int) * w = (t.rename some).eval (extendInt ν w) at hscale
            have hscale' : (D : Int) * w = t.eval ν := by simpa using hscale
            have hwy := scaled_eq_unique D hD hscale' ht
            simpa [hρ, hx, hwy] using hwdata
          · intro hydata
            have hydata' : y ∈ M.dataDomain := by simpa [hρ, hx] using hydata
            have ht' : Atom.eval (extendInt ν y)
                (.eq (.smul (D : Int) (.var none)) (t.rename some)) := by
              simpa [Atom.eval, Affine.eval] using ht
            exact ⟨y, M.data_active hydata', ht', hydata'⟩
      | some v => simpa [EmbeddedFormula.sat, hρ, hx]
  | neg h ih =>
      simp only [compile, EmbeddedFormula.sat]
      exact not_congr (ih t ρ μ ν ht hρ)
  | conj h k ih ik =>
      simp only [compile, EmbeddedFormula.sat]
      exact and_congr (ih t ρ μ ν ht hρ)
        (ik t ρ μ ν ht hρ)
  | exAdom h ih =>
      simp only [compile, EmbeddedFormula.sat]
      apply exists_congr
      intro a
      apply and_congr Iff.rfl
      apply ih (t.rename some) (extendMap ρ)
        (extendInt μ a) (extendInt ν a)
      · simpa using ht
      · intro x
        cases x with
        | none => rfl
        | some x =>
            specialize hρ x
            simp only [extendMap, extendInt_some]
            cases hx : ρ x <;> simp_all

/-- The top-level map marks only the distinguished `none` variable as the
scaled candidate. -/
def boundMap {V : Type u} : Option V → Option V
  | none => none
  | some v => some v

def instantiateBound {V : Type u} (D : Nat) (hD : 0 < D) (t : Affine V)
    (φ : EmbeddedFormula σ (Option V)) : EmbeddedFormula σ V :=
  compile D hD t boundMap φ

theorem instantiateBound_onlyAdom {V : Type u} (D : Nat) (hD : 0 < D)
    (t : Affine V) {φ : EmbeddedFormula σ (Option V)} (hφ : φ.OnlyAdom) :
    (instantiateBound D hD t φ).OnlyAdom :=
  compile_onlyAdom D hD t boundMap hφ

/-- If `D * y = t`, the generated active-domain-only formula is exactly the
original matrix evaluated at `y`. -/
theorem instantiateBound_correct {V : Type u} (D : Nat) (hD : 0 < D)
    (t : Affine V) {φ : EmbeddedFormula σ (Option V)} (hφ : φ.OnlyAdom)
    (M : IntEventDatabase σ) (ν : V → Int) (y : Int)
    (ht : (D : Int) * y = t.eval ν) :
    EmbeddedFormula.sat M ν (instantiateBound D hD t φ) ↔
      EmbeddedFormula.sat M (extendInt ν y) φ := by
  apply compile_correct D hD t boundMap hφ M (extendInt ν y) ν y ht
  intro x
  cases x <;> rfl

end ScaledSubstitution

end
end RV.Extensions.UniformTC0.LIA
