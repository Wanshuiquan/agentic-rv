module

public import Extensions.RQC.Syntax.Compiler.Core

@[expose] public section

/-!
# Structural compilation with binder-sensitive leaf state

A contextual kit carries whatever pure arithmetic graph data an arithmetic
leaf needs. Its lift operation moves that data through an active-domain
binder. The semantic theorem threads an explicit validity invariant, so graph
uniqueness and chosen witnesses only have to hold in reachable contexts.
-/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section

variable {σ : Vocabulary}

structure ContextualKit (σ : Vocabulary) where
  Context : Type → Type → Type 1
  erase : {W U : Type} → Context W U → Erasure W U
  atom : {W U : Type} → Context W U → ArithAtom W → FOFormula σ U
  lift : {W U : Type} → Context W U → Context (Option W) (Option U)
  erase_lift : ∀ {W U : Type} (C : Context W U),
    erase (lift C) = (erase C).lift

namespace ContextualKit

variable (K : ContextualKit σ)

theorem noTargetDB_lift {W U : Type} (C : K.Context W U)
    {φ : FOFormula σ (Option W)}
    (h : Syntax.NoTargetDBWith (K.erase C).target (.exAdom φ)) :
    Syntax.NoTargetDBWith (K.erase (K.lift C)).target φ := by
  rw [K.erase_lift C]
  exact h

/-- Proof-free structural traversal with binder-sensitive arithmetic state. -/
def compile? {W U : Type} (C : K.Context W U) :
    FOFormula σ W → Option (FOFormula σ U)
  | .atom a => some (K.atom C a)
  | .rel r z xs =>
      if hz : (K.erase C).target.test z = false then
        if hxs : ∀ i, (K.erase C).target.test (xs i) = false then
          some (.rel r ((K.erase C).project z hz)
            (fun i => (K.erase C).project (xs i) (hxs i)))
        else none
      else none
  | .time x =>
      if hx : (K.erase C).target.test x = false then
        some (.time ((K.erase C).project x hx))
      else none
  | .data x =>
      if hx : (K.erase C).target.test x = false then
        some (.data ((K.erase C).project x hx))
      else none
  | .neg φ => (compile? C φ).map .neg
  | .conj φ ψ => do
      let χ ← compile? C φ
      let ω ← compile? C ψ
      pure (.conj χ ω)
  | .ex _ => none
  | .exAdom φ => (compile? (K.lift C) φ).map .exAdom

/-- The formula-valued traversal; normalized inputs never use the fallback. -/
def compile {W U : Type} (C : K.Context W U) (φ : FOFormula σ W) :
    FOFormula σ U :=
  (compile? K C φ).getD FOFormula.falsity

theorem compile?_exists {W U : Type} (C : K.Context W U)
    {φ : FOFormula σ W} (hφ : OnlyAdom φ)
    (hdb : Syntax.NoTargetDBWith (K.erase C).target φ) :
    ∃ χ, compile? K C φ = some χ := by
  induction hφ generalizing U with
  | atom a => exact ⟨K.atom C a, rfl⟩
  | rel r z xs =>
      refine ⟨.rel r ((K.erase C).project z hdb.1)
        (fun i => (K.erase C).project (xs i) (hdb.2 i)), ?_⟩
      simp [compile?, hdb.1, hdb.2]
  | time x =>
      change (K.erase C).target.test x = false at hdb
      exact ⟨.time ((K.erase C).project x hdb), by simp [compile?, hdb]⟩
  | data x =>
      change (K.erase C).target.test x = false at hdb
      exact ⟨.data ((K.erase C).project x hdb), by simp [compile?, hdb]⟩
  | neg h ih =>
      obtain ⟨χ, hχ⟩ := ih C hdb
      exact ⟨.neg χ, by simp [compile?, hχ]⟩
  | conj h k ih ik =>
      obtain ⟨χ, hχ⟩ := ih C hdb.1
      obtain ⟨ω, hω⟩ := ik C hdb.2
      exact ⟨.conj χ ω, by simp [compile?, hχ, hω]⟩
  | exAdom h ih =>
      have hdb' := noTargetDB_lift K C hdb
      obtain ⟨χ, hχ⟩ := ih (K.lift C) hdb'
      exact ⟨.exAdom χ, by simp [compile?, hχ]⟩

theorem compile_eq_of_eq_some {W U : Type} (C : K.Context W U)
    (φ : FOFormula σ W) (χ : FOFormula σ U)
    (hχ : compile? K C φ = some χ) : compile K C φ = χ := by
  simp [compile, hχ]

@[simp] theorem compile_rel {W U : Type} (C : K.Context W U)
    (r : σ.Rel) (z : W) (xs : Fin (σ.arity r) → W)
    (hz : (K.erase C).target.test z = false)
    (hxs : ∀ i, (K.erase C).target.test (xs i) = false) :
    compile K C (.rel r z xs) =
      .rel r ((K.erase C).project z hz)
        (fun i => (K.erase C).project (xs i) (hxs i)) := by
  simp only [compile, compile?]
  rw [dif_pos hz, dif_pos hxs]
  rfl

@[simp] theorem compile_time {W U : Type} (C : K.Context W U) (x : W)
    (hx : (K.erase C).target.test x = false) :
    compile K C (.time x) = .time ((K.erase C).project x hx) := by
  simp only [compile, compile?]
  rw [dif_pos hx]
  rfl

@[simp] theorem compile_data {W U : Type} (C : K.Context W U) (x : W)
    (hx : (K.erase C).target.test x = false) :
    compile K C (.data x) = .data ((K.erase C).project x hx) := by
  simp only [compile, compile?]
  rw [dif_pos hx]
  rfl

theorem compile_onlyAdom
    (hatom : ∀ {W U : Type} (C : K.Context W U) (a : ArithAtom W),
      OnlyAdom (K.atom C a))
    {W U : Type} (C : K.Context W U) {φ : FOFormula σ W}
    (hφ : OnlyAdom φ)
    (hdb : Syntax.NoTargetDBWith (K.erase C).target φ) :
    OnlyAdom (compile K C φ) := by
  induction hφ generalizing U with
  | atom a => exact hatom C a
  | rel r z xs => rw [compile_rel K C r z xs hdb.1 hdb.2]; exact .rel _ _ _
  | time x =>
      change (K.erase C).target.test x = false at hdb
      rw [compile_time K C x hdb]
      exact .time _
  | data x =>
      change (K.erase C).target.test x = false at hdb
      rw [compile_data K C x hdb]
      exact .data _
  | neg h ih =>
      obtain ⟨χ, hχ⟩ := compile?_exists K C h hdb
      simpa [compile, compile?, hχ] using (OnlyAdom.neg (ih C hdb))
  | conj h k ih ik =>
      obtain ⟨χ, hχ⟩ := compile?_exists K C h hdb.1
      obtain ⟨ω, hω⟩ := compile?_exists K C k hdb.2
      simpa [compile, compile?, hχ, hω] using
        (OnlyAdom.conj (ih C hdb.1) (ik C hdb.2))
  | exAdom h ih =>
      have hdb' := noTargetDB_lift K C hdb
      obtain ⟨χ, hχ⟩ := compile?_exists K (K.lift C) h hdb'
      simpa [compile, compile?, hχ] using
        (OnlyAdom.exAdom (ih (K.lift C) hdb'))

/-- Correctness under a context invariant. The invariant is required only at
the initial context and after the actual active-domain choices made by the
formula, which is the strength needed for lifted root graphs. -/
theorem compile_sat
    (Valid : {W U : Type} → K.Context W U → (U → ℝ) → Prop)
    (M : EventSequence σ) (s r : ℝ)
    (hatom : ∀ {W U : Type} (C : K.Context W U)
      (a : ArithAtom W) (μ : U → ℝ), Valid C μ →
      (ArithAtom.eval ((K.erase C).sourceVal μ r) a ↔
        FOFormula.sat M s μ (K.atom C a)))
    (hlift : ∀ {W U : Type} (C : K.Context W U) (μ : U → ℝ),
      Valid C μ → ∀ a, a ∈ M.activeDomain → Valid (K.lift C) (extend μ a))
    {W U : Type} (C : K.Context W U) {φ : FOFormula σ W}
    (hφ : OnlyAdom φ)
    (hdb : Syntax.NoTargetDBWith (K.erase C).target φ)
    (μ : U → ℝ) (hvalid : Valid C μ) :
    FOFormula.sat M s μ (compile K C φ) ↔
      FOFormula.sat M s ((K.erase C).sourceVal μ r) φ := by
  induction hφ generalizing U μ with
  | atom a => exact (hatom C a μ hvalid).symm
  | rel rel z xs =>
      have hz := (K.erase C).sourceVal_of_notTarget μ r z hdb.1
      have hxs : (fun i => (K.erase C).sourceVal μ r (xs i)) =
          (fun i => μ ((K.erase C).project (xs i) (hdb.2 i))) := by
        funext i
        exact (K.erase C).sourceVal_of_notTarget μ r (xs i) (hdb.2 i)
      rw [compile_rel K C rel z xs hdb.1 hdb.2]
      simp only [FOFormula.sat]
      rw [hz, hxs]
  | time x =>
      change (K.erase C).target.test x = false at hdb
      have hx := (K.erase C).sourceVal_of_notTarget μ r x hdb
      rw [compile_time K C x hdb]
      simp only [FOFormula.sat]
      rw [hx]
  | data x =>
      change (K.erase C).target.test x = false at hdb
      have hx := (K.erase C).sourceVal_of_notTarget μ r x hdb
      rw [compile_data K C x hdb]
      simp only [FOFormula.sat]
      rw [hx]
  | neg h ih =>
      obtain ⟨χ, hχ⟩ := compile?_exists K C h hdb
      change FOFormula.sat M s μ
          ((Option.map FOFormula.neg (compile? K C _)).getD
            (FOFormula.falsity : FOFormula σ U)) ↔ _
      rw [hχ]
      change (¬ FOFormula.sat M s μ χ) ↔ _
      have hi := ih C hdb μ hvalid
      rw [compile_eq_of_eq_some K C _ χ hχ] at hi
      exact not_congr hi
  | conj h k ih ik =>
      obtain ⟨χ, hχ⟩ := compile?_exists K C h hdb.1
      obtain ⟨ω, hω⟩ := compile?_exists K C k hdb.2
      change FOFormula.sat M s μ
          (((compile? K C _).bind fun χ =>
            (compile? K C _).bind fun ω => some (FOFormula.conj χ ω)).getD
              (FOFormula.falsity : FOFormula σ U)) ↔ _
      rw [hχ, hω]
      change (FOFormula.sat M s μ χ ∧ FOFormula.sat M s μ ω) ↔ _
      have hi := ih C hdb.1 μ hvalid
      have hk := ik C hdb.2 μ hvalid
      rw [compile_eq_of_eq_some K C _ χ hχ] at hi
      rw [compile_eq_of_eq_some K C _ ω hω] at hk
      exact and_congr hi hk
  | exAdom h ih =>
      have hdb' := noTargetDB_lift K C hdb
      obtain ⟨χ, hχ⟩ := compile?_exists K (K.lift C) h hdb'
      change FOFormula.sat M s μ
          ((Option.map FOFormula.exAdom (compile? K (K.lift C) _)).getD
            (FOFormula.falsity : FOFormula σ U)) ↔ _
      rw [hχ]
      change (∃ a, a ∈ M.activeDomain ∧ FOFormula.sat M s (extend μ a) χ) ↔ _
      apply exists_congr
      intro a
      constructor
      · rintro ⟨ha, hcompiled⟩
        refine ⟨ha, ?_⟩
        have hi := ih (K.lift C) hdb' (extend μ a)
          (hlift C μ hvalid a ha)
        rw [compile_eq_of_eq_some K (K.lift C) _ χ hχ] at hi
        rw [K.erase_lift C, (K.erase C).sourceVal_lift] at hi
        exact hi.mp hcompiled
      · rintro ⟨ha, hsource⟩
        refine ⟨ha, ?_⟩
        have hi := ih (K.lift C) hdb' (extend μ a)
          (hlift C μ hvalid a ha)
        rw [compile_eq_of_eq_some K (K.lift C) _ χ hχ] at hi
        rw [K.erase_lift C, (K.erase C).sourceVal_lift] at hi
        exact hi.mpr hsource

end ContextualKit

end

end RV.Extensions.RQC.Syntax.Compiler
