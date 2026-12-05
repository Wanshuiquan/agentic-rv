module

public import Extensions.RQC.Syntax.Compiler.Bindings
public import Extensions.RQC.Substitution

@[expose] public section

/-!
# Target-aware structural formula compiler

A target erasure projects every non-target source variable into an output
context. Arithmetic leaves are delegated to a polymorphic leaf compiler;
database atoms are copied using the proof that they do not mention the target.
The construction follows active-domain binders capture-safely.
-/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section

variable {σ : Vocabulary}

/-- Projection of every variable except one tracked target. -/
structure Erasure (W U : Type) where
  target : Syntax.Targeting W
  project : ∀ x : W, target.test x = false → U

namespace Erasure

/-- Lift an erasure through one source and output binder. -/
def lift {W U : Type} (C : Erasure W U) : Erasure (Option W) (Option U) where
  target := C.target.lift
  project
    | none, _ => none
    | some x, hx => some (C.project x hx)

/-- The source valuation induced by an output valuation and a chosen value for
the erased target. -/
def sourceVal {W U : Type} (C : Erasure W U)
    (μ : U → ℝ) (r : ℝ) (x : W) : ℝ :=
  if hx : C.target.test x = true then r
  else μ (C.project x (Bool.eq_false_of_not_eq_true hx))

theorem sourceVal_target {W U : Type} (C : Erasure W U)
    (μ : U → ℝ) (r : ℝ) :
    C.sourceVal μ r C.target.point = r := by
  simp [sourceVal, (C.target.test_eq_true C.target.point).mpr rfl]

theorem sourceVal_of_notTarget {W U : Type} (C : Erasure W U)
    (μ : U → ℝ) (r : ℝ) (x : W) (hx : C.target.test x = false) :
    C.sourceVal μ r x = μ (C.project x hx) := by
  have hnot : ¬ C.target.test x = true := by
    simpa [hx]
  simp [sourceVal, hnot]

theorem sourceVal_lift {W U : Type} (C : Erasure W U)
    (μ : U → ℝ) (a r : ℝ) :
    C.lift.sourceVal (extend μ a) r = extend (C.sourceVal μ r) a := by
  funext x
  cases x <;> rfl

end Erasure

/-- Initial erasure into a context with named candidate slots. -/
def initialErasure (S V : Type) : Erasure (Option V) (S ⊕ V) where
  target := Syntax.distinguished V
  project
    | none, h => by simp [Syntax.distinguished] at h
    | some v, _ => .inr v

theorem initial_sourceVal {S V : Type} (slots : S → ℝ)
    (ν : V → ℝ) (r : ℝ) :
    (initialErasure S V).sourceVal (Sum.elim slots ν) r = extend ν r := by
  funext x
  cases x with
  | none => simp [Erasure.sourceVal, initialErasure, Syntax.distinguished]
  | some v => simp [Erasure.sourceVal, initialErasure, Syntax.distinguished]

/-- A leaf compiler works uniformly at every binder depth. -/
abbrev LeafCompiler (σ : Vocabulary) :=
  {W U : Type} → Erasure W U → ArithAtom W → FOFormula σ U

/-- Total, proof-free structural compilation. It returns `none` exactly when
an unrestricted binder is encountered or a database atom still contains the
tracked target. On the normalized active-domain fragment, this cannot happen. -/
def compileFormula? (leaf : LeafCompiler σ) {W U : Type} (C : Erasure W U) :
    FOFormula σ W → Option (FOFormula σ U)
  | .atom a => some (leaf C a)
  | .rel r z xs =>
      if hz : C.target.test z = false then
        if hxs : ∀ i, C.target.test (xs i) = false then
          some (.rel r (C.project z hz) (fun i => C.project (xs i) (hxs i)))
        else none
      else none
  | .time x =>
      if hx : C.target.test x = false then some (.time (C.project x hx)) else none
  | .data x =>
      if hx : C.target.test x = false then some (.data (C.project x hx)) else none
  | .neg φ => (compileFormula? leaf C φ).map .neg
  | .conj φ ψ => do
      let χ ← compileFormula? leaf C φ
      let ω ← compileFormula? leaf C ψ
      pure (.conj χ ω)
  | .ex _ => none
  | .exAdom φ => (compileFormula? leaf C.lift φ).map .exAdom

/-- Active-domain, target-free formulas always compile successfully. -/
theorem compileFormula?_exists (leaf : LeafCompiler σ)
    {W U : Type} (C : Erasure W U) {φ : FOFormula σ W}
    (hφ : OnlyAdom φ) (hdb : Syntax.NoTargetDBWith C.target φ) :
    ∃ χ, compileFormula? leaf C φ = some χ := by
  induction hφ generalizing U with
  | atom a => exact ⟨leaf C a, rfl⟩
  | rel r z xs =>
      refine ⟨.rel r (C.project z hdb.1)
        (fun i => C.project (xs i) (hdb.2 i)), ?_⟩
      simp [compileFormula?, hdb.1, hdb.2]
  | time x =>
      change C.target.test x = false at hdb
      exact ⟨.time (C.project x hdb), by simp [compileFormula?, hdb]⟩
  | data x =>
      change C.target.test x = false at hdb
      exact ⟨.data (C.project x hdb), by simp [compileFormula?, hdb]⟩
  | neg h ih =>
      obtain ⟨χ, hχ⟩ := ih C hdb
      exact ⟨.neg χ, by simp [compileFormula?, hχ]⟩
  | conj h k ih ik =>
      obtain ⟨χ, hχ⟩ := ih C hdb.1
      obtain ⟨ω, hω⟩ := ik C hdb.2
      exact ⟨.conj χ ω, by simp [compileFormula?, hχ, hω]⟩
  | exAdom h ih =>
      obtain ⟨χ, hχ⟩ := ih C.lift hdb
      exact ⟨.exAdom χ, by simp [compileFormula?, hχ]⟩

/-- The formula-valued compiler uses false only on malformed inputs. The
success theorem above rules that fallback out for every intended input. -/
def compileFormula (leaf : LeafCompiler σ) {W U : Type} (C : Erasure W U)
    (φ : FOFormula σ W) : FOFormula σ U :=
  (compileFormula? leaf C φ).getD FOFormula.falsity

@[simp] theorem compileFormula_rel (leaf : LeafCompiler σ)
    {W U : Type} (C : Erasure W U) (r : σ.Rel) (z : W)
    (xs : Fin (σ.arity r) → W)
    (hz : C.target.test z = false)
    (hxs : ∀ i, C.target.test (xs i) = false) :
    compileFormula leaf C (.rel r z xs) =
      .rel r (C.project z hz) (fun i => C.project (xs i) (hxs i)) := by
  simp only [compileFormula, compileFormula?]
  rw [dif_pos hz, dif_pos hxs]
  rfl

@[simp] theorem compileFormula_time (leaf : LeafCompiler σ)
    {W U : Type} (C : Erasure W U) (x : W)
    (hx : C.target.test x = false) :
    compileFormula leaf C (.time x) = .time (C.project x hx) := by
  simp only [compileFormula, compileFormula?]
  rw [dif_pos hx]
  rfl

@[simp] theorem compileFormula_data (leaf : LeafCompiler σ)
    {W U : Type} (C : Erasure W U) (x : W)
    (hx : C.target.test x = false) :
    compileFormula leaf C (.data x) = .data (C.project x hx) := by
  simp only [compileFormula, compileFormula?]
  rw [dif_pos hx]
  rfl

theorem compileFormula_eq_of_eq_some (leaf : LeafCompiler σ)
    {W U : Type} (C : Erasure W U) (φ : FOFormula σ W)
    (χ : FOFormula σ U) (hχ : compileFormula? leaf C φ = some χ) :
    compileFormula leaf C φ = χ := by
  simp [compileFormula, hχ]

theorem compileFormula_onlyAdom (leaf : LeafCompiler σ)
    (hleaf : ∀ {W U : Type} (C : Erasure W U) (a : ArithAtom W),
      OnlyAdom (leaf C a))
    {W U : Type} (C : Erasure W U) {φ : FOFormula σ W}
    (hφ : OnlyAdom φ) (hdb : Syntax.NoTargetDBWith C.target φ) :
    OnlyAdom (compileFormula leaf C φ) := by
  induction hφ generalizing U with
  | atom a => exact hleaf C a
  | rel r z xs =>
      rw [compileFormula_rel leaf C r z xs hdb.1 hdb.2]
      exact .rel _ _ _
  | time x =>
      change C.target.test x = false at hdb
      rw [compileFormula_time leaf C x hdb]
      exact .time _
  | data x =>
      change C.target.test x = false at hdb
      rw [compileFormula_data leaf C x hdb]
      exact .data _
  | neg h ih =>
      obtain ⟨χ, hχ⟩ := compileFormula?_exists leaf C h hdb
      simpa [compileFormula, compileFormula?, hχ] using
        (OnlyAdom.neg (ih C hdb))
  | conj h k ih ik =>
      obtain ⟨χ, hχ⟩ := compileFormula?_exists leaf C h hdb.1
      obtain ⟨ω, hω⟩ := compileFormula?_exists leaf C k hdb.2
      simpa [compileFormula, compileFormula?, hχ, hω] using
        (OnlyAdom.conj (ih C hdb.1) (ik C hdb.2))
  | exAdom h ih =>
      obtain ⟨χ, hχ⟩ := compileFormula?_exists leaf C.lift h hdb
      simpa [compileFormula, compileFormula?, hχ] using
        (OnlyAdom.exAdom (ih C.lift hdb))

theorem compileFormula_sat (leaf : LeafCompiler σ)
    {W U : Type} (C : Erasure W U) {φ : FOFormula σ W}
    (hφ : OnlyAdom φ) (hdb : Syntax.NoTargetDBWith C.target φ)
    (M : EventSequence σ) (s : ℝ) (μ : U → ℝ) (r : ℝ)
    (hleaf : ∀ {W' U' : Type} (C' : Erasure W' U')
      (a : ArithAtom W') (μ' : U' → ℝ),
      ArithAtom.eval (C'.sourceVal μ' r) a ↔
        FOFormula.sat M s μ' (leaf C' a)) :
    FOFormula.sat M s μ (compileFormula leaf C φ) ↔
      FOFormula.sat M s (C.sourceVal μ r) φ := by
  induction hφ generalizing U μ with
  | atom a =>
      exact (hleaf C a μ).symm
  | rel rel z xs =>
      have hz := C.sourceVal_of_notTarget μ r z hdb.1
      have hxs : (fun i => C.sourceVal μ r (xs i)) =
          (fun i => μ (C.project (xs i) (hdb.2 i))) := by
        funext i
        exact C.sourceVal_of_notTarget μ r (xs i) (hdb.2 i)
      rw [compileFormula_rel leaf C rel z xs hdb.1 hdb.2]
      simp only [FOFormula.sat]
      rw [hz, hxs]
  | time x =>
      change C.target.test x = false at hdb
      have hx := C.sourceVal_of_notTarget μ r x hdb
      rw [compileFormula_time leaf C x hdb]
      simp only [FOFormula.sat]
      rw [hx]
  | data x =>
      change C.target.test x = false at hdb
      have hx := C.sourceVal_of_notTarget μ r x hdb
      rw [compileFormula_data leaf C x hdb]
      simp only [FOFormula.sat]
      rw [hx]
  | neg h ih =>
      obtain ⟨χ, hχ⟩ := compileFormula?_exists leaf C h hdb
      change FOFormula.sat M s μ
          ((Option.map FOFormula.neg (compileFormula? leaf C _)).getD
            (FOFormula.falsity : FOFormula σ U)) ↔ _
      rw [hχ]
      change (¬ FOFormula.sat M s μ χ) ↔ _
      have hi := ih C hdb μ
      rw [compileFormula_eq_of_eq_some leaf C _ χ hχ] at hi
      exact not_congr hi
  | conj h k ih ik =>
      obtain ⟨χ, hχ⟩ := compileFormula?_exists leaf C h hdb.1
      obtain ⟨ω, hω⟩ := compileFormula?_exists leaf C k hdb.2
      change FOFormula.sat M s μ
          (((compileFormula? leaf C _).bind fun χ =>
            (compileFormula? leaf C _).bind fun ω => some (FOFormula.conj χ ω)).getD
              (FOFormula.falsity : FOFormula σ U)) ↔ _
      rw [hχ, hω]
      change (FOFormula.sat M s μ χ ∧ FOFormula.sat M s μ ω) ↔ _
      have hi := ih C hdb.1 μ
      have hk := ik C hdb.2 μ
      rw [compileFormula_eq_of_eq_some leaf C _ χ hχ] at hi
      rw [compileFormula_eq_of_eq_some leaf C _ ω hω] at hk
      exact and_congr hi hk
  | exAdom h ih =>
      obtain ⟨χ, hχ⟩ := compileFormula?_exists leaf C.lift h hdb
      change FOFormula.sat M s μ
          ((Option.map FOFormula.exAdom (compileFormula? leaf C.lift _)).getD
            (FOFormula.falsity : FOFormula σ U)) ↔ _
      rw [hχ]
      change (∃ a, a ∈ M.activeDomain ∧ FOFormula.sat M s (extend μ a) χ) ↔ _
      apply exists_congr
      intro a
      apply and_congr Iff.rfl
      have hi := ih C.lift hdb (extend μ a)
      rw [compileFormula_eq_of_eq_some leaf C.lift _ χ hχ,
        C.sourceVal_lift] at hi
      exact hi


end

end RV.Extensions.RQC.Syntax.Compiler

