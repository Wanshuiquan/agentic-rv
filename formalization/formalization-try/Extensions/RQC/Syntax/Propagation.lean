module

public import Extensions.RQC.Syntax.Database

@[expose] public section

/-!
# Propagating arithmetic-atom equivalence

After database normalization, two valuations that agree away from the tracked
real variable give identical meanings to every database atom. The only
remaining obligation is equivalence of arithmetic atoms. ArithAtomsEquivalent
states exactly that obligation and transports it through Boolean constructors
and binders. The main theorem then propagates it to full satisfaction.

DeepSeek Flash worker
`broker:deepseek-official-flash-ro-572a59b0e735c236:01a207eb-400c-7231-ae64-b0aded95e928`
supplied the checked proof pattern for lifting valuation agreement and for the
active-domain binder case of the structural propagation theorem. The
controller specialized and compiled that pattern against the project syntax.
-/

namespace RV.Extensions.RQC.Syntax

noncomputable section

variable {σ : Vocabulary}

/-- Two valuations agree at every variable other than the tracked target. -/
def AgreeOffTarget {W : Type} (D : Targeting W)
    (ν₁ ν₂ : W → ℝ) : Prop :=
  ∀ x, D.test x = false → ν₁ x = ν₂ x

theorem AgreeOffTarget.lift {W : Type} {D : Targeting W}
    {ν₁ ν₂ : W → ℝ} (h : AgreeOffTarget D ν₁ ν₂) (a : ℝ) :
    AgreeOffTarget D.lift (extend ν₁ a) (extend ν₂ a) := by
  intro x hx
  cases x with
  | none => rfl
  | some x =>
      exact h x hx

/-- The arithmetic leaves of a formula have the same truth value under two
valuations. Binder clauses use the same witness on both sides; active-domain
binders require the condition only for values that can actually be chosen. -/
def ArithAtomsEquivalent {W : Type} (M : EventSequence σ)
    (ν₁ ν₂ : W → ℝ) : FOFormula σ W → Prop
  | .atom a => ArithAtom.eval ν₁ a ↔ ArithAtom.eval ν₂ a
  | .rel _ _ _ => True
  | .time _ => True
  | .data _ => True
  | .neg φ => ArithAtomsEquivalent M ν₁ ν₂ φ
  | .conj φ ψ =>
      ArithAtomsEquivalent M ν₁ ν₂ φ ∧
      ArithAtomsEquivalent M ν₁ ν₂ ψ
  | .ex φ =>
      ∀ a : ℝ, ArithAtomsEquivalent M (extend ν₁ a) (extend ν₂ a) φ
  | .exAdom φ =>
      ∀ a : ℝ, a ∈ M.activeDomain →
        ArithAtomsEquivalent M (extend ν₁ a) (extend ν₂ a) φ

theorem sat_rel_iff_of_agreeOffTarget {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν₁ ν₂ : W → ℝ)
    (r : σ.Rel) (z : W) (xs : Fin (σ.arity r) → W)
    (hdb : NoTargetDBWith D (.rel r z xs))
    (hagree : AgreeOffTarget D ν₁ ν₂) :
    FOFormula.sat M s ν₁ (.rel r z xs) ↔
      FOFormula.sat M s ν₂ (.rel r z xs) := by
  have hz : ν₁ z = ν₂ z := hagree z hdb.1
  have hxs : (fun i => ν₁ (xs i)) = (fun i => ν₂ (xs i)) := by
    funext i
    exact hagree (xs i) (hdb.2 i)
  simp only [FOFormula.sat]
  rw [hz, hxs]

theorem sat_time_iff_of_agreeOffTarget {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν₁ ν₂ : W → ℝ) (x : W)
    (hdb : D.test x = false)
    (hagree : AgreeOffTarget D ν₁ ν₂) :
    FOFormula.sat M s ν₁ (.time x) ↔
      FOFormula.sat M s ν₂ (.time x) := by
  simp only [FOFormula.sat]
  rw [hagree x hdb]

theorem sat_data_iff_of_agreeOffTarget {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν₁ ν₂ : W → ℝ) (x : W)
    (hdb : D.test x = false)
    (hagree : AgreeOffTarget D ν₁ ν₂) :
    FOFormula.sat M s ν₁ (.data x) ↔
      FOFormula.sat M s ν₂ (.data x) := by
  simp only [FOFormula.sat]
  rw [hagree x hdb]

/-- Arithmetic-leaf equivalence propagates through all connectives and binders
once database atoms have been made independent of the target. -/
theorem sat_iff_of_arithAtomsEquivalent {W : Type} (D : Targeting W)
    (M : EventSequence σ) (s : ℝ) (ν₁ ν₂ : W → ℝ)
    (φ : FOFormula σ W)
    (hdb : NoTargetDBWith D φ)
    (hagree : AgreeOffTarget D ν₁ ν₂)
    (harith : ArithAtomsEquivalent M ν₁ ν₂ φ) :
    FOFormula.sat M s ν₁ φ ↔ FOFormula.sat M s ν₂ φ := by
  induction φ with
  | atom a =>
      exact harith
  | rel r z xs =>
      exact sat_rel_iff_of_agreeOffTarget D M s ν₁ ν₂ r z xs hdb hagree
  | time x =>
      exact sat_time_iff_of_agreeOffTarget D M s ν₁ ν₂ x hdb hagree
  | data x =>
      exact sat_data_iff_of_agreeOffTarget D M s ν₁ ν₂ x hdb hagree
  | neg φ ih =>
      exact not_congr (ih D ν₁ ν₂ hdb hagree harith)
  | conj φ ψ ihφ ihψ =>
      exact and_congr
        (ihφ D ν₁ ν₂ hdb.1 hagree harith.1)
        (ihψ D ν₁ ν₂ hdb.2 hagree harith.2)
  | ex φ ih =>
      exact exists_congr (fun a =>
        ih D.lift (extend ν₁ a) (extend ν₂ a) hdb
          (hagree.lift a) (harith a))
  | exAdom φ ih =>
      constructor
      · rintro ⟨a, ha, hφ⟩
        exact ⟨a, ha, (ih D.lift (extend ν₁ a) (extend ν₂ a) hdb
          (hagree.lift a) (harith a ha)).mp hφ⟩
      · rintro ⟨a, ha, hφ⟩
        exact ⟨a, ha, (ih D.lift (extend ν₁ a) (extend ν₂ a) hdb
          (hagree.lift a) (harith a ha)).mpr hφ⟩

/-- Changing only the initial distinguished value preserves agreement away
from the target. -/
theorem agreeOffTarget_extend {V : Type} (ν : V → ℝ) (z z' : ℝ) :
    AgreeOffTarget (distinguished V) (extend ν z) (extend ν z') := by
  intro x hx
  cases x with
  | none =>
      simp [distinguished] at hx
  | some x => rfl

/-- Specialized sampling interface for a normalized formula over Option V. -/
theorem sat_extend_iff_of_arithAtomsEquivalent {V : Type}
    (M : EventSequence σ) (s : ℝ) (ν : V → ℝ) (z z' : ℝ)
    (φ : FOFormula σ (Option V))
    (hdb : NoTargetDB φ)
    (harith : ArithAtomsEquivalent M (extend ν z) (extend ν z') φ) :
    FOFormula.sat M s (extend ν z) φ ↔
      FOFormula.sat M s (extend ν z') φ :=
  sat_iff_of_arithAtomsEquivalent (distinguished V) M s
    (extend ν z) (extend ν z') φ hdb
    (agreeOffTarget_extend ν z z') harith

/-- Combined interface: normalize an OnlyAdom formula, then reduce changing
the real witness to arithmetic-atom equivalence on that fixed normal form. -/
theorem normalized_sat_extend_iff {V : Type}
    (M : EventSequence σ) (s : ℝ) (ν : V → ℝ) (z z' : ℝ)
    (φ : FOFormula σ (Option V))
    (harith : ArithAtomsEquivalent M (extend ν z) (extend ν z')
      (eliminateTargetDB φ)) :
    FOFormula.sat M s (extend ν z) φ ↔
      FOFormula.sat M s (extend ν z') φ := by
  exact (eliminateTargetDB_sat M s (extend ν z) φ).symm |>.trans
    ((sat_extend_iff_of_arithAtomsEquivalent M s ν z z'
      (eliminateTargetDB φ) (eliminateTargetDB_noTargetDB φ) harith).trans
    (eliminateTargetDB_sat M s (extend ν z') φ))

end

end RV.Extensions.RQC.Syntax

