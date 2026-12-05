module

public import Extensions.Bridges

@[expose] public section

/-!
# Route 1: the unconditional guarded fragment and concrete real elimination

This module isolates the part of the manuscript's collapse argument that does
not need Proposition FO.  `GuardedTemporalFragment` excludes only unrestricted
temporal `.ex`; it retains active-data quantification, eventually, and until at
arbitrary nesting depth.  Translation of every formula in this whole fragment
already satisfies `OnlyAdom`.

The final definition records the exact one-binder obligation left by the full
collapse target.  The square-root theorem below is one concrete NRA
elimination, but it does not prove that obligation: a matrix may alternate the
real witness with active-domain quantifiers and database relations.

DeepSeek Flash worker
`broker:deepseek-official-flash-ro-572a59b0e735c236:01a20304-7c4a-7883-9cca-34334a0f4b19`
supplied the proof structure accepted in `sat_ex_time_guard`,
`sat_ex_data_guard`, `exists_sq_eq_iff_nonneg`, and the simplified nonempty-lower case of `exists_between_finsets_iff`.  The controller made the
API arguments explicit and compiled the results.  Its coordinate-membership
draft intentionally guessed several incompatible APIs, so the precise proof
`holds_coordinate_mem_dataDomain` was derived and reviewed locally.
-/

namespace RV.Extensions

noncomputable section

variable {σ : Vocabulary}

/-! ## Guards make unrestricted quantification redundant -/

theorem sat_ex_time_guard {V : Type} (M : EventSequence σ) (s : ℝ)
    (ν : V → ℝ) (ψ : FOFormula σ (Option V)) :
    FOFormula.sat M s ν (.ex (.conj (.time none) ψ)) ↔
      FOFormula.sat M s ν (.exAdom (.conj (.time none) ψ)) := by
  simp only [FOFormula.sat, extend_none]
  constructor
  · rintro ⟨a, haTime, haψ⟩
    exact ⟨a, time_mem_activeDomain M haTime, haTime, haψ⟩
  · rintro ⟨a, _haActive, haTime, haψ⟩
    exact ⟨a, haTime, haψ⟩

theorem sat_ex_data_guard {V : Type} (M : EventSequence σ) (s : ℝ)
    (ν : V → ℝ) (ψ : FOFormula σ (Option V)) :
    FOFormula.sat M s ν (.ex (.conj (.data none) ψ)) ↔
      FOFormula.sat M s ν (.exAdom (.conj (.data none) ψ)) := by
  simp only [FOFormula.sat, extend_none]
  constructor
  · rintro ⟨a, haData, haψ⟩
    exact ⟨a, data_mem_activeDomain M haData, haData, haψ⟩
  · rintro ⟨a, _haActive, haData, haψ⟩
    exact ⟨a, haData, haψ⟩

theorem holds_coordinate_mem_dataDomain (M : EventSequence σ)
    {t : ℝ} {r : σ.Rel} {a : Fin (σ.arity r) → ℝ}
    (h : Holds M t r a) (i : Fin (σ.arity r)) :
    a i ∈ M.dataDomain := by
  rw [mem_dataDomain]
  exact ⟨t, h.1, r, a, h.2, i, rfl⟩

theorem sat_rel_coordinate_mem_dataDomain {V : Type} (M : EventSequence σ)
    (s : ℝ) (ν : V → ℝ) (r : σ.Rel) (z : V)
    (xs : Fin (σ.arity r) → V)
    (h : FOFormula.sat M s ν (.rel r z xs))
    (i : Fin (σ.arity r)) :
    ν (xs i) ∈ M.dataDomain :=
  holds_coordinate_mem_dataDomain M h i

/-! ## The recursive unrestricted-free temporal fragment -/

inductive GuardedTemporalFragment {σ : Vocabulary} :
    {V : Type} → TemporalFormula σ V → Prop where
  | atom {V : Type} (a : ArithAtom V) :
      GuardedTemporalFragment (.atom a)
  | rel {V : Type} (r : σ.Rel) (xs : Fin (σ.arity r) → V) :
      GuardedTemporalFragment (.rel r xs)
  | neg {V : Type} {φ : TemporalFormula σ V} :
      GuardedTemporalFragment φ → GuardedTemporalFragment (.neg φ)
  | conj {V : Type} {φ ψ : TemporalFormula σ V} :
      GuardedTemporalFragment φ → GuardedTemporalFragment ψ →
        GuardedTemporalFragment (.conj φ ψ)
  | exAdom {V : Type} {φ : TemporalFormula σ (Option V)} :
      GuardedTemporalFragment φ → GuardedTemporalFragment (.exAdom φ)
  | eventually {V : Type} (I : Interval) {φ : TemporalFormula σ V} :
      GuardedTemporalFragment φ →
        GuardedTemporalFragment (.eventually I φ)
  | until {V : Type} (I : Interval) {φ ψ : TemporalFormula σ V} :
      GuardedTemporalFragment φ → GuardedTemporalFragment ψ →
        GuardedTemporalFragment (.until I φ ψ)

theorem onlyAdom_or {V : Type} {φ ψ : FOFormula σ V}
    (hφ : OnlyAdom φ) (hψ : OnlyAdom ψ) :
    OnlyAdom (FOFormula.or φ ψ) := by
  exact .neg (.conj (.neg hφ) (.neg hψ))

theorem onlyAdom_imp {V : Type} {φ ψ : FOFormula σ V}
    (hφ : OnlyAdom φ) (hψ : OnlyAdom ψ) :
    OnlyAdom (FOFormula.imp φ ψ) := by
  exact onlyAdom_or (.neg hφ) hψ

theorem onlyAdom_allAdom {V : Type} {φ : FOFormula σ (Option V)}
    (hφ : OnlyAdom φ) : OnlyAdom (FOFormula.allAdom φ) := by
  exact .neg (.exAdom (.neg hφ))

theorem delta_onlyAdom {V : Type} (I : Interval) (z u : V) :
    OnlyAdom (FOFormula.delta (σ := σ) I z u) := by
  rcases I with ⟨l, lo, r, ro⟩
  cases lo <;> cases r <;> cases ro <;>
    exact .conj (.atom _) (.atom _)

/-! Each constructor is exposed separately so the final induction contains no
hidden collapse step. -/

theorem translate_atom_onlyAdom {V W : Type} (a : ArithAtom V)
    (ρ : V → W) (z : W) :
    OnlyAdom (translate (σ := σ) (.atom a) ρ z) := by
  exact .atom _

theorem translate_rel_onlyAdom {V W : Type} (r : σ.Rel)
    (xs : Fin (σ.arity r) → V) (ρ : V → W) (z : W) :
    OnlyAdom (translate (.rel r xs) ρ z) := by
  exact .rel _ _ _

theorem translate_neg_onlyAdom {V W : Type} (φ : TemporalFormula σ V)
    (ρ : V → W) (z : W)
    (hφ : OnlyAdom (translate φ ρ z)) :
    OnlyAdom (translate (.neg φ) ρ z) := by
  exact .neg hφ

theorem translate_conj_onlyAdom {V W : Type}
    (φ ψ : TemporalFormula σ V) (ρ : V → W) (z : W)
    (hφ : OnlyAdom (translate φ ρ z))
    (hψ : OnlyAdom (translate ψ ρ z)) :
    OnlyAdom (translate (.conj φ ψ) ρ z) := by
  exact .conj hφ hψ

theorem translate_exAdom_onlyAdom {V W : Type}
    (φ : TemporalFormula σ (Option V)) (ρ : V → W) (z : W)
    (hφ : OnlyAdom (translate φ (Option.map ρ) (some z))) :
    OnlyAdom (translate (.exAdom φ) ρ z) := by
  exact .exAdom (.conj (.data _) hφ)

theorem translate_eventually_onlyAdom {V W : Type} (I : Interval)
    (φ : TemporalFormula σ V) (ρ : V → W) (z : W)
    (hφ : OnlyAdom (translate φ (liftMap ρ) (none : Option W))) :
    OnlyAdom (translate (.eventually I φ) ρ z) := by
  exact .exAdom (.conj (.time _)
    (.conj (delta_onlyAdom I (some z) (none : Option W)) hφ))

theorem translate_until_onlyAdom {V W : Type} (I : Interval)
    (φ ψ : TemporalFormula σ V) (ρ : V → W) (z : W)
    (hφ : OnlyAdom
      (translate φ (doubleLiftMap ρ) (none : Option (Option W))))
    (hψ : OnlyAdom (translate ψ (liftMap ρ) (none : Option W))) :
    OnlyAdom (translate (.until I φ ψ) ρ z) := by
  let guard : FOFormula σ (Option (Option W)) :=
      FOFormula.conj
        (.time (none : Option (Option W)))
        (.conj
          (.atom (.le (.var (some (some z))) (.var none)))
          (.atom (.lt (.var none) (.var (some none)))))
  have hguard : OnlyAdom guard := by
    dsimp [guard]
    exact .conj (.time _) (.conj (.atom _) (.atom _))
  exact .exAdom (.conj (.time _)
    (.conj (delta_onlyAdom I (some z) (none : Option W))
      (.conj hψ (onlyAdom_allAdom (onlyAdom_imp hguard hφ)))))

theorem translate_onlyAdom_of_guarded {V : Type}
    {φ : TemporalFormula σ V} (h : GuardedTemporalFragment φ) :
    ∀ {W : Type} (ρ : V → W) (z : W), OnlyAdom (translate φ ρ z) := by
  induction h with
  | atom a =>
      intro W ρ z
      exact translate_atom_onlyAdom a ρ z
  | rel r xs =>
      intro W ρ z
      exact translate_rel_onlyAdom r xs ρ z
  | neg hφ ih =>
      intro W ρ z
      exact translate_neg_onlyAdom _ ρ z (ih ρ z)
  | conj hφ hψ ihφ ihψ =>
      intro W ρ z
      exact translate_conj_onlyAdom _ _ ρ z (ihφ ρ z) (ihψ ρ z)
  | exAdom hφ ih =>
      intro W ρ z
      exact translate_exAdom_onlyAdom _ ρ z
        (ih (Option.map ρ) (some z))
  | eventually I hφ ih =>
      intro W ρ z
      exact translate_eventually_onlyAdom I _ ρ z
        (ih (liftMap ρ) (none : Option W))
  | «until» I hφ hψ ihφ ihψ =>
      intro W ρ z
      exact translate_until_onlyAdom I _ _ ρ z
        (ihφ (doubleLiftMap ρ) (none : Option (Option W)))
        (ihψ (liftMap ρ) (none : Option W))

theorem trans_onlyAdom_of_guarded {V : Type}
    {φ : TemporalFormula σ V} (h : GuardedTemporalFragment φ) :
    OnlyAdom (trans φ) := by
  exact translate_onlyAdom_of_guarded h (fun x : V => some x) none

/-- Uniform semantic collapse for every formula in the recursive fragment.
The witness formula is chosen before the event sequence, valuation, and time. -/
theorem guarded_fragment_uniform_collapse {V : Type}
    (φ : TemporalFormula σ V) (h : GuardedTemporalFragment φ) :
    ∃ χ : FOFormula σ (Option V), OnlyAdom χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ) (t : ℝ), t ∈ M.times →
        (TemporalFormula.sat M t ν φ ↔
          FOFormula.sat M 0 (extend ν t) χ) := by
  refine ⟨trans φ, trans_onlyAdom_of_guarded h, ?_⟩
  intro M ν t ht
  exact trans_correct M φ ν t 0 ht

/-! ## Concrete elimination over the reals -/

theorem exists_sq_eq_iff_nonneg (y : ℝ) :
    (∃ x : ℝ, x * x = y) ↔ 0 ≤ y := by
  constructor
  · rintro ⟨x, rfl⟩
    nlinarith [sq_nonneg x]
  · intro hy
    exact ⟨Real.sqrt y, Real.mul_self_sqrt hy⟩

def squareRootBody {V : Type} (y : V) : FOFormula σ (Option V) :=
  .atom (.eq (.mul (.var none) (.var none)) (.var (some y)))

def nonnegativeFormula {V : Type} (y : V) : FOFormula σ V :=
  .atom (.le (.const 0) (.var y))

theorem squareRoot_exists_eliminated {V : Type} (M : EventSequence σ)
    (s : ℝ) (ν : V → ℝ) (y : V) :
    FOFormula.sat M s ν (.ex (squareRootBody y)) ↔
      FOFormula.sat M s ν (nonnegativeFormula y) := by
  simpa [squareRootBody, nonnegativeFormula, FOFormula.sat,
    ArithAtom.eval, Poly.eval] using exists_sq_eq_iff_nonneg (ν y)

theorem nonnegativeFormula_onlyAdom {V : Type} (y : V) :
    OnlyAdom (nonnegativeFormula (σ := σ) y) :=
  .atom _

/-- Finite lower and upper bounds have a common real point exactly when every
lower bound lies below every upper bound.  Empty lower or upper sets are
included, matching vacuous conjunctions in quantifier elimination. -/
theorem exists_between_finsets_iff (L U : Finset ℝ) :
    (∃ x : ℝ,
      (∀ l ∈ L, l ≤ x) ∧ (∀ u ∈ U, x ≤ u)) ↔
      ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
  constructor
  · rintro ⟨x, hxL, hxU⟩ l hl u hu
    exact le_trans (hxL l hl) (hxU u hu)
  · intro h
    by_cases hL : L.Nonempty
    · refine ⟨L.max' hL, fun l hl => Finset.le_max' L l hl, ?_⟩
      intro u hu
      exact h (L.max' hL) (Finset.max'_mem L hL) u hu
    · by_cases hU : U.Nonempty
      · refine ⟨U.min' hU, ?_, ?_⟩
        · intro l hl
          exact False.elim (hL ⟨l, hl⟩)
        · intro u hu
          exact Finset.min'_le U u hu
      · refine ⟨0, ?_, ?_⟩
        · intro l hl
          exact False.elim (hL ⟨l, hl⟩)
        · intro u hu
          exact False.elim (hU ⟨u, hu⟩)

/-! This is the decisive unresolved local step for full `FOCollapseStatement`.
It must eliminate one unrestricted real existential whose matrix already uses
only active-domain binders.  Atom-level real QE, such as
`squareRoot_exists_eliminated`, does not establish it because `ψ` can interleave
arithmetic, database relations, negation, and finite-domain quantifiers. -/
abbrev OnlyAdomMatrixRealExistsEliminationStatement :=
  RealExistsEliminationStatement

end

end RV.Extensions
