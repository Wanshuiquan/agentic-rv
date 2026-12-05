module

public import CrvBase

@[expose] public section

namespace CRV

open RV

/-! Embedding of the older temporal syntax into the common core. -/
def embedCommon {σ : Vocabulary} {V : Type} :
    TemporalFormula σ V → CoreFormula σ V
  | .atom a => .atom a
  | .rel r xs => .rel r xs
  | .neg φ => .neg (embedCommon φ)
  | .conj φ ψ => .conj (embedCommon φ) (embedCommon ψ)
  | .ex φ => .exR (embedCommon φ)
  | .exAdom φ => .exAdom (embedCommon φ)
  | .eventually I φ => .eventually I (embedCommon φ)
  | .until I φ ψ => .until I (embedCommon φ) (embedCommon ψ)

namespace CoreFormula

theorem sat_rename {σ : Vocabulary} {V W : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (φ : CoreFormula σ V) (f : V → W) (ν : W → ℝ) :
    sat τ i ν (rename f φ) ↔ sat τ i (fun v => ν (f v)) φ := by
  induction φ generalizing W i with
  | atom a => exact ArithAtom.eval_rename f ν a
  | rel r xs => simp [rename, sat]
  | tp v => simp [rename, sat]
  | neg φ ih => simpa [rename, sat] using (not_congr (ih (i := i) f ν))
  | conj φ ψ ihφ ihψ =>
      simp only [rename, sat]
      constructor
      · rintro ⟨a,b⟩; exact ⟨(ihφ (i := i) f ν).mp a, (ihψ (i := i) f ν).mp b⟩
      · rintro ⟨a,b⟩; exact ⟨(ihφ (i := i) f ν).mpr a, (ihψ (i := i) f ν).mpr b⟩
  | disj φ ψ ihφ ihψ =>
      simp only [rename, sat]
      constructor
      · rintro (a|b)
        · exact Or.inl ((ihφ (i := i) f ν).mp a)
        · exact Or.inr ((ihψ (i := i) f ν).mp b)
      · rintro (a|b)
        · exact Or.inl ((ihφ (i := i) f ν).mpr a)
        · exact Or.inr ((ihψ (i := i) f ν).mpr b)
  | prev I φ ih =>
      simp only [rename, sat]
      constructor <;> rintro ⟨h, d, hs⟩ <;> refine ⟨h, d, ?_⟩
      · exact (ih (W := W) (i := _) f ν).mp hs
      · exact (ih (W := W) (i := _) f ν).mpr hs
  | once I φ ih =>
      simp only [rename, sat]
      constructor
      · rintro ⟨j, hj, hd, hs⟩; exact ⟨j, hj, hd, (ih (W := W) (i := j) f ν).mp hs⟩
      · rintro ⟨j, hj, hd, hs⟩; exact ⟨j, hj, hd, (ih (W := W) (i := j) f ν).mpr hs⟩
  | since I φ ψ ihφ ihψ =>
      simp only [rename, sat]
      constructor <;> rintro ⟨j, hj, hd, hs, hφ⟩
      · refine ⟨j, hj, hd, (ihψ (W := W) (i := j) f ν).mp hs, ?_⟩
        intro k hk hki; exact (ihφ (W := W) (i := k) f ν).mp (hφ k hk hki)
      · refine ⟨j, hj, hd, (ihψ (W := W) (i := j) f ν).mpr hs, ?_⟩
        intro k hk hki; exact (ihφ (W := W) (i := k) f ν).mpr (hφ k hk hki)
  | next I φ ih =>
      simp only [rename, sat]
      constructor
      · rintro ⟨h, d, hs⟩; exact ⟨h, d, (ih (W := W) (i := _) f ν).mp hs⟩
      · rintro ⟨h, d, hs⟩; exact ⟨h, d, (ih (W := W) (i := _) f ν).mpr hs⟩
  | eventually I φ ih =>
      simp only [rename, sat]
      constructor
      · rintro ⟨j, hj, hd, hs⟩; exact ⟨j, hj, hd, (ih (W := W) (i := j) f ν).mp hs⟩
      · rintro ⟨j, hj, hd, hs⟩; exact ⟨j, hj, hd, (ih (W := W) (i := j) f ν).mpr hs⟩
  | «until» I φ ψ ihφ ihψ =>
      simp only [rename, sat]
      constructor <;> rintro ⟨j, hj, hd, hs, hφ⟩
      · refine ⟨j, hj, hd, (ihψ (W := W) (i := j) f ν).mp hs, ?_⟩
        intro k hki hkj; exact (ihφ (W := W) (i := k) f ν).mp (hφ k hki hkj)
      · refine ⟨j, hj, hd, (ihψ (W := W) (i := j) f ν).mpr hs, ?_⟩
        intro k hki hkj; exact (ihφ (W := W) (i := k) f ν).mpr (hφ k hki hkj)
  | exAdom φ ih =>
      simp only [rename, sat]
      constructor <;> rintro ⟨a, ha, hs⟩ <;> refine ⟨a, ha, ?_⟩
      · simpa [extend_comp_optionMap] using (ih (W := Option W) (i := i) (Option.map f) (extend ν a)).mp hs
      have hs' : sat τ i (fun v => extend ν a (Option.map f v)) φ := by simpa [extend_comp_optionMap] using hs
      simpa [extend_comp_optionMap] using (ih (W := Option W) (i := i) (Option.map f) (extend ν a)).mpr hs'
  | exR φ ih =>
      simp only [rename, sat]
      constructor <;> rintro ⟨a, hs⟩ <;> refine ⟨a, ?_⟩
      · simpa [extend_comp_optionMap] using (ih (W := Option W) (i := i) (Option.map f) (extend ν a)).mp hs
      have hs' : sat τ i (fun v => extend ν a (Option.map f v)) φ := by simpa [extend_comp_optionMap] using hs
      simpa [extend_comp_optionMap] using (ih (W := Option W) (i := i) (Option.map f) (extend ν a)).mpr hs'

theorem sat_neg_conj {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (φ ψ : CoreFormula σ V) :
    sat τ i ν (.neg (.conj φ ψ)) ↔ ¬ sat τ i ν φ ∨ ¬ sat τ i ν ψ := by
  simp only [sat]
  tauto

theorem sat_neg_disj {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (φ ψ : CoreFormula σ V) :
    sat τ i ν (.neg (.disj φ ψ)) ↔ ¬ sat τ i ν φ ∧ ¬ sat τ i ν ψ := by simp [sat]

theorem sat_neg_neg {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (φ : CoreFormula σ V) :
    sat τ i ν (.neg (.neg φ)) ↔ sat τ i ν φ := by simp [sat]

theorem sat_neg_exR {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (φ : CoreFormula σ (Option V)) :
    sat τ i ν (.neg (.exR φ)) ↔ ∀ a : ℝ, ¬ sat τ i (extend ν a) φ := by simp [sat]

theorem sat_neg_exAdom {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (φ : CoreFormula σ (Option V)) :
    sat τ i ν (.neg (.exAdom φ)) ↔ ∀ a ∈ τ.dataDomain, ¬ sat τ i (extend ν a) φ := by
  simp only [sat]
  constructor
  · intro h a ha hs; exact h ⟨a, ha, hs⟩
  · intro h hq; rcases hq with ⟨a, ha, hs⟩; exact h a ha hs

theorem exR_disj {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (φ ψ : CoreFormula σ (Option V)) :
    sat τ i ν (.exR (.disj φ ψ)) ↔ sat τ i ν (.exR φ) ∨ sat τ i ν (.exR ψ) := by
  simp only [sat]
  constructor
  · rintro ⟨a, hφ | hψ⟩
    · exact Or.inl ⟨a, hφ⟩
    · exact Or.inr ⟨a, hψ⟩
  · rintro (⟨a, hφ⟩ | ⟨a, hψ⟩)
    · exact ⟨a, Or.inl hφ⟩
    · exact ⟨a, Or.inr hψ⟩

theorem exR_conj_indep {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (φ : CoreFormula σ V)
    (ψ : CoreFormula σ (Option V)) :
    sat τ i ν (.exR (.conj (rename (fun v => some v) φ) ψ)) ↔
      sat τ i ν φ ∧ sat τ i ν (.exR ψ) := by simp [sat, sat_rename]

theorem exR_once {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (I : Interval) (φ : CoreFormula σ (Option V)) :
    sat τ i ν (.exR (.once I φ)) ↔
      sat τ i ν (.once I (.exR φ)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, h⟩
    rcases h with ⟨j, hj, hd, hs⟩
    exact ⟨j, hj, hd, ⟨a, hs⟩⟩
  · rintro ⟨j, hj, hd, a, hs⟩
    exact ⟨a, ⟨j, hj, hd, hs⟩⟩

theorem exR_eventually {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (I : Interval) (φ : CoreFormula σ (Option V)) :
    sat τ i ν (.exR (.eventually I φ)) ↔
      sat τ i ν (.eventually I (.exR φ)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, h⟩
    rcases h with ⟨j, hj, hd, hs⟩
    exact ⟨j, hj, hd, ⟨a, hs⟩⟩
  · rintro ⟨j, hj, hd, a, hs⟩
    exact ⟨a, ⟨j, hj, hd, hs⟩⟩

theorem exR_prev {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (I : Interval) (φ : CoreFormula σ (Option V)) :
    sat τ i ν (.exR (.prev I φ)) ↔
      sat τ i ν (.prev I (.exR φ)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, h⟩
    rcases h with ⟨hp, d, hs⟩
    exact ⟨hp, d, ⟨a, hs⟩⟩
  · rintro ⟨hp, d, a, hs⟩
    exact ⟨a, ⟨hp, d, hs⟩⟩

theorem exR_next {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (I : Interval) (φ : CoreFormula σ (Option V)) :
    sat τ i ν (.exR (.next I φ)) ↔
      sat τ i ν (.next I (.exR φ)) := by
  simp only [sat]
  constructor
  · rintro ⟨a, h⟩
    rcases h with ⟨hn, d, hs⟩
    exact ⟨hn, d, ⟨a, hs⟩⟩
  · rintro ⟨hn, d, a, hs⟩
    exact ⟨a, ⟨hn, d, hs⟩⟩

end CoreFormula

namespace IndexedTrace

noncomputable def toEventSequence {σ : Vocabulary} (τ : IndexedTrace σ) : EventSequence σ where
  times := τ.timesSet
  nonempty := by
    refine ⟨(τ.ts ⟨0, τ.nonempty⟩ : ℝ), ?_⟩
    simp [IndexedTrace.timesSet]
  snapshot := fun t r =>
    (Finset.univ.filter (fun i : Fin τ.len => (τ.ts i : ℝ) = t)).biUnion
      (fun i => τ.snapshot i r)

@[simp] theorem toEventSequence_times {σ : Vocabulary} (τ : IndexedTrace σ) :
    τ.toEventSequence.times = Finset.univ.image (fun i : Fin τ.len => (τ.ts i : ℝ)) := rfl

@[simp] theorem toEventSequence_snapshot {σ : Vocabulary} (τ : IndexedTrace σ)
    (t : ℝ) (r : σ.Rel) :
    τ.toEventSequence.snapshot t r =
      (Finset.univ.filter (fun i : Fin τ.len => (τ.ts i : ℝ) = t)).biUnion
        (fun i => τ.snapshot i r) := rfl

end IndexedTrace

theorem idx_le_timestamp_iff {σ : Vocabulary} (τ : IndexedTrace σ)
    (hs : StrictMono τ.ts) {i j : Fin τ.len} :
    i ≤ j ↔ (τ.ts i : ℝ) ≤ τ.ts j := by
  constructor
  · intro h; exact_mod_cast τ.mono h
  · intro h; exact hs.le_iff_le.mp (by exact_mod_cast h)

theorem idx_lt_timestamp_iff {σ : Vocabulary} (τ : IndexedTrace σ)
    (hs : StrictMono τ.ts) {i j : Fin τ.len} :
    i < j ↔ (τ.ts i : ℝ) < τ.ts j := by
  constructor
  · intro h; exact_mod_cast hs h
  · intro h
    have hq : τ.ts i < τ.ts j := by exact_mod_cast h
    exact hs.lt_iff_lt.mp hq

private theorem mem_event_times_iff {σ : Vocabulary} (τ : IndexedTrace σ) (t : ℝ) :
    t ∈ τ.toEventSequence.times ↔ ∃ i : Fin τ.len, (τ.ts i : ℝ) = t := by
  simp

private theorem event_snapshot_of_strict {σ : Vocabulary} (τ : IndexedTrace σ)
    (strict : StrictMono τ.ts) (i : Fin τ.len) (r : σ.Rel) :
    τ.toEventSequence.snapshot (τ.ts i : ℝ) r = τ.snapshot i r := by
  ext a
  simp only [IndexedTrace.toEventSequence_snapshot, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, h, ha⟩
    have he : τ.ts j = τ.ts i := by exact_mod_cast h
    simpa only [strict.injective he] using ha
  · intro ha
    exact ⟨i, rfl, ha⟩

private theorem event_data_domain_of_strict {σ : Vocabulary} (τ : IndexedTrace σ)
    (strict : StrictMono τ.ts) (x : ℝ) :
    x ∈ τ.dataDomain ↔ x ∈ τ.toEventSequence.dataDomain := by
  change x ∈ τ.dataDomain ↔ x ∈ RV.dataDomain τ.toEventSequence
  rw [IndexedTrace.mem_dataDomain, RV.mem_dataDomain]
  constructor
  · rintro ⟨i, r, a, ha, k, hk⟩
    exact ⟨(τ.ts i : ℝ), (mem_event_times_iff τ _).mpr ⟨i, rfl⟩, r, a,
      by simpa only [event_snapshot_of_strict τ strict] using ha, k, hk⟩
  · rintro ⟨t, ht, r, a, ha, k, hk⟩
    obtain ⟨i, rfl⟩ := (mem_event_times_iff τ _).mp ht
    exact ⟨i, r, a, by simpa only [event_snapshot_of_strict τ strict] using ha, k, hk⟩

/-- The embedding preserves satisfaction at every index of a strictly increasing trace. -/
theorem indexedTrace_iff_eventSequence_of_strict {σ : Vocabulary} {V : Type}
    (τ : IndexedTrace σ) (strict : StrictMono τ.ts) (φ : TemporalFormula σ V)
    (wf : φ.WellFormed) (i : Fin τ.len) (ν : V → ℝ) :
    CoreFormula.sat τ i ν (embedCommon φ) ↔
      TemporalFormula.sat τ.toEventSequence (τ.ts i : ℝ) ν φ := by
  induction φ generalizing i with
  | atom a => rfl
  | rel r xs =>
    simp only [embedCommon, CoreFormula.sat, TemporalFormula.sat, IndexedTrace.Holds,
      RV.holds_iff, event_snapshot_of_strict τ strict]
    exact ⟨fun h => ⟨(mem_event_times_iff τ _).mpr ⟨i, rfl⟩, h⟩, And.right⟩
  | neg φ ih => exact not_congr (ih (i := i) wf ν)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ (i := i) wf.1 ν) (ihψ (i := i) wf.2 ν)
  | ex φ ih => exact exists_congr fun a => ih (i := i) wf (extend ν a)
  | exAdom φ ih =>
    exact exists_congr fun a =>
      and_congr (event_data_domain_of_strict τ strict a) (ih (i := i) wf (extend ν a))
  | eventually I φ ih =>
    simp only [embedCommon, CoreFormula.sat, TemporalFormula.sat]
    constructor
    · rintro ⟨j, _, hd, hφ⟩
      exact ⟨(τ.ts j : ℝ), (mem_event_times_iff τ _).mpr ⟨j, rfl⟩, hd,
        (ih (i := j) wf.2 ν).mp hφ⟩
    · rintro ⟨t, ht, hd, hφ⟩
      obtain ⟨j, rfl⟩ := (mem_event_times_iff τ _).mp ht
      have hj := sub_nonneg.mp (I.nonnegative_of_contains_of_wellFormed wf.1 hd)
      exact ⟨j, (idx_le_timestamp_iff τ strict).mpr hj, hd, (ih (i := j) wf.2 ν).mpr hφ⟩
  | «until» I φ ψ ihφ ihψ =>
    simp only [embedCommon, CoreFormula.sat, TemporalFormula.sat]
    constructor
    · rintro ⟨j, _, hd, hψ, hφ⟩
      refine ⟨(τ.ts j : ℝ), (mem_event_times_iff τ _).mpr ⟨j, rfl⟩, hd,
        (ihψ (i := j) wf.2.2 ν).mp hψ, ?_⟩
      intro t ht hi hj
      obtain ⟨k, rfl⟩ := (mem_event_times_iff τ _).mp ht
      exact (ihφ (i := k) wf.2.1 ν).mp
        (hφ k ((idx_le_timestamp_iff τ strict).mpr hi) ((idx_lt_timestamp_iff τ strict).mpr hj))
    · rintro ⟨t, ht, hd, hψ, hφ⟩
      obtain ⟨j, rfl⟩ := (mem_event_times_iff τ _).mp ht
      have hj := sub_nonneg.mp (I.nonnegative_of_contains_of_wellFormed wf.1 hd)
      refine ⟨j, (idx_le_timestamp_iff τ strict).mpr hj, hd, (ihψ (i := j) wf.2.2 ν).mpr hψ, ?_⟩
      intro k hi hk
      exact (ihφ (i := k) wf.2.1 ν).mpr
        (hφ (τ.ts k : ℝ) ((mem_event_times_iff τ _).mpr ⟨k, rfl⟩)
          ((idx_le_timestamp_iff τ strict).mp hi) ((idx_lt_timestamp_iff τ strict).mp hk))

end CRV
