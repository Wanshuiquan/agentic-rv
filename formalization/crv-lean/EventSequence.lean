module

public import Mathlib

@[expose] public section

noncomputable section

open scoped Classical

namespace RV

/-! # Event sequences and dynamic databases

Authored with DeepSeek Flash; compiled and integrated by the controller;
semantic review by GPT-5.6 Sol.

This file formalizes the dynamic-database layer of `overleaf/main.tex`.
A vocabulary is finite and relational; every relation symbol has an arity.
An event sequence is a finite nonempty set of real timestamps together
with a finite snapshot of real-valued tuple facts at every timestamp.
Snapshots outside the timestamp set are ignored by `Holds` and by the
domain definitions.
-/

/-- A finite relational vocabulary: a finite type of relation symbols
together with a natural-number arity for each symbol. -/
structure Vocabulary where
  Rel : Type
  finite : Fintype Rel
  arity : Rel → Nat

attribute [instance] Vocabulary.finite

/-- A dynamic database `M = (D, (S_t))`.  `times` is the finite nonempty
timestamp set `D`; `snapshot t r` is the finite relation `r` in the
snapshot at `t`.  Values of `snapshot` outside `times` are ignored. -/
structure EventSequence (σ : Vocabulary) where
  times : Finset ℝ
  nonempty : times.Nonempty
  snapshot : ℝ → (r : σ.Rel) → Finset (Fin (σ.arity r) → ℝ)

/-! ## Data values and active domains -/

/-- The values occurring in one tuple.  This is the contribution of a
single relation entry to the data active domain. -/
def tupleValues {σ : Vocabulary} (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) : Finset ℝ :=
  Finset.univ.image a

@[simp] theorem mem_tupleValues {σ : Vocabulary} {r : σ.Rel}
    {a : Fin (σ.arity r) → ℝ} {x : ℝ} :
    x ∈ tupleValues r a ↔ ∃ i : Fin (σ.arity r), a i = x := by
  simp [tupleValues]

/-- The data values occurring at timestamp `t`, across all relations.
Zero-ary relation facts contribute no values. -/
def snapshotData {σ : Vocabulary} (M : EventSequence σ) (t : ℝ) : Finset ℝ :=
  (Finset.univ : Finset σ.Rel).biUnion (fun r =>
    (M.snapshot t r).biUnion (fun a => tupleValues r a))

@[simp] theorem mem_snapshotData {σ : Vocabulary} (M : EventSequence σ)
    (t x : ℝ) :
    x ∈ snapshotData M t ↔
      ∃ r : σ.Rel, ∃ a ∈ M.snapshot t r,
        ∃ i : Fin (σ.arity r), a i = x := by
  simp [snapshotData]

/-- The trace-global data active domain `A_M`: the union of the data
values occurring in snapshots at timestamps in `times`.  It may be empty. -/
def dataDomain {σ : Vocabulary} (M : EventSequence σ) : Finset ℝ :=
  M.times.biUnion (fun t => snapshotData M t)

@[simp] theorem mem_dataDomain {σ : Vocabulary} (M : EventSequence σ)
    (x : ℝ) :
    x ∈ dataDomain M ↔
      ∃ t ∈ M.times, ∃ r : σ.Rel, ∃ a ∈ M.snapshot t r,
        ∃ i : Fin (σ.arity r), a i = x := by
  simp [dataDomain]

/-- The FO active domain `B_M = D ∪ A_M` of the flattened expansion. -/
def activeDomain {σ : Vocabulary} (M : EventSequence σ) : Finset ℝ :=
  M.times ∪ dataDomain M

@[simp] theorem mem_activeDomain {σ : Vocabulary} (M : EventSequence σ)
    (x : ℝ) :
    x ∈ activeDomain M ↔ x ∈ M.times ∨ x ∈ dataDomain M := by
  simp [activeDomain]

theorem activeDomain_eq_times_union_dataDomain {σ : Vocabulary}
    (M : EventSequence σ) :
    activeDomain M = M.times ∪ dataDomain M := rfl

theorem time_mem_activeDomain {σ : Vocabulary} (M : EventSequence σ)
    {t : ℝ} (ht : t ∈ M.times) : t ∈ activeDomain M := by
  simp [activeDomain, ht]

theorem data_mem_activeDomain {σ : Vocabulary} (M : EventSequence σ)
    {x : ℝ} (hx : x ∈ dataDomain M) : x ∈ activeDomain M := by
  simp [activeDomain, hx]

theorem times_subset_activeDomain {σ : Vocabulary} (M : EventSequence σ) :
    M.times ⊆ activeDomain M := by
  intro t ht
  exact time_mem_activeDomain M ht

theorem dataDomain_subset_activeDomain {σ : Vocabulary}
    (M : EventSequence σ) :
    dataDomain M ⊆ activeDomain M := by
  intro x hx
  exact data_mem_activeDomain M hx

/-! ## Snapshot satisfaction -/

/-- Relational satisfaction in a snapshot: `t ∈ D` and the tuple is a
fact for relation `r` at timestamp `t`. -/
def Holds {σ : Vocabulary} (M : EventSequence σ) (t : ℝ) (r : σ.Rel)
    (tuple : Fin (σ.arity r) → ℝ) : Prop :=
  t ∈ M.times ∧ tuple ∈ M.snapshot t r

@[simp] theorem holds_iff {σ : Vocabulary} (M : EventSequence σ) (t : ℝ)
    (r : σ.Rel) (tuple : Fin (σ.arity r) → ℝ) :
    Holds M t r tuple ↔ t ∈ M.times ∧ tuple ∈ M.snapshot t r :=
  Iff.rfl

/-- Facts supplied outside the trace timestamp set are ignored. -/
theorem not_holds_of_not_mem_times {σ : Vocabulary} (M : EventSequence σ)
    {t : ℝ} {r : σ.Rel} {tuple : Fin (σ.arity r) → ℝ}
    (ht : t ∉ M.times) : ¬ Holds M t r tuple := by
  intro h
  rw [holds_iff] at h
  exact ht h.1

/-! ## Time and Data relations of `S⁺(M)` -/

/-- The unary `Time` relation of the expansion `S⁺(M)`: exactly `D`. -/
def Time {σ : Vocabulary} (M : EventSequence σ) (t : ℝ) : Prop :=
  t ∈ M.times

/-- The unary `Data` relation of the expansion `S⁺(M)`: exactly `A_M`. -/
def Data {σ : Vocabulary} (M : EventSequence σ) (x : ℝ) : Prop :=
  x ∈ dataDomain M

@[simp] theorem time_iff {σ : Vocabulary} (M : EventSequence σ) (t : ℝ) :
    Time M t ↔ t ∈ M.times :=
  Iff.rfl

@[simp] theorem data_iff {σ : Vocabulary} (M : EventSequence σ) (x : ℝ) :
    Data M x ↔ x ∈ dataDomain M :=
  Iff.rfl

/-! ## Flattened timestamped relations -/

/-- Embed a timestamp and a `k`-tuple into a `(k+1)`-tuple. -/
def flattenTuple {n : Nat} (t : ℝ) (a : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons t a

/-- The flattened relation `R'` of `S(M)`: `(t, a)` occurs iff `t ∈ D`
and `a` is a fact for `R` in the snapshot at `t`. -/
def flattenedRelation {σ : Vocabulary} (M : EventSequence σ) (r : σ.Rel) :
    Finset (Fin (σ.arity r + 1) → ℝ) :=
  M.times.biUnion (fun t =>
    (M.snapshot t r).image (fun a => flattenTuple (n := σ.arity r) t a))

@[simp] theorem mem_flattenedRelation {σ : Vocabulary} (M : EventSequence σ)
    (r : σ.Rel) (args : Fin (σ.arity r + 1) → ℝ) :
    args ∈ flattenedRelation M r ↔
      ∃ t ∈ M.times, ∃ a ∈ M.snapshot t r,
        flattenTuple (n := σ.arity r) t a = args := by
  simp [flattenedRelation]

/-- Relational satisfaction for the flattened relation `R'`. -/
def flattenedHolds {σ : Vocabulary} (M : EventSequence σ) (r : σ.Rel)
    (args : Fin (σ.arity r + 1) → ℝ) : Prop :=
  args ∈ flattenedRelation M r

@[simp] theorem flattenedHolds_iff {σ : Vocabulary} (M : EventSequence σ)
    (r : σ.Rel) (args : Fin (σ.arity r + 1) → ℝ) :
    flattenedHolds M r args ↔ args ∈ flattenedRelation M r :=
  Iff.rfl

/-! ## The expanded vocabulary `σ⁺` -/

/-- The expanded vocabulary with flattened relations plus unary `Time`
and `Data`.  The two extra symbols are represented by `Sum.inr 0` and
`Sum.inr 1`. -/
def expandedVocabulary (σ : Vocabulary) : Vocabulary where
  Rel := σ.Rel ⊕ Fin 2
  finite := inferInstance
  arity := fun r =>
    match r with
    | Sum.inl r => σ.arity r + 1
    | Sum.inr _ => 1

/-- The inclusion of a relation symbol into the flattened vocabulary. -/
def flattenedRel (σ : Vocabulary) (r : σ.Rel) :
    (expandedVocabulary σ).Rel :=
  Sum.inl r

/-- The `Time` relation symbol of `σ⁺`. -/
def timeRel (σ : Vocabulary) : (expandedVocabulary σ).Rel :=
  Sum.inr (0 : Fin 2)

/-- The `Data` relation symbol of `σ⁺`. -/
def dataRel (σ : Vocabulary) : (expandedVocabulary σ).Rel :=
  Sum.inr (1 : Fin 2)

theorem flattenedRel_arity (σ : Vocabulary) (r : σ.Rel) :
    (expandedVocabulary σ).arity (flattenedRel σ r) = σ.arity r + 1 := rfl

theorem timeRel_arity (σ : Vocabulary) :
    (expandedVocabulary σ).arity (timeRel σ) = 1 := rfl

theorem dataRel_arity (σ : Vocabulary) :
    (expandedVocabulary σ).arity (dataRel σ) = 1 := rfl

/-! ## Prefix restriction `M_{≤ t}` -/

/-- The prefix `M_{≤ t}` from the manuscript's finite-trace remark.  The
proof `ht : t ∈ M.times` ensures that the prefix timestamp set is nonempty. -/
def restrictPrefix {σ : Vocabulary} (M : EventSequence σ) (t : ℝ)
    (ht : t ∈ M.times) : EventSequence σ where
  times := M.times.filter (fun u => u ≤ t)
  nonempty := by
    refine ⟨t, ?_⟩
    rw [Finset.mem_filter]
    constructor <;> simp [ht]
  snapshot := M.snapshot

theorem prefix_times_eq {σ : Vocabulary} (M : EventSequence σ) (t : ℝ)
    (ht : t ∈ M.times) :
    (restrictPrefix M t ht).times = M.times.filter (fun u => u ≤ t) := rfl

@[simp] theorem mem_prefix_times {σ : Vocabulary} (M : EventSequence σ)
    (t : ℝ) (ht : t ∈ M.times) (u : ℝ) :
    u ∈ (restrictPrefix M t ht).times ↔
      u ∈ M.times.filter (fun v => v ≤ t) :=
  Iff.rfl

@[simp] theorem prefix_snapshot {σ : Vocabulary} (M : EventSequence σ)
    (t : ℝ) (ht : t ∈ M.times) (u : ℝ) (r : σ.Rel) :
    (restrictPrefix M t ht).snapshot u r = M.snapshot u r := rfl

/-- The data active domain of the prefix `M_{≤ t}`. -/
def prefixDataDomain {σ : Vocabulary} (M : EventSequence σ) (t : ℝ)
    (ht : t ∈ M.times) : Finset ℝ :=
  dataDomain (restrictPrefix M t ht)

/-- The full active domain `B_{M_{≤ t}}` of the prefix. -/
def prefixActiveDomain {σ : Vocabulary} (M : EventSequence σ) (t : ℝ)
    (ht : t ∈ M.times) : Finset ℝ :=
  activeDomain (restrictPrefix M t ht)

@[simp] theorem mem_prefixDataDomain {σ : Vocabulary} (M : EventSequence σ)
    (t : ℝ) (ht : t ∈ M.times) (x : ℝ) :
    x ∈ prefixDataDomain M t ht ↔
      ∃ u ∈ (restrictPrefix M t ht).times, ∃ r : σ.Rel,
        ∃ a ∈ (restrictPrefix M t ht).snapshot u r,
          ∃ i : Fin (σ.arity r), a i = x := by
  simp [prefixDataDomain]

@[simp] theorem mem_prefixActiveDomain {σ : Vocabulary} (M : EventSequence σ)
    (t : ℝ) (ht : t ∈ M.times) (x : ℝ) :
    x ∈ prefixActiveDomain M t ht ↔
      x ∈ (restrictPrefix M t ht).times ∨ x ∈ prefixDataDomain M t ht := by
  simp [prefixActiveDomain, prefixDataDomain]

/-! ## Empty snapshots and zero-ary relations -/

/-- A zero-ary tuple contains no data values.  Its relational fact is
still stored in the snapshot, but it contributes nothing to `A_M`. -/
theorem tupleValues_eq_empty_of_arity_zero {σ : Vocabulary} {r : σ.Rel}
    (h : σ.arity r = 0) (a : Fin (σ.arity r) → ℝ) :
    tupleValues r a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [mem_tupleValues] at hx
  rcases hx with ⟨i, hi⟩
  have hi0 : i.val < 0 := by
    simpa [h] using i.isLt
  omega

/-- An empty snapshot contributes no data values. -/
theorem snapshotData_eq_empty_of_all_empty {σ : Vocabulary}
    (M : EventSequence σ) (t : ℝ)
    (h : ∀ r : σ.Rel, M.snapshot t r = ∅) :
    snapshotData M t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [mem_snapshotData M t x] at hx
  rcases hx with ⟨r, a, ha, i, hi⟩
  rw [h r] at ha
  simp at ha

/-- If every relation in a snapshot is zero-ary, the snapshot contributes
no data values. -/
theorem snapshotData_eq_empty_of_zero_arity {σ : Vocabulary}
    (M : EventSequence σ) (t : ℝ)
    (h : ∀ r : σ.Rel, σ.arity r = 0) :
    snapshotData M t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [mem_snapshotData M t x] at hx
  rcases hx with ⟨r, a, ha, i, hi⟩
  have hz : tupleValues r a = ∅ :=
    tupleValues_eq_empty_of_arity_zero (h r) a
  have hx' : x ∈ tupleValues r a :=
    (mem_tupleValues (r := r) (a := a) (x := x)).mpr ⟨i, hi⟩
  rw [hz] at hx'
  simp at hx'

/-- If all snapshots in the trace are empty, then `A_M` is empty. -/
theorem dataDomain_eq_empty_of_no_entries {σ : Vocabulary}
    (M : EventSequence σ)
    (h : ∀ t ∈ M.times, ∀ r : σ.Rel, M.snapshot t r = ∅) :
    dataDomain M = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [mem_dataDomain M x] at hx
  rcases hx with ⟨t, ht, r, a, ha, i, hi⟩
  rw [h t ht r] at ha
  simp at ha

theorem activeDomain_eq_times_of_dataDomain_empty {σ : Vocabulary}
    (M : EventSequence σ) (h : dataDomain M = ∅) :
    activeDomain M = M.times := by
  simp [activeDomain, h]

namespace EventSequence

abbrev dataDomain {σ : Vocabulary} (M : EventSequence σ) := RV.dataDomain M
abbrev activeDomain {σ : Vocabulary} (M : EventSequence σ) := RV.activeDomain M

end EventSequence

end RV

namespace RV

/-! ## Bridge lemmas for flattened relations -/

@[simp] theorem flattenTuple_zero {n : Nat} (t : ℝ) (a : Fin n → ℝ) :
    flattenTuple (n := n) t a (0 : Fin (n + 1)) = t := by
  simp [flattenTuple]

@[simp] theorem flattenTuple_succ {n : Nat} (t : ℝ) (a : Fin n → ℝ)
    (i : Fin n) :
    flattenTuple (n := n) t a i.succ = a i := by
  simp [flattenTuple]

theorem flattenTuple_inj {n : Nat} {t u : ℝ} {a b : Fin n → ℝ}
    (h : flattenTuple (n := n) t a = flattenTuple (n := n) u b) :
    t = u ∧ a = b := by
  constructor
  · have h0 := congrFun h (0 : Fin (n + 1))
    simpa using h0
  · funext i
    have hi := congrFun h i.succ
    simpa using hi

theorem flattenTuple_self_tail {n : Nat} (f : Fin (n + 1) → ℝ) :
    flattenTuple (n := n) (f (0 : Fin (n + 1)))
      (fun i : Fin n => f i.succ) = f := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [flattenTuple]
  · intro j
    simp [flattenTuple]

/-- The pointwise inverse to flattening: every flattened tuple is the
flattening of its timestamp coordinate and its remaining coordinates. -/
theorem mem_flattenedRelation_iff_holds {σ : Vocabulary}
    (M : EventSequence σ) (r : σ.Rel)
    (args : Fin (σ.arity r + 1) → ℝ) :
    args ∈ flattenedRelation M r ↔
      Holds M (args (0 : Fin (σ.arity r + 1))) r
        (fun i : Fin (σ.arity r) => args i.succ) := by
  rw [mem_flattenedRelation]
  constructor
  · rintro ⟨t, ht, a, ha, hEq⟩
    have h0 : args (0 : Fin (σ.arity r + 1)) = t := by
      rw [← hEq]
      simp
    have htail : (fun i : Fin (σ.arity r) => args i.succ) = a := by
      funext i
      rw [← hEq]
      simp
    rw [h0, htail]
    exact (holds_iff M t r a).mpr ⟨ht, ha⟩
  · intro h
    refine ⟨args (0 : Fin (σ.arity r + 1)), h.1,
      (fun i : Fin (σ.arity r) => args i.succ), h.2, ?_⟩
    exact flattenTuple_self_tail args

/-- Bridge between flattened relational satisfaction and snapshot
satisfaction. -/
theorem flattenedHolds_flattenTuple_iff {σ : Vocabulary}
    (M : EventSequence σ) (t : ℝ) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) :
    flattenedHolds M r (flattenTuple (n := σ.arity r) t a) ↔
      Holds M t r a := by
  unfold flattenedHolds
  rw [mem_flattenedRelation_iff_holds]
  simp [flattenTuple_zero, flattenTuple_succ]

/-! ## Flattened active domain and its relation to `B_M` -/

/-- Values occurring in flattened relation entries, i.e. the active-domain
contribution of the flattened relations `R'`. -/
def flattenedValues {σ : Vocabulary} (M : EventSequence σ) : Finset ℝ :=
  (Finset.univ : Finset σ.Rel).biUnion (fun r =>
    (flattenedRelation M r).biUnion (fun args =>
      (Finset.univ : Finset (Fin (σ.arity r + 1))).image args))

@[simp] theorem mem_flattenedValues {σ : Vocabulary}
    (M : EventSequence σ) (x : ℝ) :
    x ∈ flattenedValues M ↔
      ∃ r : σ.Rel, ∃ args ∈ flattenedRelation M r,
        ∃ i : Fin (σ.arity r + 1), args i = x := by
  simp [flattenedValues]

/-- Every coordinate of a flattened relation entry belongs to `B_M`. -/
theorem flattenedEntry_mem_activeDomain {σ : Vocabulary}
    (M : EventSequence σ) (r : σ.Rel)
    {args : Fin (σ.arity r + 1) → ℝ}
    (hargs : args ∈ flattenedRelation M r)
    (i : Fin (σ.arity r + 1)) : args i ∈ activeDomain M := by
  rw [mem_flattenedRelation M r args] at hargs
  rcases hargs with ⟨t, ht, a, ha, hEq⟩
  rw [← hEq]
  refine Fin.cases ?_ ?_ i
  · simpa [flattenTuple_zero] using time_mem_activeDomain M ht
  · intro j
    have haj : a j ∈ dataDomain M := by
      rw [mem_dataDomain]
      exact ⟨t, ht, r, a, ha, j, rfl⟩
    simpa [flattenTuple_succ] using data_mem_activeDomain M haj

theorem flattenedRelation_all_values_mem_activeDomain {σ : Vocabulary}
    (M : EventSequence σ) (r : σ.Rel)
    {args : Fin (σ.arity r + 1) → ℝ}
    (hargs : args ∈ flattenedRelation M r) :
    ∀ i : Fin (σ.arity r + 1), args i ∈ activeDomain M :=
  fun i => flattenedEntry_mem_activeDomain M r hargs i

theorem flattenedValues_subset_activeDomain {σ : Vocabulary}
    (M : EventSequence σ) :
    flattenedValues M ⊆ activeDomain M := by
  intro x hx
  rw [mem_flattenedValues] at hx
  rcases hx with ⟨r, args, hargs, i, hi⟩
  rw [← hi]
  exact flattenedEntry_mem_activeDomain M r hargs i

theorem dataDomain_subset_flattenedValues {σ : Vocabulary}
    (M : EventSequence σ) :
    dataDomain M ⊆ flattenedValues M := by
  intro x hx
  rw [mem_dataDomain] at hx
  rcases hx with ⟨t, ht, r, a, ha, i, hi⟩
  rw [mem_flattenedValues]
  refine ⟨r, flattenTuple (n := σ.arity r) t a, ?_, i.succ, ?_⟩
  · rw [mem_flattenedRelation]
    exact ⟨t, ht, a, ha, rfl⟩
  · simp [flattenTuple_succ, hi]

/-- The flattened-relational values together with `Time` have exactly the
flattened active domain `B_M = D ∪ A_M`. -/
theorem activeDomain_eq_times_union_flattenedValues {σ : Vocabulary}
    (M : EventSequence σ) :
    activeDomain M = M.times ∪ flattenedValues M := by
  ext x
  rw [mem_activeDomain, Finset.mem_union]
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (dataDomain_subset_flattenedValues M hx)
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact (mem_activeDomain M x).mp (flattenedValues_subset_activeDomain M hx)

theorem flattenedActiveDomain_eq_activeDomain {σ : Vocabulary}
    (M : EventSequence σ) :
    M.times ∪ flattenedValues M = activeDomain M :=
  (activeDomain_eq_times_union_flattenedValues M).symm

/-- `Time` and `Data` jointly cover `B_M`. -/
theorem time_or_data_iff_mem_activeDomain {σ : Vocabulary}
    (M : EventSequence σ) (x : ℝ) :
    Time M x ∨ Data M x ↔ x ∈ activeDomain M := by
  simp [Time, Data, activeDomain, Finset.mem_union]

theorem time_or_data_of_mem_activeDomain {σ : Vocabulary}
    (M : EventSequence σ) {x : ℝ} (hx : x ∈ activeDomain M) :
    Time M x ∨ Data M x :=
  (time_or_data_iff_mem_activeDomain M x).mpr hx

theorem mem_activeDomain_of_time_or_data {σ : Vocabulary}
    (M : EventSequence σ) {x : ℝ} (hx : Time M x ∨ Data M x) :
    x ∈ activeDomain M :=
  (time_or_data_iff_mem_activeDomain M x).mp hx

/-! ## Prefix restriction: monotonicity and no future leakage -/

theorem mem_restrictPrefix_times_iff {σ : Vocabulary}
    (M : EventSequence σ) (t : ℝ) (ht : t ∈ M.times) (u : ℝ) :
    u ∈ (restrictPrefix M t ht).times ↔ u ∈ M.times ∧ u ≤ t := by
  change u ∈ M.times.filter (fun v => v ≤ t) ↔ u ∈ M.times ∧ u ≤ t
  rw [Finset.mem_filter]

theorem restrictPrefix_times_mono {σ : Vocabulary}
    (M : EventSequence σ) (s t : ℝ)
    (hs : s ∈ M.times) (ht : t ∈ M.times) (hst : s ≤ t) :
    (restrictPrefix M s hs).times ⊆ (restrictPrefix M t ht).times := by
  intro u hu
  rw [mem_restrictPrefix_times_iff M s hs u] at hu
  rw [mem_restrictPrefix_times_iff M t ht u]
  exact ⟨hu.1, le_trans hu.2 hst⟩

/-- No prefix data value comes from a timestamp later than the prefix end. -/
theorem prefixDataDomain_no_future_entries {σ : Vocabulary}
    (M : EventSequence σ) (t : ℝ) (ht : t ∈ M.times) {x : ℝ}
    (hx : x ∈ prefixDataDomain M t ht) :
    ∃ u ∈ M.times, u ≤ t ∧ ∃ r : σ.Rel,
      ∃ a ∈ M.snapshot u r, ∃ i : Fin (σ.arity r), a i = x := by
  rw [mem_prefixDataDomain M t ht x] at hx
  rcases hx with ⟨u, hu, r, a, ha, i, hi⟩
  have hu' : u ∈ M.times ∧ u ≤ t :=
    (mem_restrictPrefix_times_iff M t ht u).mp hu
  have ha' : a ∈ M.snapshot u r := by
    simpa [restrictPrefix] using ha
  exact ⟨u, hu'.1, hu'.2, r, a, ha', i, hi⟩

/-- Prefix data domains are monotone in the prefix timestamp. -/
theorem prefixDataDomain_mono {σ : Vocabulary}
    (M : EventSequence σ) (s t : ℝ)
    (hs : s ∈ M.times) (ht : t ∈ M.times) (hst : s ≤ t) :
    prefixDataDomain M s hs ⊆ prefixDataDomain M t ht := by
  intro x hx
  rw [mem_prefixDataDomain M s hs x] at hx
  rw [mem_prefixDataDomain M t ht x]
  rcases hx with ⟨u, hu, r, a, ha, i, hi⟩
  have hu' : u ∈ M.times ∧ u ≤ s :=
    (mem_restrictPrefix_times_iff M s hs u).mp hu
  have hu_t : u ∈ (restrictPrefix M t ht).times :=
    (mem_restrictPrefix_times_iff M t ht u).mpr
      ⟨hu'.1, le_trans hu'.2 hst⟩
  have ha_t : a ∈ (restrictPrefix M t ht).snapshot u r := by
    simpa [restrictPrefix] using ha
  exact ⟨u, hu_t, r, a, ha_t, i, hi⟩

/-- Prefix data is trace data, hence cannot leak data from outside the
original trace domain. -/
theorem prefixDataDomain_subset_dataDomain {σ : Vocabulary}
    (M : EventSequence σ) (t : ℝ) (ht : t ∈ M.times) :
    prefixDataDomain M t ht ⊆ dataDomain M := by
  intro x hx
  rcases prefixDataDomain_no_future_entries M t ht hx with
    ⟨u, hu, hle, r, a, ha, i, hi⟩
  rw [mem_dataDomain]
  exact ⟨u, hu, r, a, ha, i, hi⟩

end RV
