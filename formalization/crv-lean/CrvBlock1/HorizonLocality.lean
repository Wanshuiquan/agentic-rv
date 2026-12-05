module

public import CrvBase

@[expose] public section

namespace CRV

open RV

/-! Computable temporal horizons.  `none` denotes an unbounded side. -/
abbrev Horizon := Option ℚ

def Horizon.add : Horizon → Horizon → Horizon
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

def Horizon.max : Horizon → Horizon → Horizon
  | none, _ => none
  | _, none => none
  | some a, some b => some (Max.max a b)

def upperSpan (I : RV.Interval) : Horizon :=
  match I.right with
  | .infinite => none
  | .finite b => some b

def unbindVars {V : Type} (s : Finset (Option V)) [DecidableEq V] : Finset V :=
  s.filterMap (fun o => match o with | none => none | some v => some v) (by
    intro a a' b ha ha'
    cases a <;> cases a' <;> simp_all)

private theorem mem_unbindVars {V : Type} [DecidableEq V] {s : Finset (Option V)}
    {x : V} : x ∈ unbindVars s ↔ some x ∈ s := by
  simp only [unbindVars, Finset.mem_filterMap]
  constructor
  · rintro ⟨y, hy, he⟩
    cases y with
    | none => contradiction
    | some y => injection he with he; simpa [he] using hy
  · intro hx
    exact ⟨some x, hx, rfl⟩

def guaranteedBoundVars {σ : Vocabulary} {V : Type} [DecidableEq V] :
    CoreFormula σ V → Finset V
  | .atom _ => ∅
  | .rel _ xs => Finset.univ.image xs
  | .tp _ => ∅
  | .neg _ => ∅
  | .conj p q => guaranteedBoundVars p ∪ guaranteedBoundVars q
  | .disj p q => guaranteedBoundVars p ∩ guaranteedBoundVars q
  | .prev _ p => guaranteedBoundVars p
  | .once _ p => guaranteedBoundVars p
  | .since _ _ q => guaranteedBoundVars q
  | .next _ p => guaranteedBoundVars p
  | .eventually _ p => guaranteedBoundVars p
  | .until _ _ q => guaranteedBoundVars q
  | .exAdom p => unbindVars (guaranteedBoundVars p)
  | .exR p => unbindVars (guaranteedBoundVars p)

def EventGuardedAdom {σ : Vocabulary} {V : Type} [DecidableEq V] : CoreFormula σ V → Prop
  | .atom _ | .rel _ _ | .tp _ => True
  | .neg p => EventGuardedAdom p
  | .conj p q | .disj p q => EventGuardedAdom p ∧ EventGuardedAdom q
  | .prev _ p | .once _ p | .next _ p | .eventually _ p => EventGuardedAdom p
  | .since _ p q | .until _ p q => EventGuardedAdom p ∧ EventGuardedAdom q
  | .exR p => EventGuardedAdom p
  | .exAdom p => EventGuardedAdom p ∧ (none ∈ guaranteedBoundVars p)

def horizon : {σ : Vocabulary} → {V : Type} → CoreFormula σ V → Horizon × Horizon
  | _, _, .atom _ => (some 0, some 0)
  | _, _, .rel _ _ => (some 0, some 0)
  | _, _, .tp _ => (some 0, some 0)
  | _, _, .neg p => horizon p
  | _, _, .conj p q =>
      let a := horizon p; let b := horizon q
      (Horizon.max a.1 b.1, Horizon.max a.2 b.2)
  | _, _, .disj p q =>
      let a := horizon p; let b := horizon q
      (Horizon.max a.1 b.1, Horizon.max a.2 b.2)
  | _, _, .prev I p =>
      let h := horizon p; (Horizon.add (upperSpan I) h.1, h.2)
  | _, _, .once I p =>
      let h := horizon p; (Horizon.add (upperSpan I) h.1, h.2)
  | _, _, .since I p q =>
      let a := horizon p; let b := horizon q
      (Horizon.add (upperSpan I) (Horizon.max a.1 b.1), Horizon.max a.2 b.2)
  | _, _, .next I p =>
      let h := horizon p; (h.1, Horizon.add (upperSpan I) h.2)
  | _, _, .eventually I p =>
      let h := horizon p; (h.1, Horizon.add (upperSpan I) h.2)
  | _, _, .until I p q =>
      let a := horizon p; let b := horizon q
      (Horizon.max a.1 b.1, Horizon.add (upperSpan I) (Horizon.max a.2 b.2))
  | _, _, .exAdom p => horizon p
  | _, _, .exR p => horizon p

/-! A genuine contiguous reindexing primitive.  The horizon-specific chooser
is kept separate so all index arithmetic is explicit and reusable by the
semantic restriction proof. -/
def sliceTraceRange {σ : Vocabulary} (τ : IndexedTrace σ)
    (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < τ.len) : IndexedTrace σ where
  len := hi - lo + 1
  nonempty := by omega
  baseIdx := τ.baseIdx + lo
  ts := fun j : Fin (hi - lo + 1) => τ.ts ⟨lo + j.val, by omega⟩
  mono := by
    intro a b hab
    apply τ.mono
    exact Nat.add_le_add_left hab lo
  snapshot := fun (j : Fin (hi - lo + 1)) (r : σ.Rel) =>
    τ.snapshot ⟨lo + j.val, by omega⟩ r

def windowSet {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) : Finset (Fin τ.len) :=
  Finset.univ.filter (fun j =>
    (τ.ts i - dm ≤ τ.ts j) ∧ (τ.ts j ≤ τ.ts i + dp))

theorem mem_windowSet_self {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    {dm dp : ℚ} (hdm : 0 ≤ dm) (hdp : 0 ≤ dp) :
    i ∈ windowSet τ i dm dp := by
  simp [windowSet]
  constructor <;> linarith

def windowLo {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hne : (windowSet τ i dm dp).Nonempty) : Nat :=
  ((windowSet τ i dm dp).min' hne).val

def windowHi {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hne : (windowSet τ i dm dp).Nonempty) : Nat :=
  ((windowSet τ i dm dp).max' hne).val

theorem windowLo_le_windowHi {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hne : (windowSet τ i dm dp).Nonempty) :
    windowLo τ i dm dp hne ≤ windowHi τ i dm dp hne := by
  unfold windowLo windowHi
  exact Finset.min'_le_max' _ hne

theorem windowHi_lt_len {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hne : (windowSet τ i dm dp).Nonempty) :
    windowHi τ i dm dp hne < τ.len := by
  unfold windowHi
  exact (Finset.max' _ hne).isLt

def windowTrace {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hne : (windowSet τ i dm dp).Nonempty) : IndexedTrace σ :=
  sliceTraceRange τ (windowLo τ i dm dp hne) (windowHi τ i dm dp hne)
    (windowLo_le_windowHi τ i dm dp hne) (windowHi_lt_len τ i dm dp hne)

theorem mem_window_interval {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hne : (windowSet τ i dm dp).Nonempty)
    {j : Fin τ.len} (hj : j ∈ windowSet τ i dm dp) :
    windowLo τ i dm dp hne ≤ j.val ∧ j.val ≤ windowHi τ i dm dp hne := by
  constructor
  · exact Finset.min'_le _ _ hj
  · exact Finset.le_max' _ _ hj

/-- The selected endpoints delimit precisely the set satisfying the two timestamp bounds. -/
theorem mem_windowSet_iff_interval {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hne : (windowSet τ i dm dp).Nonempty) (j : Fin τ.len) :
    j ∈ windowSet τ i dm dp ↔ windowLo τ i dm dp hne ≤ j.val ∧
      j.val ≤ windowHi τ i dm dp hne := by
  refine ⟨mem_window_interval τ i dm dp hne, ?_⟩
  rintro ⟨hl, hh⟩
  have hlo := Finset.min'_mem (windowSet τ i dm dp) hne
  have hhi := Finset.max'_mem (windowSet τ i dm dp) hne
  simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hlo hhi ⊢
  exact ⟨hlo.1.trans (τ.mono hl), (τ.mono hh).trans hhi.2⟩

theorem rel_witness {σ : Vocabulary} {V : Type} [DecidableEq V]
    (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ)
    (r : σ.Rel) (xs : Fin (σ.arity r) → V)
    (hs : CoreFormula.sat τ i ν (.rel r xs)) (x : V)
    (hx : ∃ k, xs k = x) :
    ν x ∈ τ.snapshotData i := by
  rw [IndexedTrace.mem_snapshotData]
  refine ⟨r, fun k => ν (xs k), ?_, ?_⟩
  · simpa [CoreFormula.sat, IndexedTrace.Holds] using hs
  · obtain ⟨k, rfl⟩ := hx
    exact ⟨k, rfl⟩

end CRV

namespace CRV

open RV

/-- An inclusion of a contiguous copy of `υ` in `τ`, preserving global indices. -/
structure TraceRestriction {σ : Vocabulary} (τ υ : IndexedTrace σ) where
  offset : Nat
  index : Fin υ.len → Fin τ.len
  index_val : ∀ j, (index j).val = offset + j.val
  ts_eq : ∀ j, υ.ts j = τ.ts (index j)
  snapshot_eq : ∀ j, υ.snapshot j = τ.snapshot (index j)
  base_eq : υ.baseIdx = τ.baseIdx + offset

namespace CoreFormula

/-- Every temporal position examined by the formula lies in `inside`. -/
def Covered {σ : Vocabulary} (τ : IndexedTrace σ) (inside : Fin τ.len → Prop) :
    {V : Type} → CoreFormula σ V → Fin τ.len → Prop
  | _, .atom _, _ | _, .rel _ _, _ | _, .tp _, _ => True
  | _, .neg p, i => Covered τ inside p i
  | _, .conj p q, i | _, .disj p q, i => Covered τ inside p i ∧ Covered τ inside q i
  | _, .exR p, i | _, .exAdom p, i => Covered τ inside p i
  | _, .prev I p, i => ∀ j : Fin τ.len, j.val + 1 = i.val →
      I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) → inside j ∧ Covered τ inside p j
  | _, .once I p, i => ∀ j : Fin τ.len, j ≤ i →
      I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) → inside j ∧ Covered τ inside p j
  | _, .since I p q, i => ∀ j : Fin τ.len, j ≤ i →
      I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) →
      (inside j ∧ Covered τ inside q j) ∧
      ∀ k : Fin τ.len, j < k → k ≤ i → inside k ∧ Covered τ inside p k
  | _, .next I p, i => ∀ j : Fin τ.len, i.val + 1 = j.val →
      I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) → inside j ∧ Covered τ inside p j
  | _, .eventually I p, i => ∀ j : Fin τ.len, i ≤ j →
      I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) → inside j ∧ Covered τ inside p j
  | _, .until I p q, i => ∀ j : Fin τ.len, i ≤ j →
      I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) →
      (inside j ∧ Covered τ inside q j) ∧
      ∀ k : Fin τ.len, i ≤ k → k < j → inside k ∧ Covered τ inside p k

/-- Interpret the existential binders over the real domain. -/
def eraseAdom {σ : Vocabulary} : {V : Type} → CoreFormula σ V → CoreFormula σ V
  | _, .atom a => .atom a
  | _, .rel r xs => .rel r xs
  | _, .tp x => .tp x
  | _, .neg p => .neg (eraseAdom p)
  | _, .conj p q => .conj (eraseAdom p) (eraseAdom q)
  | _, .disj p q => .disj (eraseAdom p) (eraseAdom q)
  | _, .prev I p => .prev I (eraseAdom p)
  | _, .once I p => .once I (eraseAdom p)
  | _, .since I p q => .since I (eraseAdom p) (eraseAdom q)
  | _, .next I p => .next I (eraseAdom p)
  | _, .eventually I p => .eventually I (eraseAdom p)
  | _, .until I p q => .until I (eraseAdom p) (eraseAdom q)
  | _, .exAdom p | _, .exR p => .exR (eraseAdom p)

private theorem sat_prev_step {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (I : Interval) (p : CoreFormula σ V) :
    sat τ i ν (.prev I p) ↔ ∃ j : Fin τ.len, j.val + 1 = i.val ∧
      I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ sat τ j ν p := by
  simp only [sat]
  constructor
  · rintro ⟨hi, hI, hp⟩
    exact ⟨⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, by dsimp; omega, hI, hp⟩
  · rintro ⟨j, hj, hI, hp⟩
    have he : j = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
      apply Fin.ext
      dsimp
      omega
    subst j
    exact ⟨by omega, hI, hp⟩

private theorem sat_next_step {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (I : Interval) (p : CoreFormula σ V) :
    sat τ i ν (.next I p) ↔ ∃ j : Fin τ.len, i.val + 1 = j.val ∧
      I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ sat τ j ν p := by
  simp only [sat]
  constructor
  · rintro ⟨hi, hI, hp⟩
    exact ⟨⟨i.val + 1, hi⟩, rfl, hI, hp⟩
  · rintro ⟨j, hj, hI, hp⟩
    have hi : i.val + 1 < τ.len := hj ▸ j.isLt
    have he : j = ⟨i.val + 1, hi⟩ := Fin.ext hj.symm
    subst j
    exact ⟨hi, hI, hp⟩

end CoreFormula

namespace TraceRestriction

open CoreFormula

variable {σ : Vocabulary} {τ υ : IndexedTrace σ} (R : TraceRestriction τ υ)

private theorem index_le (i j : Fin υ.len) : R.index i ≤ R.index j ↔ i ≤ j := by
  change (R.index i).val ≤ (R.index j).val ↔ i.val ≤ j.val
  rw [R.index_val, R.index_val]
  omega

private theorem index_lt (i j : Fin υ.len) : R.index i < R.index j ↔ i < j := by
  change (R.index i).val < (R.index j).val ↔ i.val < j.val
  rw [R.index_val, R.index_val]
  omega

private theorem index_adjacent (i j : Fin υ.len) :
    (R.index i).val + 1 = (R.index j).val ↔ i.val + 1 = j.val := by
  rw [R.index_val, R.index_val]
  omega

private theorem transferExists {P A : Fin τ.len → Prop} {Q B : Fin υ.len → Prop}
    (hcover : ∀ j, P j → j ∈ Set.range R.index)
    (hwindow : ∀ j, Q j ↔ P (R.index j))
    (hbody : ∀ j, P (R.index j) → (A (R.index j) ↔ B j)) :
    (∃ j, P j ∧ A j) ↔ ∃ j, Q j ∧ B j := by
  constructor
  · rintro ⟨j, hj, ha⟩
    obtain ⟨k, rfl⟩ := hcover j hj
    exact ⟨k, (hwindow k).mpr hj, (hbody k hj).mp ha⟩
  · rintro ⟨k, hk, hb⟩
    have hj := (hwindow k).mp hk
    exact ⟨R.index k, hj, (hbody k hj).mpr hb⟩

private theorem transferForall {P A : Fin τ.len → Prop} {Q B : Fin υ.len → Prop}
    (hcover : ∀ j, P j → j ∈ Set.range R.index)
    (hwindow : ∀ j, Q j ↔ P (R.index j))
    (hbody : ∀ j, P (R.index j) → (A (R.index j) ↔ B j)) :
    (∀ j, P j → A j) ↔ ∀ j, Q j → B j := by
  constructor
  · intro h k hk
    have hj := (hwindow k).mp hk
    exact (hbody k hj).mp (h (R.index k) hj)
  · intro h j hj
    obtain ⟨k, rfl⟩ := hcover j hj
    exact (hbody k hj).mpr (h k ((hwindow k).mpr hj))

/-- Temporal evaluation of the real-domain formula is invariant under a covering restriction. -/
theorem sat_eraseAdom_iff {V : Type} (p : CoreFormula σ V) (i : Fin υ.len) (ν : V → ℝ)
    (h : Covered τ (fun j => j ∈ Set.range R.index) p (R.index i)) :
    sat τ (R.index i) ν (eraseAdom p) ↔ sat υ i ν (eraseAdom p) := by
  induction p generalizing i with
  | atom a => rfl
  | rel r xs => simp only [eraseAdom, sat, IndexedTrace.Holds, R.snapshot_eq]
  | tp x => simp only [eraseAdom, sat, R.base_eq, R.index_val, Nat.add_assoc]
  | neg p ih => exact not_congr (ih i ν h)
  | conj p q ihp ihq => exact and_congr (ihp i ν h.1) (ihq i ν h.2)
  | disj p q ihp ihq => exact or_congr (ihp i ν h.1) (ihq i ν h.2)
  | exAdom p ih | exR p ih =>
    exact exists_congr fun a => ih i (extend ν a) h
  | prev I p ih =>
    simp only [eraseAdom, sat_prev_step, ← and_assoc]
    apply R.transferExists
    · intro j hj
      exact (h j hj.1 hj.2).1
    · intro j
      simp only [R.ts_eq, R.index_adjacent]
    · intro j hj
      exact ih j ν (h (R.index j) hj.1 hj.2).2
  | once I p ih =>
    simp only [eraseAdom, sat, ← and_assoc]
    apply R.transferExists
    · intro j hj
      exact (h j hj.1 hj.2).1
    · intro j
      simp only [R.ts_eq, R.index_le]
    · intro j hj
      exact ih j ν (h (R.index j) hj.1 hj.2).2
  | next I p ih =>
    simp only [eraseAdom, sat_next_step, ← and_assoc]
    apply R.transferExists
    · intro j hj
      exact (h j hj.1 hj.2).1
    · intro j
      simp only [R.ts_eq, R.index_adjacent]
    · intro j hj
      exact ih j ν (h (R.index j) hj.1 hj.2).2
  | eventually I p ih =>
    simp only [eraseAdom, sat, ← and_assoc]
    apply R.transferExists
    · intro j hj
      exact (h j hj.1 hj.2).1
    · intro j
      simp only [R.ts_eq, R.index_le]
    · intro j hj
      exact ih j ν (h (R.index j) hj.1 hj.2).2
  | since I p q ihp ihq =>
    simp only [eraseAdom, sat, ← and_assoc]
    apply R.transferExists
    · intro j hj
      exact (h j hj.1.1 hj.1.2).1.1
    · intro j
      simp only [R.ts_eq, R.index_le]
      exact and_congr_right (fun hj =>
        (ihq j ν (h (R.index j) ((R.index_le j i).mpr hj.1) hj.2).1.2).symm)
    · intro j hj
      have hc := (h (R.index j) hj.1.1 hj.1.2).2
      simp only [← and_imp]
      apply R.transferForall
      · intro k hk
        exact (hc k hk.1 hk.2).1
      · intro k
        simp only [R.index_le, R.index_lt]
      · intro k hk
        exact ihp k ν (hc (R.index k) hk.1 hk.2).2
  | «until» I p q ihp ihq =>
    simp only [eraseAdom, sat, ← and_assoc]
    apply R.transferExists
    · intro j hj
      exact (h j hj.1.1 hj.1.2).1.1
    · intro j
      simp only [R.ts_eq, R.index_le]
      exact and_congr_right (fun hj =>
        (ihq j ν (h (R.index j) ((R.index_le i j).mpr hj.1) hj.2).1.2).symm)
    · intro j hj
      have hc := (h (R.index j) hj.1.1 hj.1.2).2
      simp only [← and_imp]
      apply R.transferForall
      · intro k hk
        exact (hc k hk.1 hk.2).1
      · intro k
        simp only [R.index_le, R.index_lt]
      · intro k hk
        exact ihp k ν (hc (R.index k) hk.1 hk.2).2

end TraceRestriction
end CRV

namespace CRV

open RV CoreFormula

/-- `none` is an unbounded side. Distances can be negative, since the two
sides of a window are checked separately. -/
def Horizon.Allows (h : Horizon) (d : ℝ) : Prop :=
  match h with
  | none => True
  | some q => d ≤ (q : ℝ)

private theorem allows_mono {h : Horizon} {a b : ℝ} (hab : a ≤ b) (hb : h.Allows b) :
    h.Allows a := by
  cases h with
  | none => trivial
  | some q => exact le_trans hab hb

private theorem allows_add {a b : Horizon} {s t : ℝ} (ha : a.Allows s) (hb : b.Allows t) :
    (a.add b).Allows (s + t) := by
  cases a <;> cases b <;> simp [Horizon.add, Horizon.Allows] at *
  linarith

private theorem allows_max_left {a b : Horizon} {d : ℝ} (h : a.Allows d) :
    (a.max b).Allows d := by
  cases a <;> cases b <;> simp only [Horizon.max, Horizon.Allows] at *
  exact h.trans (Rat.cast_le.mpr (le_max_left _ _))

private theorem allows_max_right {a b : Horizon} {d : ℝ} (h : b.Allows d) :
    (a.max b).Allows d := by
  cases a <;> cases b <;> simp only [Horizon.max, Horizon.Allows] at *
  exact h.trans (Rat.cast_le.mpr (le_max_right _ _))

private theorem allows_of_contains (I : Interval) {d : ℝ} (h : I.Contains d) :
    (upperSpan I).Allows d := by
  have hu := ((CRV.contains_iff_lowerOk_and_upperOk I d).mp h).2
  cases hr : I.right with
  | infinite => simp [upperSpan, hr, Horizon.Allows]
  | finite b =>
    simp only [upperSpan, hr, Horizon.Allows]
    cases ho : I.rightOpen with
    | closed => simpa [CRV.Interval.upperOk, hr, ho] using hu
    | «open» => exact le_of_lt (by simpa [CRV.Interval.upperOk, hr, ho] using hu)

private theorem allows_span_zero (I : Interval) (wf : I.WellFormed) :
    (upperSpan I).Allows 0 := by
  obtain ⟨d, hd⟩ := wf.2
  exact allows_mono (I.nonnegative_of_contains_of_wellFormed wf hd) (allows_of_contains I hd)

private theorem horizon_allows_zero {σ : Vocabulary} {V : Type} (p : CoreFormula σ V)
    (wf : p.AllWellFormed) : (horizon p).1.Allows 0 ∧ (horizon p).2.Allows 0 := by
  induction p with
  | atom a | rel r xs | tp x => simp [horizon, Horizon.Allows]
  | neg p ih | exR p ih | exAdom p ih => simpa only [horizon] using ih wf
  | conj p q ihp ihq | disj p q ihp ihq =>
    simp only [horizon]
    exact ⟨allows_max_left (ihp wf.1).1, allows_max_left (ihp wf.1).2⟩
  | prev I p ih | once I p ih =>
    simp only [horizon]
    have hp := ih wf.2
    exact ⟨by simpa using allows_add (allows_span_zero I wf.1) hp.1, hp.2⟩
  | since I p q ihp ihq =>
    simp only [horizon]
    have hp := ihp wf.2.1
    refine ⟨?_, allows_max_left hp.2⟩
    simpa using allows_add (allows_span_zero I wf.1)
      (allows_max_left (b := (horizon q).1) hp.1)
  | next I p ih | eventually I p ih =>
    simp only [horizon]
    have hp := ih wf.2
    exact ⟨hp.1, by simpa using allows_add (allows_span_zero I wf.1) hp.2⟩
  | «until» I p q ihp ihq =>
    simp only [horizon]
    have hp := ihp wf.2.1
    refine ⟨allows_max_left hp.1, ?_⟩
    simpa using allows_add (allows_span_zero I wf.1)
      (allows_max_left (b := (horizon q).2) hp.2)

/-- The window, including all positions tied with either endpoint. -/
def WithinHorizon {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (h : Horizon × Horizon) (j : Fin τ.len) : Prop :=
  h.1.Allows ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧
  h.2.Allows ((τ.ts j : ℝ) - (τ.ts i : ℝ))

private theorem self_within {σ : Vocabulary} {V : Type} {τ : IndexedTrace σ}
    {p : CoreFormula σ V} (wf : p.AllWellFormed) (i : Fin τ.len) :
    WithinHorizon τ i (horizon p) i := by
  simpa only [WithinHorizon, sub_self] using horizon_allows_zero p wf

/-- Finite horizon components of a well-formed formula are nonnegative. -/
theorem finite_horizon_nonnegative {σ : Vocabulary} {V : Type} (φ : CoreFormula σ V)
    (wf : φ.AllWellFormed) {dm dp : ℚ} (hh : horizon φ = (some dm, some dp)) :
    0 ≤ dm ∧ 0 ≤ dp := by
  have hz := horizon_allows_zero φ wf
  rw [hh] at hz
  have hl : (0 : ℝ) ≤ (dm : ℝ) := hz.1
  have hr : (0 : ℝ) ≤ (dp : ℝ) := hz.2
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

private theorem within_max_left {σ : Vocabulary} {τ : IndexedTrace σ} {i j : Fin τ.len}
    {a b : Horizon × Horizon} (h : WithinHorizon τ i a j) :
    WithinHorizon τ i (a.1.max b.1, a.2.max b.2) j :=
  ⟨allows_max_left h.1, allows_max_left h.2⟩

private theorem within_max_right {σ : Vocabulary} {τ : IndexedTrace σ} {i j : Fin τ.len}
    {a b : Horizon × Horizon} (h : WithinHorizon τ i b j) :
    WithinHorizon τ i (a.1.max b.1, a.2.max b.2) j :=
  ⟨allows_max_right h.1, allows_max_right h.2⟩

private theorem monotone_ts_real {σ : Vocabulary} (τ : IndexedTrace σ) :
    Monotone (fun i => (τ.ts i : ℝ)) := by
  intro i j hij
  change (τ.ts i : ℝ) ≤ (τ.ts j : ℝ)
  exact_mod_cast τ.mono hij

private theorem within_after_past_step {σ : Vocabulary} {τ : IndexedTrace σ}
    {i j k : Fin τ.len} {span : Horizon} {h : Horizon × Horizon} (hji : j ≤ i)
    (hs : span.Allows ((τ.ts i : ℝ) - (τ.ts j : ℝ))) (hk : WithinHorizon τ j h k) :
    WithinHorizon τ i (span.add h.1, h.2) k := by
  have ht : (τ.ts j : ℝ) ≤ (τ.ts i : ℝ) := monotone_ts_real τ hji
  refine ⟨?_, allows_mono (by linarith) hk.2⟩
  simpa only [sub_add_sub_cancel] using allows_add hs hk.1

private theorem within_after_future_step {σ : Vocabulary} {τ : IndexedTrace σ}
    {i j k : Fin τ.len} {span : Horizon} {h : Horizon × Horizon} (hij : i ≤ j)
    (hs : span.Allows ((τ.ts j : ℝ) - (τ.ts i : ℝ))) (hk : WithinHorizon τ j h k) :
    WithinHorizon τ i (h.1, span.add h.2) k := by
  have ht : (τ.ts i : ℝ) ≤ (τ.ts j : ℝ) := monotone_ts_real τ hij
  refine ⟨allows_mono (by linarith) hk.1, ?_⟩
  rw [← sub_add_sub_cancel (τ.ts k : ℝ) (τ.ts j : ℝ) (τ.ts i : ℝ), add_comm]
  exact allows_add hs hk.2

/-- Keeping the entire horizon suffices to cover all temporal descendants. -/
theorem covered_of_horizon {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (keep : Fin τ.len → Prop) (φ : CoreFormula σ V) (wf : φ.AllWellFormed)
    (i : Fin τ.len) (hkeep : ∀ j, WithinHorizon τ i (horizon φ) j → keep j) :
    Covered τ keep φ i := by
  induction φ generalizing i with
  | atom x | rel r xs | tp x => trivial
  | neg p ih | exR p ih | exAdom p ih => exact ih wf i (by simpa only [horizon] using hkeep)
  | conj p q ihp ihq | disj p q ihp ihq =>
    simp only [horizon] at hkeep
    exact ⟨ihp wf.1 i (fun j hj => hkeep j (within_max_left hj)),
      ihq wf.2 i (fun j hj => hkeep j (within_max_right hj))⟩
  | prev I p ih =>
    simp only [horizon] at hkeep
    intro j hj hI
    have hji : j ≤ i := by change j.val ≤ i.val; omega
    have sub j' (h' : WithinHorizon τ j (horizon p) j') : keep j' :=
      hkeep j' (within_after_past_step hji (allows_of_contains I hI) h')
    exact ⟨sub j (self_within wf.2 j), ih wf.2 j sub⟩
  | once I p ih =>
    simp only [horizon] at hkeep
    intro j hj hI
    have sub j' (h' : WithinHorizon τ j (horizon p) j') : keep j' :=
      hkeep j' (within_after_past_step hj (allows_of_contains I hI) h')
    exact ⟨sub j (self_within wf.2 j), ih wf.2 j sub⟩
  | since I p q ihp ihq =>
    simp only [horizon] at hkeep
    intro j hji hI
    have hb := allows_of_contains I hI
    have subq j' (h' : WithinHorizon τ j (horizon q) j') : keep j' :=
      hkeep j' (within_after_past_step hji hb (within_max_right h'))
    refine ⟨⟨subq j (self_within wf.2.2 j), ihq wf.2.2 j subq⟩, ?_⟩
    intro k hjk hki
    have hk : (upperSpan I).Allows ((τ.ts i : ℝ) - (τ.ts k : ℝ)) :=
      allows_mono (sub_le_sub_left (monotone_ts_real τ (le_of_lt hjk)) _) hb
    have subp k' (h' : WithinHorizon τ k (horizon p) k') : keep k' :=
      hkeep k' (within_after_past_step hki hk (within_max_left h'))
    exact ⟨subp k (self_within wf.2.1 k), ihp wf.2.1 k subp⟩
  | next I p ih =>
    simp only [horizon] at hkeep
    intro j hj hI
    have hij : i ≤ j := by change i.val ≤ j.val; omega
    have sub j' (h' : WithinHorizon τ j (horizon p) j') : keep j' :=
      hkeep j' (within_after_future_step hij (allows_of_contains I hI) h')
    exact ⟨sub j (self_within wf.2 j), ih wf.2 j sub⟩
  | eventually I p ih =>
    simp only [horizon] at hkeep
    intro j hj hI
    have sub j' (h' : WithinHorizon τ j (horizon p) j') : keep j' :=
      hkeep j' (within_after_future_step hj (allows_of_contains I hI) h')
    exact ⟨sub j (self_within wf.2 j), ih wf.2 j sub⟩
  | «until» I p q ihp ihq =>
    simp only [horizon] at hkeep
    intro j hij hI
    have hb := allows_of_contains I hI
    have subq j' (h' : WithinHorizon τ j (horizon q) j') : keep j' :=
      hkeep j' (within_after_future_step hij hb (within_max_right h'))
    refine ⟨⟨subq j (self_within wf.2.2 j), ihq wf.2.2 j subq⟩, ?_⟩
    intro k hik hkj
    have hk : (upperSpan I).Allows ((τ.ts k : ℝ) - (τ.ts i : ℝ)) :=
      allows_mono (sub_le_sub_right (monotone_ts_real τ (le_of_lt hkj)) _) hb
    have subp k' (h' : WithinHorizon τ k (horizon p) k') : keep k' :=
      hkeep k' (within_after_future_step hik hk (within_max_left h'))
    exact ⟨subp k (self_within wf.2.1 k), ihp wf.2.1 k subp⟩

/-- Past-only formulas are covered by keeping every earlier index, even with repeated timestamps. -/
theorem covered_of_pastOnly {σ : Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (keep : Fin τ.len → Prop) (φ : CoreFormula σ V) (hp : φ.PastOnly = true)
    (i : Fin τ.len) (hkeep : ∀ j, j ≤ i → keep j) : Covered τ keep φ i := by
  induction φ generalizing i with
  | atom x | rel r xs | tp x => trivial
  | neg p ih | exR p ih | exAdom p ih => exact ih hp i hkeep
  | conj p q ihp ihq | disj p q ihp ihq =>
    simp only [PastOnly, Bool.and_eq_true] at hp
    exact ⟨ihp hp.1 i hkeep, ihq hp.2 i hkeep⟩
  | prev I p ih =>
    intro j hj hI
    have hji : j ≤ i := by change j.val ≤ i.val; omega
    exact ⟨hkeep j hji, ih hp j (fun k hk => hkeep k (le_trans hk hji))⟩
  | once I p ih =>
    intro j hj hI
    exact ⟨hkeep j hj, ih hp j (fun k hk => hkeep k (le_trans hk hj))⟩
  | since I p q ihp ihq =>
    simp only [PastOnly, Bool.and_eq_true] at hp
    intro j hj hI
    exact ⟨⟨hkeep j hj, ihq hp.2 j (fun k hk => hkeep k (le_trans hk hj))⟩,
      fun k _ hki => ⟨hkeep k hki, ihp hp.1 k (fun l hl => hkeep l (le_trans hl hki))⟩⟩
  | next I p ih | eventually I p ih | «until» I p q ihp ihq => simp [PastOnly] at hp

end CRV

namespace CRV

open RV CoreFormula

private theorem witness_with_coverage {σ : Vocabulary} (τ : IndexedTrace σ)
    (keep : Fin τ.len → Prop) {V : Type} (φ : CoreFormula σ V) :
    ∀ [DecidableEq V] (i : Fin τ.len) (ν : V → ℝ) (x : V),
      Covered τ keep φ i → keep i → x ∈ guaranteedBoundVars φ → sat τ i ν φ →
      ∃ k : Fin τ.len, keep k ∧ ν x ∈ τ.snapshotData k := by
  induction φ with
  | atom a | tp a | neg a =>
    intro _ i ν x hc hi hx _
    simp [guaranteedBoundVars] at hx
  | rel r xs =>
    intro _ i ν x hc hi hx hs
    exact ⟨i, hi, rel_witness τ i ν r xs hs x (by simpa [guaranteedBoundVars] using hx)⟩
  | conj p q ihp ihq =>
    intro _ i ν x hc hi hx hs
    rw [guaranteedBoundVars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ihp i ν x hc.1 hi hx hs.1
    · exact ihq i ν x hc.2 hi hx hs.2
  | disj p q ihp ihq =>
    intro _ i ν x hc hi hx hs
    rw [guaranteedBoundVars, Finset.mem_inter] at hx
    rcases hs with hs | hs
    · exact ihp i ν x hc.1 hi hx.1 hs
    · exact ihq i ν x hc.2 hi hx.2 hs
  | prev I p ih =>
    intro _ i ν x hc hi hx hs
    obtain ⟨j, hj, hI, hp⟩ := (sat_prev_step τ i ν I p).mp hs
    exact ih j ν x (hc j hj hI).2 (hc j hj hI).1 hx hp
  | once I p ih =>
    intro _ i ν x hc hi hx hs
    obtain ⟨j, hj, hI, hp⟩ := hs
    exact ih j ν x (hc j hj hI).2 (hc j hj hI).1 hx hp
  | since I p q ihp ihq =>
    intro _ i ν x hc hi hx hs
    obtain ⟨j, hj, hI, hq, _⟩ := hs
    exact ihq j ν x (hc j hj hI).1.2 (hc j hj hI).1.1 hx hq
  | next I p ih =>
    intro _ i ν x hc hi hx hs
    obtain ⟨j, hj, hI, hp⟩ := (sat_next_step τ i ν I p).mp hs
    exact ih j ν x (hc j hj hI).2 (hc j hj hI).1 hx hp
  | eventually I p ih =>
    intro _ i ν x hc hi hx hs
    obtain ⟨j, hj, hI, hp⟩ := hs
    exact ih j ν x (hc j hj hI).2 (hc j hj hI).1 hx hp
  | «until» I p q ihp ihq =>
    intro _ i ν x hc hi hx hs
    obtain ⟨j, hj, hI, hq, _⟩ := hs
    exact ihq j ν x (hc j hj hI).1.2 (hc j hj hI).1.1 hx hq
  | exAdom p ih =>
    intro _ i ν x hc hi hx hs
    obtain ⟨a, _, ha⟩ := hs
    exact ih i (extend ν a) (some x) hc hi (mem_unbindVars.mp hx) ha
  | exR p ih =>
    intro _ i ν x hc hi hx hs
    obtain ⟨a, ha⟩ := hs
    exact ih i (extend ν a) (some x) hc hi (mem_unbindVars.mp hx) ha

private theorem covered_all {σ : Vocabulary} (τ : IndexedTrace σ) {V : Type}
    (φ : CoreFormula σ V) (i : Fin τ.len) : Covered τ (fun _ => True) φ i := by
  induction φ generalizing i <;> simp [Covered, *]

private theorem guaranteed_snapshot_witness {σ : Vocabulary} {V : Type} [DecidableEq V]
    (τ : IndexedTrace σ) (φ : CoreFormula σ V) (i : Fin τ.len) (ν : V → ℝ)
    (x : V) (hx : x ∈ guaranteedBoundVars φ) (hs : sat τ i ν φ) :
    ∃ k : Fin τ.len, ν x ∈ τ.snapshotData k := by
  obtain ⟨k, _, hk⟩ := witness_with_coverage τ _ φ i ν x (covered_all τ φ i) trivial hx hs
  exact ⟨k, hk⟩

private theorem guard_erase {σ : Vocabulary} (τ : IndexedTrace σ) {V : Type}
    (φ : CoreFormula σ V) : ∀ [DecidableEq V] (i : Fin τ.len) (ν : V → ℝ),
      EventGuardedAdom φ → (sat τ i ν φ ↔ sat τ i ν (eraseAdom φ)) := by
  induction φ with
  | atom a | rel r xs | tp x => intros; rfl
  | neg p ih =>
    intro _ i ν hg
    exact not_congr (ih i ν hg)
  | conj p q ihp ihq =>
    intro _ i ν hg
    exact and_congr (ihp i ν hg.1) (ihq i ν hg.2)
  | disj p q ihp ihq =>
    intro _ i ν hg
    exact or_congr (ihp i ν hg.1) (ihq i ν hg.2)
  | prev I p ih =>
    intro _ i ν hg
    simp only [eraseAdom, sat_prev_step]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ih j ν hg
  | once I p ih =>
    intro _ i ν hg
    simp only [eraseAdom, sat]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ih j ν hg
  | since I p q ihp ihq =>
    intro _ i ν hg
    simp only [eraseAdom, sat]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (ihq j ν hg.2) ?_
    exact forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ihp k ν hg.1
  | next I p ih =>
    intro _ i ν hg
    simp only [eraseAdom, sat_next_step]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ih j ν hg
  | eventually I p ih =>
    intro _ i ν hg
    simp only [eraseAdom, sat]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ih j ν hg
  | «until» I p q ihp ihq =>
    intro _ i ν hg
    simp only [eraseAdom, sat]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (ihq j ν hg.2) ?_
    exact forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ihp k ν hg.1
  | exAdom p ih =>
    intro _ i ν hg
    simp only [eraseAdom, sat]
    constructor
    · rintro ⟨a, _, ha⟩
      exact ⟨a, (ih i (extend ν a) hg.1).mp ha⟩
    · rintro ⟨a, ha⟩
      have horig := (ih i (extend ν a) hg.1).mpr ha
      obtain ⟨j, hj⟩ := guaranteed_snapshot_witness τ p i (extend ν a) none hg.2 horig
      have hm : a ∈ τ.dataDomain := by
        have ha' : a ∈ τ.snapshotData j := hj
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha'⟩
      exact ⟨a, hm, horig⟩
  | exR p ih =>
    intro _ i ν hg
    exact exists_congr fun a => ih i (extend ν a) hg

private theorem mem_windowSet_iff_within {σ : Vocabulary} (τ : IndexedTrace σ)
    (i j : Fin τ.len) (dm dp : ℚ) :
    j ∈ windowSet τ i dm dp ↔ WithinHorizon τ i (some dm, some dp) j := by
  simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and, WithinHorizon,
    Horizon.Allows]
  constructor
  · intro ⟨hl, hr⟩
    have hl' : (τ.ts i : ℝ) - (dm : ℝ) ≤ (τ.ts j : ℝ) := by exact_mod_cast hl
    have hr' : (τ.ts j : ℝ) ≤ (τ.ts i : ℝ) + (dp : ℝ) := by exact_mod_cast hr
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hl, hr⟩
    have hl' : (τ.ts i : ℝ) - (dm : ℝ) ≤ (τ.ts j : ℝ) := by linarith
    have hr' : (τ.ts j : ℝ) ≤ (τ.ts i : ℝ) + (dp : ℝ) := by linarith
    exact ⟨by exact_mod_cast hl', by exact_mod_cast hr'⟩

theorem windowNonempty {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : (windowSet τ i dm dp).Nonempty :=
  ⟨i, mem_windowSet_self τ i hm hp⟩

/-- The nonempty contiguous window around the anchor, retaining all timestamp ties. -/
def sliceTrace {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : IndexedTrace σ :=
  windowTrace τ i dm dp (windowNonempty τ i dm dp hm hp)

/-- Position of the anchor in the restricted trace. -/
def sliceIndex {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : Fin (sliceTrace τ i dm dp hm hp).len := by
  let hne := windowNonempty τ i dm dp hm hp
  have h := mem_window_interval τ i dm dp hne (mem_windowSet_self τ i hm hp)
  refine ⟨i.val - windowLo τ i dm dp hne, ?_⟩
  change i.val - windowLo τ i dm dp hne < windowHi τ i dm dp hne - windowLo τ i dm dp hne + 1
  omega

private def sliceRestriction {σ : Vocabulary} (τ : IndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    TraceRestriction τ (sliceTrace τ i dm dp hm hp) := by
  let hne := windowNonempty τ i dm dp hm hp
  let lo := windowLo τ i dm dp hne
  have hhi := windowHi_lt_len τ i dm dp hne
  have hlo := windowLo_le_windowHi τ i dm dp hne
  refine ⟨lo, fun j => ⟨lo + j.val, ?_⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have hj : j.val < windowHi τ i dm dp hne - lo + 1 := j.isLt
  change lo ≤ windowHi τ i dm dp hne at hlo
  omega

private theorem slice_restriction_anchor {σ : Vocabulary} (τ : IndexedTrace σ)
    (i : Fin τ.len) (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    (sliceRestriction τ i dm dp hm hp).index (sliceIndex τ i dm dp hm hp) = i := by
  let hne := windowNonempty τ i dm dp hm hp
  have h := (mem_window_interval τ i dm dp hne (mem_windowSet_self τ i hm hp)).1
  apply Fin.ext
  change windowLo τ i dm dp hne + (i.val - windowLo τ i dm dp hne) = i.val
  omega

private theorem mem_slice_range {σ : Vocabulary} (τ : IndexedTrace σ)
    (i : Fin τ.len) (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) (j : Fin τ.len)
    (hj : j ∈ windowSet τ i dm dp) : j ∈ Set.range (sliceRestriction τ i dm dp hm hp).index := by
  let hne := windowNonempty τ i dm dp hm hp
  have hh := mem_window_interval τ i dm dp hne hj
  refine ⟨⟨j.val - windowLo τ i dm dp hne, ?_⟩, ?_⟩
  · change j.val - windowLo τ i dm dp hne < windowHi τ i dm dp hne - windowLo τ i dm dp hne + 1
    omega
  · apply Fin.ext
    change windowLo τ i dm dp hne + (j.val - windowLo τ i dm dp hne) = j.val
    omega

/-- A guaranteed variable of a satisfied formula occurs in a snapshot inside its finite window. -/
theorem witness_localization {σ : Vocabulary} {V : Type} [DecidableEq V]
    (τ : IndexedTrace σ) (i : Fin τ.len) (φ : CoreFormula σ V) (ν : V → ℝ)
    (x : V) (hx : x ∈ guaranteedBoundVars φ) (hs : sat τ i ν φ)
    (wf : φ.AllWellFormed) {dm dp : ℚ} (hh : horizon φ = (some dm, some dp))
    : ∃ k : Fin τ.len, k ∈ windowSet τ i dm dp ∧ ν x ∈ τ.snapshotData k := by
  obtain ⟨hm, hp⟩ := finite_horizon_nonnegative φ wf hh
  have hkeep j (hj : WithinHorizon τ i (horizon φ) j) : j ∈ windowSet τ i dm dp :=
    (mem_windowSet_iff_within τ i j dm dp).mpr (hh ▸ hj)
  exact witness_with_coverage τ _ φ i ν x (covered_of_horizon τ _ φ wf i hkeep)
    (mem_windowSet_self τ i hm hp) hx hs

/-- The localized witness belongs to the data domain of the sliced trace. -/
theorem witness_mem_slice_dataDomain {σ : Vocabulary} {V : Type} [DecidableEq V]
    (τ : IndexedTrace σ) (i : Fin τ.len) (φ : CoreFormula σ V) (ν : V → ℝ)
    (x : V) (hx : x ∈ guaranteedBoundVars φ) (hs : sat τ i ν φ)
    (wf : φ.AllWellFormed) {dm dp : ℚ} (hh : horizon φ = (some dm, some dp))
    (hm : 0 ≤ dm) (hp : 0 ≤ dp) : ν x ∈ (sliceTrace τ i dm dp hm hp).dataDomain := by
  obtain ⟨k, hwin, hdata⟩ := witness_localization τ i φ ν x hx hs wf hh
  let R := sliceRestriction τ i dm dp hm hp
  obtain ⟨j, hj⟩ := mem_slice_range τ i dm dp hm hp k hwin
  rw [IndexedTrace.mem_snapshotData] at hdata
  rw [IndexedTrace.mem_dataDomain]
  obtain ⟨r, a, ha, u, hu⟩ := hdata
  refine ⟨j, r, a, ?_, u, hu⟩
  rw [R.snapshot_eq, hj]
  exact ha

/-- Satisfaction of a well-formed guarded formula depends only on its finite horizon. -/
theorem horizon_locality {σ : Vocabulary} {V : Type} [DecidableEq V]
    (τ : IndexedTrace σ) (i : Fin τ.len) (φ : CoreFormula σ V) (ν : V → ℝ)
    (wf : φ.AllWellFormed) (hg : EventGuardedAdom φ)
    {dm dp : ℚ} (hh : horizon φ = (some dm, some dp)) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    sat τ i ν φ ↔ sat (sliceTrace τ i dm dp hm hp) (sliceIndex τ i dm dp hm hp) ν φ := by
  let R := sliceRestriction τ i dm dp hm hp
  have hc := covered_of_horizon τ (fun j => j ∈ Set.range R.index) φ wf i
    (fun j hj => mem_slice_range τ i dm dp hm hp j
      ((mem_windowSet_iff_within τ i j dm dp).mpr (hh ▸ hj)))
  have he : R.index (sliceIndex τ i dm dp hm hp) = i :=
    slice_restriction_anchor τ i dm dp hm hp
  have hcov : Covered τ (fun j => j ∈ Set.range R.index) φ (R.index (sliceIndex τ i dm dp hm hp)) := by
    rw [he]
    exact hc
  have hequiv := R.sat_eraseAdom_iff φ _ ν hcov
  rw [he] at hequiv
  exact (guard_erase τ φ i ν hg).trans (hequiv.trans (guard_erase _ φ _ ν hg).symm)

namespace IndexedTrace

/-- The second trace appends a monotone suffix to the first trace. -/
structure PrefixExtension {σ : Vocabulary} (τ τext : IndexedTrace σ) where
  len_le : τ.len ≤ τext.len
  base_eq : τ.baseIdx = τext.baseIdx
  ts_eq : ∀ i : Fin τ.len, τ.ts i = τext.ts (Fin.castLE len_le i)
  snapshot_eq : ∀ i : Fin τ.len, τ.snapshot i = τext.snapshot (Fin.castLE len_le i)

private def PrefixExtension.restriction {σ : Vocabulary} {τ τext : IndexedTrace σ}
    (ext : PrefixExtension τ τext) : TraceRestriction τext τ where
  offset := 0
  index := Fin.castLE ext.len_le
  index_val := fun i => (Nat.zero_add i.val).symm
  ts_eq := ext.ts_eq
  snapshot_eq := ext.snapshot_eq
  base_eq := by simpa using ext.base_eq

end IndexedTrace

/-- A past-only guarded formula is invariant under any extension of the prefix. -/
theorem past_only_prefix_invariance {σ : Vocabulary} {V : Type} [DecidableEq V]
    {τ τext : IndexedTrace σ} (ext : τ.PrefixExtension τext) (i : Fin τ.len)
    (φ : CoreFormula σ V) (ν : V → ℝ) (past : φ.PastOnly = true)
    (_wf : φ.AllWellFormed) (hg : EventGuardedAdom φ) :
    sat τ i ν φ ↔ sat τext (Fin.castLE ext.len_le i) ν φ := by
  let R := ext.restriction
  have hc := covered_of_pastOnly τext (fun j => j ∈ Set.range R.index) φ past (R.index i) (by
    intro j hj
    have hji : j.val ≤ i.val := hj
    exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩)
  exact (guard_erase τ φ i ν hg).trans
    ((R.sat_eraseAdom_iff φ i ν hc).symm.trans (guard_erase τext φ (R.index i) ν hg).symm)

/-- A strict watermark beyond the finite future horizon freezes satisfaction. -/
theorem watermark_stability {σ : Vocabulary} {V : Type} [DecidableEq V]
    {τ τext : IndexedTrace σ} (ext : τ.PrefixExtension τext) (i : Fin τ.len)
    (φ : CoreFormula σ V) (ν : V → ℝ) (wf : φ.AllWellFormed) (hg : EventGuardedAdom φ)
    {dp : ℚ} (hf : (horizon φ).2 = some dp)
    (wm : ∀ j : Fin τext.len, τ.len ≤ j.val → (τext.ts j : ℝ) > (τ.ts i : ℝ) + (dp : ℝ)) :
    sat τ i ν φ ↔ sat τext (Fin.castLE ext.len_le i) ν φ := by
  let R := ext.restriction
  have hc := covered_of_horizon τext (fun j => j ∈ Set.range R.index) φ wf (R.index i) (by
    intro j hj
    have hr := hj.2
    rw [hf] at hr
    change (τext.ts j : ℝ) - (τext.ts (R.index i) : ℝ) ≤ (dp : ℝ) at hr
    rw [← R.ts_eq i] at hr
    have hin : j.val < τ.len := by
      by_contra h
      have ht := wm j (Nat.le_of_not_gt h)
      linarith
    exact ⟨⟨j.val, hin⟩, Fin.ext rfl⟩)
  exact (guard_erase τ φ i ν hg).trans
    ((R.sat_eraseAdom_iff φ i ν hc).symm.trans (guard_erase τext φ (R.index i) ν hg).symm)

end CRV
