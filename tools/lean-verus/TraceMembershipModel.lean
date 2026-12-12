import TraceWindowsModel
import CrvBlock3.RqcLRA
import CrvBlock5.RqcLIA

namespace LeanVerus.Trace

open LeanVerus.Numeric

namespace Storage

variable {Snapshot Value : Type}

/-- Runtime membership in one snapshot, with an explicit representation of
out-of-range access. The exported predicates only visit valid snapshot slots. -/
def containsAt (snapshots : List Snapshot) (contains : Snapshot → Value → Prop)
    (i : Nat) (v : Value) : Prop :=
  ∃ snapshot, snapshots[i]? = some snapshot ∧ contains snapshot v

def containsAny (orig : Storage Snapshot) (contains : Snapshot → Value → Prop) (v : Value) : Prop :=
  ∃ i : Fin orig.snapshots.length, contains (orig.snapshots.get i) v

def eventTimes (orig : Storage Snapshot) (contains : Snapshot → Value → Prop)
    (encode : Nat → Value) : Prop :=
  orig.snapshots.length = orig.len ∧
    ∀ i : Fin orig.len, containsAt orig.snapshots contains i.val (encode (orig.globalIdx i.val))

def timesInDataDomain (orig : Storage Snapshot) (contains : Snapshot → Value → Prop)
    (encode : Nat → Value) : Prop :=
  ∀ i : Fin orig.len, containsAny orig contains (encode (orig.globalIdx i.val))

theorem containsAt_eq_get (xs : List Snapshot) (contains : Snapshot → Value → Prop) (i : Fin xs.length)
    (v : Value) : containsAt xs contains i.val v ↔ contains (xs.get i) v := by
  simp [containsAt, List.get_eq_getElem]

theorem eventTimes_implies (trace : Storage Snapshot) (contains : Snapshot → Value → Prop)
    (encode : Nat → Value) (h : trace.eventTimes contains encode) : trace.timesInDataDomain contains encode := by
  intro i
  have within : i.val < trace.snapshots.length := h.1.symm ▸ i.isLt
  exact ⟨⟨i.val, within⟩, (containsAt_eq_get _ _ ⟨i.val, within⟩ _).mp (h.2 i)⟩

theorem eventTimes_slice (trace slice : Storage Snapshot) (contains : Snapshot → Value → Prop)
    (encode : Nat → Value) (lo hi_excl : Nat)
    (h : trace.eventTimes contains encode)
    (_ : 0 ≤ lo) (hlo : lo ≤ hi_excl) (hhi : hi_excl ≤ trace.len)
    (hlen : slice.len = hi_excl - lo)
    (hs : slice.snapshots = subrange trace.snapshots lo hi_excl)
    (hb : slice.baseIdx = trace.baseIdx + lo) :
    slice.eventTimes contains encode := by
  have takeBound : hi_excl ≤ trace.snapshots.length := h.1.symm ▸ hhi
  constructor
  · rw [hs, subrange, List.length_drop, List.length_take_of_le takeBound, hlen]
  · intro j
    have hj : j.val < hi_excl - lo := hlen ▸ j.isLt
    have index : lo + j.val < trace.len := by omega
    obtain ⟨s, hs', hcontains⟩ := h.2 ⟨lo + j.val, index⟩
    refine ⟨s, ?_, ?_⟩
    · have hRead : lo + j.val < hi_excl := by omega
      simpa only [hs, subrange, List.getElem?_drop, List.getElem?_take, hRead, ite_true] using hs'
    · simpa only [globalIdx, hb, Nat.add_assoc] using hcontains

/-- The extra domain conclusion for the rational Verus lemma follows from the
same representation theorem. -/
theorem eventTimes_slice_and_domain (trace slice : Storage Snapshot)
    (contains : Snapshot → Value → Prop) (encode : Nat → Value) (lo hi_excl : Nat)
    (h : trace.eventTimes contains encode)
    (hnonneg : 0 ≤ lo) (hlo : lo ≤ hi_excl) (hhi : hi_excl ≤ trace.len)
    (hlen : slice.len = hi_excl - lo)
    (hs : slice.snapshots = subrange trace.snapshots lo hi_excl)
    (hb : slice.baseIdx = trace.baseIdx + lo) :
    slice.eventTimes contains encode ∧ slice.timesInDataDomain contains encode :=
  let hc := eventTimes_slice trace slice contains encode lo hi_excl h hnonneg hlo hhi hlen hs hb
  ⟨hc, eventTimes_implies slice contains encode hc⟩

private theorem eventTimes_ofFn {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ)
    (enc : Fin τ.len → Snapshot) (contains : Snapshot → Value → Prop) (encode : Nat → Value) :
    (storageOf τ enc).eventTimes contains encode ↔
      ∀ i : Fin τ.len, contains (enc i) (encode (τ.baseIdx + i.val)) := by
  have leng : (storageOf τ enc).len = τ.len := List.length_ofFn
  have snaps : (storageOf τ enc).snapshots.length = τ.len := List.length_ofFn
  constructor
  · intro h i
    let j : Fin (storageOf τ enc).len := ⟨i.val, leng.symm ▸ i.isLt⟩
    have xi := h.2 j
    have inRange : i.val < (storageOf τ enc).snapshots.length := snaps.symm ▸ i.isLt
    have hx := (containsAt_eq_get _ contains ⟨i.val, inRange⟩ _).mp xi
    simpa [List.get_eq_getElem, storageOf, globalIdx, j] using hx
  · intro h
    refine ⟨snaps.trans leng.symm, ?_⟩
    intro i
    let j : Fin τ.len := ⟨i.val, leng ▸ i.isLt⟩
    have inRange : i.val < (storageOf τ enc).snapshots.length := snaps.symm ▸ j.isLt
    apply (containsAt_eq_get _ contains ⟨i.val, inRange⟩ _).mpr
    simpa [List.get_eq_getElem, storageOf, globalIdx, j] using h j

theorem eventTimes_lra {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ)
    (enc : Fin τ.len → Snapshot) (contains : Snapshot → Pair → Prop)
    (h : ∀ i n, contains (enc i) (rat_of_int n) ↔ (n : ℝ) ∈ τ.snapshotData i) :
    (storageOf τ enc).eventTimes contains (fun n => rat_of_int n) ↔ CRV.LraEventTimesInSnapshot τ := by
  rw [eventTimes_ofFn]
  simp [h, CRV.LraEventTimesInSnapshot]

theorem eventTimes_lia {σ : RV.Vocabulary} (τ : CRV.IntIndexedTrace σ)
    (enc : Fin τ.len → Snapshot) (contains : Snapshot → Int → Prop)
    (h : ∀ i n, contains (enc i) n ↔ n ∈ τ.snapshotData i) :
    (storageOf τ.clock enc).eventTimes contains Int.ofNat ↔ CRV.LiaEventTimesInSnapshot τ := by
  let enc' : Fin τ.clock.len → Snapshot := fun i => enc ⟨i.val, i.isLt⟩
  change (storageOf τ.clock enc').eventTimes contains Int.ofNat ↔ _
  rw [eventTimes_ofFn τ.clock enc']
  simp [h, enc', CRV.LiaEventTimesInSnapshot, CRV.IntIndexedTrace.clock]

end Storage

theorem lemma_rat_sub_window_bounds (anchor dm lo_bound x : Pair)
    (ha : rat_wf anchor) (hd : rat_wf dm) (hl : rat_wf lo_bound) (hx : rat_wf x)
    (hnonneg : rat_le rat_zero dm) (hbound : rat_eq lo_bound (rat_sub anchor dm)) :
    rat_le lo_bound anchor ∧
    (rat_le lo_bound x → rat_le (rat_sub anchor dm) x ∧ rat_le (rat_sub anchor x) dm) ∧
    (rat_lt x lo_bound → rat_lt x (rat_sub anchor dm) ∧ rat_lt dm (rat_sub anchor x)) := by
  have hbound := (rat_eq_iff hl (wf_sub ha hd)).mp hbound
  rw [value_sub ha hd] at hbound
  have hnonneg := (rat_le_iff wf_zero hd).mp hnonneg
  rw [value_zero] at hnonneg
  refine ⟨(rat_le_iff hl ha).mpr (by linarith), ?_, ?_⟩
  · intro h
    have hx' := (rat_le_iff hl hx).mp h
    rw [rat_le_iff (wf_sub ha hd) hx, rat_le_iff (wf_sub ha hx) hd, value_sub ha hd, value_sub ha hx]
    constructor <;> linarith
  · intro h
    have hx' := (rat_lt_iff hx hl).mp h
    rw [rat_lt_iff hx (wf_sub ha hd), rat_lt_iff hd (wf_sub ha hx), value_sub ha hd, value_sub ha hx]
    constructor <;> linarith

theorem lemma_rat_add_window_bounds (anchor dp hi_bound x : Pair)
    (ha : rat_wf anchor) (hd : rat_wf dp) (hh : rat_wf hi_bound) (hx : rat_wf x)
    (hnonneg : rat_le rat_zero dp) (hbound : rat_eq hi_bound (rat_add anchor dp)) :
    rat_le anchor hi_bound ∧
    (rat_le x hi_bound → rat_le x (rat_add anchor dp) ∧ rat_le (rat_sub x anchor) dp) ∧
    (rat_lt hi_bound x → rat_lt (rat_add anchor dp) x ∧ rat_lt dp (rat_sub x anchor)) := by
  have hbound := (rat_eq_iff hh (wf_add ha hd)).mp hbound
  rw [value_add ha hd] at hbound
  have hnonneg := (rat_le_iff wf_zero hd).mp hnonneg
  rw [value_zero] at hnonneg
  refine ⟨(rat_le_iff ha hh).mpr (by linarith), ?_, ?_⟩
  · intro h
    have hx' := (rat_le_iff hx hh).mp h
    rw [rat_le_iff hx (wf_add ha hd), rat_le_iff (wf_sub hx ha) hd, value_add ha hd, value_sub hx ha]
    constructor <;> linarith
  · intro h
    have hx' := (rat_lt_iff hh hx).mp h
    rw [rat_lt_iff (wf_add ha hd) hx, rat_lt_iff hd (wf_sub hx ha), value_add ha hd, value_sub hx ha]
    constructor <;> linarith

end LeanVerus.Trace
