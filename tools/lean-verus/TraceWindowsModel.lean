import TraceModel

namespace LeanVerus.Trace

open LeanVerus.Numeric

namespace Storage

variable {Snapshot : Type}

/-- Runtime ingress preserves the supplied storage on success. A rejected
input has no proposed trace. The two validity callbacks let the Rust entry
point use both names of its well-formedness predicate. -/
def tryNewPost (valid validView : Storage Snapshot → Prop) (max : Nat)
    (times : List Pair) (snapshots : List Snapshot) (base : Nat)
    (result : Option (Storage Snapshot)) : Prop :=
  result.casesOn True fun t => valid t ∧ validView t ∧
    t.baseIdx = base ∧ t.bounded max ∧ t.times = times ∧ t.snapshots = snapshots

theorem tryNewPost_of_valid (valid : Storage Snapshot → Prop) (max : Nat)
    (t : Storage Snapshot) (h : valid t) (fits : t.bounded max) :
    tryNewPost valid valid max t.times t.snapshots t.baseIdx (some t) :=
  ⟨h, h, rfl, fits, rfl, rfl⟩

/-- Only the snapshot data domain is intended here. Lean's activeDomain also
contains timestamps, while the existing Rust contract scans its snapshots. -/
def dataDomainContains (t : Storage Snapshot) (contains : Snapshot → Pair → Prop)
    (v : Pair) : Prop :=
  ∃ i : Fin t.snapshots.length, contains (t.snapshots.get i) v

theorem dataDomainContains_storageOf {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) (contains : Snapshot → Pair → Prop)
    (v : Pair) (hEncode : ∀ i, contains (encodeSnapshot i) v ↔ (value v : ℝ) ∈ τ.snapshotData i) :
    dataDomainContains (storageOf τ encodeSnapshot) contains v ↔ (value v : ℝ) ∈ τ.dataDomain := by
  classical
  unfold dataDomainContains
  simp only [storageOf, CRV.IndexedTrace.dataDomain, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩, ?_⟩
    apply (hEncode _).mp
    simpa [List.get_eq_getElem] using hi
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩, ?_⟩
    simpa [List.get_eq_getElem] using (hEncode _).mpr hi

end Storage

end LeanVerus.Trace

namespace LeanVerus.Trace

open LeanVerus.Numeric

namespace Storage

variable {Snapshot : Type}

/-- A total model of a sequence read, used only under an in-range premise. -/
def timeAt (t : Storage Snapshot) (i : Nat) : Pair :=
  t.times[i]?.getD rat_zero

def subrange {α : Type} (xs : List α) (first endExclusive : Nat) : List α :=
  (xs.take endExclusive).drop first

def everyClosed (first last : Nat) (p : Nat → Prop) : Prop :=
  ∀ k, first ≤ k → k ≤ last → p k

def everyHalfOpen (first endExclusive : Nat) (p : Nat → Prop) : Prop :=
  ∀ k, first ≤ k → k < endExclusive → p k

theorem everyClosed_definition (a b : Nat) (p : Nat → Prop) :
    everyClosed a b p ↔ ∀ k, a ≤ k → k ≤ b → p k := Iff.rfl

theorem everyHalfOpen_definition (a b : Nat) (p : Nat → Prop) :
    everyHalfOpen a b p ↔ ∀ k, a ≤ k → k < b → p k := Iff.rfl

def slicePre (orig : Storage Snapshot) (valid : Storage Snapshot → Prop)
    (anchor : Nat) (past future : Pair) (max : Nat) : Prop :=
  valid orig ∧ anchor < orig.len ∧ rat_wf past ∧ rat_wf future ∧
    rat_le rat_zero past ∧ rat_le rat_zero future ∧ orig.bounded max

def sliceTimes (orig : Storage Snapshot) (first endExclusive anchor : Nat) (past future : Pair) : Prop :=
  everyClosed first anchor (fun k =>
    rat_le (rat_sub (orig.timeAt anchor) (orig.timeAt k)) past ∧
      rat_le (rat_sub (orig.timeAt anchor) past) (orig.timeAt k)) ∧
  everyHalfOpen 0 first (fun k =>
    rat_lt past (rat_sub (orig.timeAt anchor) (orig.timeAt k)) ∧
      rat_lt (orig.timeAt k) (rat_sub (orig.timeAt anchor) past)) ∧
  everyHalfOpen anchor endExclusive (fun k =>
    rat_le (rat_sub (orig.timeAt k) (orig.timeAt anchor)) future ∧
      rat_le (orig.timeAt k) (rat_add (orig.timeAt anchor) future)) ∧
  everyHalfOpen endExclusive orig.len (fun k =>
    rat_lt future (rat_sub (orig.timeAt k) (orig.timeAt anchor)) ∧
      rat_lt (rat_add (orig.timeAt anchor) future) (orig.timeAt k))

def sliceWindow (orig cut : Storage Snapshot) (anchor localAnchor : Nat) (past future : Pair) : Prop :=
  let first := anchor - localAnchor
  let endExclusive := first + cut.len
  0 ≤ first ∧ first ≤ anchor ∧ anchor < endExclusive ∧ endExclusive ≤ orig.len ∧
    cut.times = subrange orig.times first endExclusive ∧
    cut.snapshots = subrange orig.snapshots first endExclusive ∧
    cut.baseIdx = orig.baseIdx + first ∧
    sliceTimes orig first endExclusive anchor past future

def slicePost (orig : Storage Snapshot) (valid : Storage Snapshot → Prop)
    (anchor : Nat) (past future : Pair) (result : Storage Snapshot × Nat) : Prop :=
  valid result.1 ∧ result.2 ≤ anchor ∧
    (anchor - result.2) + result.1.len ≤ orig.len ∧
    sliceWindow orig result.1 anchor result.2 past future ∧
    result.2 < result.1.len ∧ result.1.baseIdx ≤ orig.baseIdx + anchor ∧
    result.1.globalIdx result.2 = orig.globalIdx anchor ∧
    rat_eq (result.1.timeAt result.2) (orig.timeAt anchor)

theorem subrange_ofFn {α : Type} {n : Nat} (f : Fin n → α) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi < n) :
    subrange (List.ofFn f) lo (hi + 1) =
      List.ofFn (fun j : Fin (hi - lo + 1) => f ⟨lo + j.val, by omega⟩) := by
  apply List.ext_getElem
  · have htake : hi + 1 ≤ (List.ofFn f).length := by simpa using hhi
    simp [subrange, List.length_take_of_le htake]
    omega
  · intro j hj hj'
    simp only [subrange, List.getElem_drop, List.getElem_take, List.getElem_ofFn]

@[simp] theorem timeAt_storageOf {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ)
    (enc : Fin τ.len → Snapshot) (k : Nat) (hk : k < τ.len) :
    (storageOf τ enc).timeAt k = ofRat (τ.ts ⟨k, hk⟩) := by
  have h : k < (List.ofFn fun i => ofRat (τ.ts i)).length := by simpa using hk
  simp [storageOf, timeAt, List.getElem?_eq_getElem h]

private theorem ratLe_sub_ofRat (x y d : ℚ) :
    rat_le (rat_sub (ofRat x) (ofRat y)) (ofRat d) ↔ x - y ≤ d := by
  simp only [rat_le_iff (wf_sub (wf_ofRat x) (wf_ofRat y)) (wf_ofRat d),
    value_sub (wf_ofRat x) (wf_ofRat y), value_ofRat]

private theorem ratLt_sub_ofRat (x y d : ℚ) :
    rat_lt (rat_sub (ofRat x) (ofRat y)) (ofRat d) ↔ x - y < d := by
  simp only [rat_lt_iff (wf_sub (wf_ofRat x) (wf_ofRat y)) (wf_ofRat d),
    value_sub (wf_ofRat x) (wf_ofRat y), value_ofRat]

private theorem ratLt_ofRat_sub (x y d : ℚ) :
    rat_lt (ofRat d) (rat_sub (ofRat x) (ofRat y)) ↔ d < x - y := by
  simp only [rat_lt_iff (wf_ofRat d) (wf_sub (wf_ofRat x) (wf_ofRat y)),
    value_sub (wf_ofRat x) (wf_ofRat y), value_ofRat]

private theorem ratLe_ofRat_add (x y d : ℚ) :
    rat_le (ofRat d) (rat_add (ofRat x) (ofRat y)) ↔ d ≤ x + y := by
  simp only [rat_le_iff (wf_ofRat d) (wf_add (wf_ofRat x) (wf_ofRat y)),
    value_add (wf_ofRat x) (wf_ofRat y), value_ofRat]

private theorem ratLt_add_ofRat (x y d : ℚ) :
    rat_lt (rat_add (ofRat x) (ofRat y)) (ofRat d) ↔ x + y < d := by
  simp only [rat_lt_iff (wf_add (wf_ofRat x) (wf_ofRat y)) (wf_ofRat d),
    value_add (wf_ofRat x) (wf_ofRat y), value_ofRat]

theorem sliceTimes_of_window {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ)
    (enc : Fin τ.len → Snapshot) (i : Fin τ.len) (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    let hne := CRV.windowNonempty τ i dm dp hm hp
    sliceTimes (storageOf τ enc) (CRV.windowLo τ i dm dp hne) (CRV.windowHi τ i dm dp hne + 1)
      i.val (ofRat dm) (ofRat dp) := by
  let hne := CRV.windowNonempty τ i dm dp hm hp
  let lo := CRV.windowLo τ i dm dp hne
  let hi := CRV.windowHi τ i dm dp hne
  have hi_lt := CRV.windowHi_lt_len τ i dm dp hne
  obtain ⟨lo_i, i_hi⟩ := CRV.mem_window_interval τ i dm dp hne (CRV.mem_windowSet_self τ i hm hp)
  change lo ≤ i.val at lo_i
  change i.val ≤ hi at i_hi
  change hi < τ.len at hi_lt
  have inside (k : Fin τ.len) :
      τ.ts i - dm ≤ τ.ts k ∧ τ.ts k ≤ τ.ts i + dp ↔ lo ≤ k.val ∧ k.val ≤ hi := by
    simpa [CRV.windowSet, lo, hi] using CRV.mem_windowSet_iff_interval τ i dm dp hne k
  let out := storageOf τ enc
  change sliceTimes out lo (hi + 1) i.val (ofRat dm) (ofRat dp)
  have readAt (k : Nat) (hk : k < τ.len) : out.timeAt k = ofRat (τ.ts ⟨k, hk⟩) :=
    timeAt_storageOf τ enc k hk
  have readAnchor : out.timeAt i.val = ofRat (τ.ts i) := readAt i.val i.isLt
  have clock_len : out.len = τ.len := by simp [out, storageOf, len]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hlo hk
    have hkt : k < τ.len := by omega
    have h := (inside ⟨k, hkt⟩).mpr ⟨hlo, le_trans hk i_hi⟩
    rw [readAnchor, readAt k hkt, ratLe_sub_ofRat, ratLe_sub_ofRat]
    constructor <;> linarith [h.1]
  · intro k _ hkl
    have hkt : k < τ.len := by omega
    have hupper : τ.ts ⟨k, hkt⟩ ≤ τ.ts i + dp := by
      have h := τ.mono (show (⟨k, hkt⟩ : Fin τ.len) ≤ i from by change k ≤ i.val; omega)
      linarith
    have hlower : τ.ts ⟨k, hkt⟩ < τ.ts i - dm := by
      by_contra! h
      have hin := ((inside ⟨k, hkt⟩).mp ⟨h, hupper⟩).1
      exact (Nat.not_le_of_lt hkl) hin
    rw [readAnchor, readAt k hkt, ratLt_ofRat_sub, ratLt_ofRat_sub]
    constructor <;> linarith
  · intro k hk hki
    have hkt : k < τ.len := by omega
    have h := (inside ⟨k, hkt⟩).mpr ⟨le_trans lo_i hk, by change k ≤ hi; omega⟩
    rw [readAnchor, readAt k hkt, ratLe_sub_ofRat, ratLe_ofRat_add]
    constructor <;> linarith [h.2]
  · intro k hki hk
    have hkt : k < τ.len := by omega
    have hlower : τ.ts i - dm ≤ τ.ts ⟨k, hkt⟩ := by
      have h := τ.mono (show i ≤ (⟨k, hkt⟩ : Fin τ.len) from by change i.val ≤ k; omega)
      linarith
    have hupper : τ.ts i + dp < τ.ts ⟨k, hkt⟩ := by
      by_contra! h
      have hin := ((inside ⟨k, hkt⟩).mp ⟨hlower, h⟩).2
      change k ≤ hi at hin
      omega
    rw [readAnchor, readAt k hkt, ratLt_ofRat_sub, ratLt_add_ofRat]
    constructor <;> linarith

/-- Compile a concrete Lean window into the list-backed representation. This
uses Lean's two-sided window and its exact rebase, together with the same
snapshot encoding as the original trace. -/
def viewSlice {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ) (enc : Fin τ.len → Snapshot)
    (i : Fin τ.len) (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : Storage Snapshot × Nat :=
  let hne := CRV.windowNonempty τ i dm dp hm hp
  let lo := CRV.windowLo τ i dm dp hne
  let hi := CRV.windowHi τ i dm dp hne
  let cut := CRV.sliceTrace τ i dm dp hm hp
  have cutLen : cut.len = hi - lo + 1 := rfl
  have hi_lt : hi < τ.len := CRV.windowHi_lt_len τ i dm dp hne
  have lo_hi : lo ≤ hi := CRV.windowLo_le_windowHi τ i dm dp hne
  (storageOf cut (fun j => enc ⟨lo + j.val, by have := j.isLt; omega⟩),
   (CRV.sliceIndex τ i dm dp hm hp).val)

theorem slicePost_of_window {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ)
    (enc : Fin τ.len → Snapshot) (i : Fin τ.len) (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp)
    (valid : Storage Snapshot → Prop)
    (hValid : valid (viewSlice τ enc i dm dp hm hp).1) :
    slicePost (storageOf τ enc) valid i.val (ofRat dm) (ofRat dp) (viewSlice τ enc i dm dp hm hp) := by
  let hne := CRV.windowNonempty τ i dm dp hm hp
  let lo := CRV.windowLo τ i dm dp hne
  let hi := CRV.windowHi τ i dm dp hne
  have hi_lt : hi < τ.len := CRV.windowHi_lt_len τ i dm dp hne
  have lo_hi : lo ≤ hi := CRV.windowLo_le_windowHi τ i dm dp hne
  obtain ⟨lo_i, i_hi⟩ : lo ≤ i.val ∧ i.val ≤ hi :=
    CRV.mem_window_interval τ i dm dp hne (CRV.mem_windowSet_self τ i hm hp)
  let result := viewSlice τ enc i dm dp hm hp
  let cut := result.1
  let orig := storageOf τ enc
  have total : orig.len = τ.len := List.length_ofFn
  have cutLen : cut.len = hi - lo + 1 := List.length_ofFn
  have shifted : result.2 = i.val - lo := rfl
  have start : i.val - result.2 = lo := by omega
  have stop : lo + cut.len = hi + 1 := by omega
  have cutBase : cut.baseIdx = orig.baseIdx + lo := rfl
  have cutTimes : cut.times = subrange orig.times lo (hi + 1) :=
    (subrange_ofFn (fun k => ofRat (τ.ts k)) lo hi lo_hi hi_lt).symm
  have cutSnapshots : cut.snapshots = subrange orig.snapshots lo (hi + 1) :=
    (subrange_ofFn enc lo hi lo_hi hi_lt).symm
  have cutAt : cut.timeAt result.2 = orig.timeAt i.val := by
    let win := CRV.sliceTrace τ i dm dp hm hp
    have hlen : win.len = hi - lo + 1 := rfl
    have hread : result.2 < win.len := by omega
    let enc' : Fin win.len → Snapshot := fun j => enc ⟨lo + j.val, by have := j.isLt; omega⟩
    change (storageOf win enc').timeAt result.2 = orig.timeAt i.val
    rw [timeAt_storageOf win enc' _ hread, timeAt_storageOf τ enc _ i.isLt]
    have eqidx : (⟨lo + result.2, by omega⟩ : Fin τ.len) = i := by
      apply Fin.ext
      change lo + result.2 = i.val
      omega
    change ofRat (τ.ts ⟨lo + result.2, by omega⟩) = ofRat (τ.ts i)
    rw [eqidx]
  change slicePost orig valid i.val (ofRat dm) (ofRat dp) result
  refine ⟨hValid, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change i.val - result.2 + cut.len ≤ orig.len
    omega
  · unfold sliceWindow
    dsimp only
    rw [start, stop]
    refine ⟨by omega, lo_i, by omega, by omega, cutTimes, cutSnapshots, cutBase, ?_⟩
    exact sliceTimes_of_window τ enc i dm dp hm hp
  · change result.2 < cut.len
    omega
  · rw [cutBase]
    omega
  · change cut.baseIdx + result.2 = orig.baseIdx + i.val
    rw [cutBase]
    omega
  · rw [cutAt, timeAt_storageOf τ enc _ i.isLt]
    exact (rat_eq_iff (wf_ofRat _) (wf_ofRat _)).mpr rfl

theorem int_clock_window {σ : RV.Vocabulary} (τ : CRV.IntIndexedTrace σ)
    (i : Fin τ.len) (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    (τ.window i dm dp hm hp).clock = CRV.sliceTrace τ.clock i dm dp hm hp := rfl

end Storage

end LeanVerus.Trace
