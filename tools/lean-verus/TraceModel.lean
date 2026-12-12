import NumericModel
import CrvBlock1.StrictBridge
import CrvBlock5.LiaCompiler

namespace LeanVerus.Trace

open LeanVerus.Numeric

@[simp] theorem rat_le_ofRat (a b : ℚ) : rat_le (ofRat a) (ofRat b) ↔ a ≤ b := by
  rw [rat_le_iff (wf_ofRat a) (wf_ofRat b), value_ofRat, value_ofRat]

@[simp] theorem rat_lt_ofRat (a b : ℚ) : rat_lt (ofRat a) (ofRat b) ↔ a < b := by
  rw [rat_lt_iff (wf_ofRat a) (wf_ofRat b), value_ofRat, value_ofRat]

attribute [local simp] wf_ofRat

/-- A bounded universal quantifier over storage, before lowering to Verus Seq. -/
def allAt {α : Type} (xs : List α) (p : α → Prop) : Prop :=
  ∀ i : Fin xs.length, p (xs.get i)

/-- A bounded universal quantifier over strictly ordered pairs of indices. -/
def allIncreasingPairs {α : Type} (xs : List α) (r : α → α → Prop) : Prop :=
  ∀ i j : Fin xs.length, i < j → r (xs.get i) (xs.get j)

def monotoneTimes (ts : List Pair) : Prop :=
  allAt ts rat_wf ∧ allIncreasingPairs ts rat_le

def strictMonoTimes (ts : List Pair) : Prop :=
  allAt ts rat_wf ∧ allIncreasingPairs ts rat_lt

def allSnapshotValuesWf {Snapshot : Type} (wf : Snapshot → Prop) (snaps : List Snapshot) : Prop :=
  allAt snaps wf

/-- Runtime trace storage before validation. A snapshot representation is
supplied by the caller of the refinement proof. This model does not infer a
representation of arbitrary real-valued tuples. -/
structure Storage (Snapshot : Type) where
  times : List Pair
  snapshots : List Snapshot
  baseIdx : Nat

namespace Storage

variable {Snapshot : Type}

def len (t : Storage Snapshot) : Nat := t.times.length

def globalIdx (t : Storage Snapshot) (localIdx : Nat) : Nat := t.baseIdx + localIdx

def bounded (t : Storage Snapshot) (max : Nat) : Prop := t.baseIdx + t.len ≤ max

def validGlobalIdx (t : Storage Snapshot) (localIdx max : Nat) : Prop :=
  localIdx < t.len ∧ t.bounded max

def wfInt (t : Storage Snapshot) (max : Nat) : Prop :=
  0 < t.len ∧ t.len = t.snapshots.length ∧ t.bounded max ∧ monotoneTimes t.times

def wfRat (t : Storage Snapshot) (max : Nat) (snapshotWf : Snapshot → Prop) : Prop :=
  t.wfInt max ∧ allSnapshotValuesWf snapshotWf t.snapshots

theorem globalIdxWithinCapacity {t : Storage Snapshot} {localIdx max : Nat}
    (h : t.validGlobalIdx localIdx max) : t.globalIdx localIdx ≤ max :=
  le_trans (Nat.add_le_add_left (Nat.le_of_lt h.1) _) h.2

end Storage

@[simp] theorem allAt_ofFn {α : Type} {n : Nat} (f : Fin n → α) (p : α → Prop) :
    allAt (List.ofFn f) p ↔ ∀ i, p (f i) := by
  constructor
  · intro h i
    simpa [List.get_eq_getElem] using h ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  · intro h i
    simpa [List.get_eq_getElem] using h ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩

@[simp] theorem allIncreasingPairs_ofFn {α : Type} {n : Nat} (f : Fin n → α)
    (r : α → α → Prop) :
    allIncreasingPairs (List.ofFn f) r ↔ ∀ i j, i < j → r (f i) (f j) := by
  constructor
  · intro h i j hij
    simpa [List.get_eq_getElem] using
      h ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩ ⟨j.val, by simpa only [List.length_ofFn] using j.isLt⟩ hij
  · intro h i j hij
    simpa [List.get_eq_getElem] using
      h ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩ ⟨j.val, by simpa only [List.length_ofFn] using j.isLt⟩ hij

/-- The order on any well-formed storage view agrees with the rational order,
including valid pairs that are not normalized. -/
theorem monotoneTimes_iff_values (ts : List Pair) :
    monotoneTimes ts ↔ allAt ts rat_wf ∧
      allIncreasingPairs ts (fun a b => value a ≤ value b) := by
  constructor
  · intro ⟨hw, order⟩
    exact ⟨hw, fun i j h => (rat_le_iff (hw i) (hw j)).mp (order i j h)⟩
  · intro ⟨hw, order⟩
    exact ⟨hw, fun i j h => (rat_le_iff (hw i) (hw j)).mpr (order i j h)⟩

theorem strictMonoTimes_iff_values (ts : List Pair) :
    strictMonoTimes ts ↔ allAt ts rat_wf ∧
      allIncreasingPairs ts (fun a b => value a < value b) := by
  constructor
  · intro ⟨hw, order⟩
    exact ⟨hw, fun i j h => (rat_lt_iff (hw i) (hw j)).mp (order i j h)⟩
  · intro ⟨hw, order⟩
    exact ⟨hw, fun i j h => (rat_lt_iff (hw i) (hw j)).mpr (order i j h)⟩

theorem monotoneTimes_ofFn {n : Nat} (ts : Fin n → ℚ) :
    monotoneTimes (List.ofFn fun i => ofRat (ts i)) ↔ Monotone ts := by
  simp only [monotoneTimes, allAt_ofFn, allIncreasingPairs_ofFn, wf_ofRat, rat_le_ofRat,
    implies_true, true_and]
  constructor
  · intro ordered i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact ordered i j h
    · exact le_rfl
  · intro monotone i j hij
    exact monotone (le_of_lt hij)

/-- Project the actual finite Lean trace into list-backed timestamp and
snapshot storage. The snapshot encoder is explicit at the boundary. -/
def storageOf {σ : RV.Vocabulary} {Snapshot : Type} (τ : CRV.IndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) : Storage Snapshot :=
  ⟨List.ofFn (fun i => ofRat (τ.ts i)), List.ofFn encodeSnapshot, τ.baseIdx⟩

theorem storageOf_wfInt {σ : RV.Vocabulary} {Snapshot : Type} (τ : CRV.IndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) (max : Nat)
    (fits : τ.baseIdx + τ.len ≤ max) :
    (storageOf τ encodeSnapshot).wfInt max := by
  refine ⟨by simpa [Storage.len, storageOf] using τ.nonempty, ?_, ?_, ?_⟩
  · simp [Storage.len, storageOf]
  · simpa [Storage.bounded, Storage.len, storageOf] using fits
  · exact (monotoneTimes_ofFn τ.ts).2 τ.mono

theorem storageOf_wfRat {σ : RV.Vocabulary} {Snapshot : Type} (τ : CRV.IndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) (snapshotWf : Snapshot → Prop) (max : Nat)
    (fits : τ.baseIdx + τ.len ≤ max) (encoded : ∀ i, snapshotWf (encodeSnapshot i)) :
    (storageOf τ encodeSnapshot).wfRat max snapshotWf :=
  ⟨storageOf_wfInt τ encodeSnapshot max fits, by simpa [storageOf, allSnapshotValuesWf]⟩

theorem storageOf_strictMono {σ : RV.Vocabulary} {Snapshot : Type} (τ : CRV.IndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) :
    strictMonoTimes (storageOf τ encodeSnapshot).times ↔ StrictMono τ.ts := by
  simp [storageOf, strictMonoTimes, StrictMono]

theorem storageOf_globalIdx {σ : RV.Vocabulary} {Snapshot : Type} (τ : CRV.IndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) (i : Fin τ.len) :
    (storageOf τ encodeSnapshot).globalIdx i.val = τ.baseIdx + i.val := rfl

theorem intStorageOf_wf {σ : RV.Vocabulary} {Snapshot : Type} (τ : CRV.IntIndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) (max : Nat)
    (fits : τ.baseIdx + τ.len ≤ max) :
    (storageOf τ.clock encodeSnapshot).wfInt max :=
  storageOf_wfInt τ.clock encodeSnapshot max fits

theorem intStorageOf_globalIdx {σ : RV.Vocabulary} {Snapshot : Type} (τ : CRV.IntIndexedTrace σ)
    (encodeSnapshot : Fin τ.len → Snapshot) (i : Fin τ.len) :
    (storageOf τ.clock encodeSnapshot).globalIdx i.val = τ.baseIdx + i.val := rfl

end LeanVerus.Trace

namespace LeanVerus.Trace

/-- Confirm the shape of the two quantified primitives used by the emitter. -/
theorem allAt_definition {α : Type} (xs : List α) (p : α → Prop) :
    allAt xs p ↔ ∀ i : Fin xs.length, p (xs.get i) := Iff.rfl

theorem allIncreasingPairs_definition {α : Type} (xs : List α) (r : α → α → Prop) :
    allIncreasingPairs xs r ↔ ∀ i j : Fin xs.length, i < j → r (xs.get i) (xs.get j) := Iff.rfl

end LeanVerus.Trace
