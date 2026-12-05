module

public import CrvBase
public import CrvBlock2
public import CrvBlock4.RankMerge
public import CrvBlock4.ScanTree

@[expose] public section

namespace CrvBlock4

open CRV

def qAt (xs : Array ℚ) (i : Nat) : ℚ := xs[i]?.getD 0

def bAt (xs : Array Bool) (i : Nat) : Bool := xs[i]?.getD false

/-- The witness position is included in the interval test and excluded from
    the guard test. Ties in timestamps do not identify positions. -/
def untilSpec (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) (i : Nat) : Prop :=
  ∃ j : Nat, i ≤ j ∧ j < ts.size ∧ containsQ I (qAt ts j - qAt ts i) = true ∧
    bAt η j = true ∧ ∀ k : Nat, i ≤ k → k < j → bAt θ k = true

def sinceSpec (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) (i : Nat) : Prop :=
  ∃ j : Nat, j ≤ i ∧ j < ts.size ∧ containsQ I (qAt ts i - qAt ts j) = true ∧
    bAt η j = true ∧ ∀ k : Nat, j < k → k ≤ i → bAt θ k = true

private theorem delay_iff (I : RV.Interval) (a b : ℚ) :
    containsQ I (a - b) = true ↔ I.Contains ((a : ℝ) - (b : ℝ)) := by
  rw [containsQ_iff, Rat.cast_sub]

theorem untilSpec_iff_sat {σ : RV.Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (ν : V → ℝ) (φ ψ : CoreFormula σ V) (ts : Array ℚ) (θ η : Array Bool)
    (I : RV.Interval) (i : Fin τ.len) (hlen : ts.size = τ.len)
    (hts : ∀ k : Fin τ.len, qAt ts k = τ.ts k)
    (hθ : ∀ k : Fin τ.len, bAt θ k = true ↔ CoreFormula.sat τ k ν φ)
    (hη : ∀ k : Fin τ.len, bAt η k = true ↔ CoreFormula.sat τ k ν ψ) :
    untilSpec ts θ η I i ↔ CoreFormula.sat τ i ν (.until I φ ψ) := by
  change _ ↔ ∃ j : Fin τ.len, i ≤ j ∧ _
  constructor
  · rintro ⟨j, hij, hj, hd, he, hg⟩
    let j' : Fin τ.len := ⟨j, by omega⟩
    refine ⟨j', hij, ?_, (hη j').1 he, ?_⟩
    · simpa only [← hts i, ← hts j'] using (delay_iff I (qAt ts j) (qAt ts i)).1 hd
    · exact fun k hik hkj => (hθ k).1 (hg k hik hkj)
  · rintro ⟨j, hij, hd, he, hg⟩
    refine ⟨j, hij, by rw [hlen]; exact j.isLt, (delay_iff ..).2 ?_, (hη j).2 he, ?_⟩
    · simpa only [hts i, hts j] using hd
    · intro k hik hkj
      let k' : Fin τ.len := ⟨k, Nat.lt_trans hkj j.isLt⟩
      exact (hθ k').2 (hg k' hik hkj)

theorem sinceSpec_iff_sat {σ : RV.Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (ν : V → ℝ) (φ ψ : CoreFormula σ V) (ts : Array ℚ) (θ η : Array Bool)
    (I : RV.Interval) (i : Fin τ.len) (hlen : ts.size = τ.len)
    (hts : ∀ k : Fin τ.len, qAt ts k = τ.ts k)
    (hθ : ∀ k : Fin τ.len, bAt θ k = true ↔ CoreFormula.sat τ k ν φ)
    (hη : ∀ k : Fin τ.len, bAt η k = true ↔ CoreFormula.sat τ k ν ψ) :
    sinceSpec ts θ η I i ↔ CoreFormula.sat τ i ν (.since I φ ψ) := by
  change _ ↔ ∃ j : Fin τ.len, j ≤ i ∧ _
  constructor
  · rintro ⟨j, hji, hj, hd, he, hg⟩
    let j' : Fin τ.len := ⟨j, by omega⟩
    refine ⟨j', hji, ?_, (hη j').1 he, ?_⟩
    · simpa only [← hts i, ← hts j'] using (delay_iff I (qAt ts i) (qAt ts j)).1 hd
    · exact fun k hjk hki => (hθ k).1 (hg k hjk hki)
  · rintro ⟨j, hji, hd, he, hg⟩
    refine ⟨j, hji, by rw [hlen]; exact j.isLt, (delay_iff ..).2 ?_, (hη j).2 he, ?_⟩
    · simpa only [hts i, hts j] using hd
    · intro k hjk hki
      let k' : Fin τ.len := ⟨k, Nat.lt_of_le_of_lt hki i.isLt⟩
      exact (hθ k').2 (hg k' hjk hki)

/-- Monotonicity is required only on the valid array indices. -/
def MonotoneTimes (ts : Array ℚ) : Prop := Monotone (fun i : Fin ts.size => ts[i])

private theorem qAt_get (ts : Array ℚ) (i : Fin ts.size) : qAt ts i = ts[i] := by simp [qAt]

private theorem qAt_mono {ts : Array ℚ} (hm : MonotoneTimes ts) {i j : Nat}
    (hij : i ≤ j) (hj : j < ts.size) : qAt ts i ≤ qAt ts j := by
  let i' : Fin ts.size := ⟨i, Nat.lt_of_le_of_lt hij hj⟩
  let j' : Fin ts.size := ⟨j, hj⟩
  rw [show qAt ts i = ts[i'] from qAt_get ts i', show qAt ts j = ts[j'] from qAt_get ts j']
  exact hm hij

/-- Each pair is `[left, stop)`, clipped to the past of its query position.
    Empty windows can have `stop ≤ left`. -/
abbrev ScanBounds := Array (Nat × Nat)

private def shifted (ts : Array ℚ) (a : ℚ) : Array ℚ := ts.map (· - a)

private theorem shifted_size (ts : Array ℚ) (a : ℚ) : (shifted ts a).size = ts.size := by
  simp [shifted]

private theorem shifted_qAt (ts : Array ℚ) (a : ℚ) (i : Nat) (hi : i < ts.size) :
    qAt (shifted ts a) i = qAt ts i - a := by
  simp [qAt, Array.getElem?_eq_getElem hi, shifted]

private theorem shifted_mono (ts : Array ℚ) (a : ℚ) (hm : MonotoneTimes ts) :
    MonotoneTimes (shifted ts a) := by
  intro i j hij
  have hji : j.val < ts.size := by simpa only [shifted_size] using j.isLt
  have hii : i.val < ts.size := Nat.lt_of_le_of_lt hij hji
  simp only [← qAt_get, shifted_qAt ts a i hii, shifted_qAt ts a j hji]
  exact sub_le_sub_right (qAt_mono hm hij hji) _

/-- Run independent binary searches on the row prefixes. -/
def computeBoundsBSearch (ts : Array ℚ) (I : RV.Interval) : ScanBounds :=
  Array.ofFn fun i : Fin ts.size =>
    let d := fun j => qAt ts i - qAt ts j
    (rankBinary (fun j => upperOkQ I (d j)) 0 (i.val + 1),
     rankBinary (fun j => !lowerOkQ I (d j)) 0 (i.val + 1))

/-- Comparison budget for the two binary searches used for one query. -/
theorem computeBoundsBSearch_probe_le (ts : Array ℚ) (I : RV.Interval) (i : Fin ts.size) :
    rankBinaryComparisons (fun j => upperOkQ I (qAt ts i - qAt ts j)) 0 (i.val + 1) +
      rankBinaryComparisons (fun j => !lowerOkQ I (qAt ts i - qAt ts j)) 0 (i.val + 1) ≤
        2 * Nat.clog 2 (ts.size + 2) := by
  have hu := rankBinary_comparisons_le (fun j => upperOkQ I (qAt ts i - qAt ts j)) 0 (i.val + 1)
  have hl := rankBinary_comparisons_le (fun j => !lowerOkQ I (qAt ts i - qAt ts j)) 0 (i.val + 1)
  have hi := i.isLt
  have h := Nat.clog_mono_right 2 (show i.val + 1 + 1 ≤ ts.size + 2 by omega)
  omega

/-- Two stable merges give the window's endpoints. The opposite tie biases
    implement inclusion at closed ends and exclusion at open ends. -/
@[no_expose] def computeBoundsMerge (ts : Array ℚ) (I : RV.Interval) : ScanBounds :=
  let lo := match I.right with
    | .infinite => Array.replicate ts.size 0
    | .finite u => mergeRanks (decide (I.rightOpen = RV.Openness.closed)) ts (shifted ts u)
  let hi := mergeRanks (decide (I.leftOpen = RV.Openness.open)) ts (shifted ts I.left)
  Array.ofFn fun i : Fin ts.size => (min (i.val + 1) lo[i.val]!, min (i.val + 1) hi[i.val]!)

private def BoundsCorrect (ts : Array ℚ) (I : RV.Interval) (out : ScanBounds) : Prop :=
  out.size = ts.size ∧ ∀ i j, i < ts.size → j ≤ i →
    let d := qAt ts i - qAt ts j
    (out[i]!.1 ≤ j ↔ upperOkQ I d = true) ∧
    (j < out[i]!.2 ↔ lowerOkQ I d = true)

private theorem bounds_bsearch_correct (ts : Array ℚ) (I : RV.Interval)
    (hm : MonotoneTimes ts) : BoundsCorrect ts I (computeBoundsBSearch ts I) := by
  refine ⟨by simp [computeBoundsBSearch], ?_⟩
  intro i j hi hj
  have ho : i < (computeBoundsBSearch ts I).size := by simpa [computeBoundsBSearch] using hi
  rw [getElem!_pos (computeBoundsBSearch ts I) i ho]
  simp only [computeBoundsBSearch, Array.getElem_ofFn]
  have monoD (a b : Nat) (hab : a ≤ b) (hb : b < i + 1) :
      qAt ts i - qAt ts b ≤ qAt ts i - qAt ts a :=
    sub_le_sub_left (qAt_mono hm hab (by omega)) _
  constructor
  · have h := rankBinary_correct (fun j => upperOkQ I (qAt ts i - qAt ts j)) 0 (i + 1)
      (fun a b _ hab hb ha => (upperOkQ_iff ..).2 (upperOk_anti I
        (by exact_mod_cast monoD a b hab (by omega)) ((upperOkQ_iff ..).1 ha))) j (by omega) (by omega)
    simpa only [not_lt, Bool.not_eq_false] using not_congr h
  · rw [rankBinary_correct _ 0 (i + 1) _ j (by omega) (by omega)]
    · simp
    · intro a b _ hab hb ha
      by_contra hn
      have hb' : lowerOkQ I (qAt ts i - qAt ts b) = true := by simpa using hn
      have ha' := (lowerOkQ_iff _ _).2 (lowerOk_mono I
        (by exact_mod_cast monoD a b hab (by omega)) ((lowerOkQ_iff ..).1 hb'))
      simp [ha'] at ha

private theorem shifted_rank (ts : Array ℚ) (a : ℚ) (rightFirst : Bool)
    (hm : MonotoneTimes ts) (i j : Nat) (hi : i < ts.size) (hj : j < ts.size) :
    j < (mergeRanks rightFirst ts (shifted ts a))[i]! ↔
      (if rightFirst then qAt ts j < qAt ts i - a else qAt ts j ≤ qAt ts i - a) := by
  let i' : Fin (shifted ts a).size := ⟨i, by simpa only [shifted_size] using hi⟩
  let j' : Fin ts.size := ⟨j, hj⟩
  have h := mergeRanks_correct rightFirst ts (shifted ts a) hm (shifted_mono ts a hm) j' i'
  simpa only [← qAt_get, show qAt (shifted ts a) i' = qAt ts i - a from shifted_qAt ts a i hi] using h

private theorem bounds_merge_correct (ts : Array ℚ) (I : RV.Interval)
    (hm : MonotoneTimes ts) : BoundsCorrect ts I (computeBoundsMerge ts I) := by
  refine ⟨by simp [computeBoundsMerge], ?_⟩
  intro i j hi hj
  have hj' : j < ts.size := Nat.lt_of_le_of_lt hj hi
  have ho : i < (computeBoundsMerge ts I).size := by simpa [computeBoundsMerge] using hi
  rw [getElem!_pos (computeBoundsMerge ts I) i ho]
  simp only [computeBoundsMerge, Array.getElem_ofFn, Nat.lt_min]
  constructor
  · rw [← not_lt, Nat.lt_min, and_iff_right (by omega : j < i + 1)]
    cases hr : I.right with
    | infinite =>
      have hz : i < (Array.replicate ts.size (0 : Nat)).size := by simpa
      simp [upperOkQ, hr, getElem!_pos (Array.replicate ts.size (0 : Nat)) i hz]
    | finite u =>
      rw [shifted_rank ts u _ hm i j hi hj']
      cases hs : I.rightOpen <;>
        simp [upperOkQ, hr, hs, not_lt, not_le, sub_lt_iff_lt_add, add_comm]
  · rw [and_iff_right (by omega : j < i + 1), shifted_rank ts I.left _ hm i j hi hj']
    cases hs : I.leftOpen <;>
      simp [lowerOkQ, hs, le_sub_iff_add_le, lt_sub_iff_add_lt, add_comm]

private theorem bounds_bsearch_stop (ts : Array ℚ) (I : RV.Interval) (i : Nat)
    (hi : i < ts.size) : (computeBoundsBSearch ts I)[i]!.2 ≤ i + 1 := by
  have ho : i < (computeBoundsBSearch ts I).size := by simpa [computeBoundsBSearch] using hi
  rw [getElem!_pos (computeBoundsBSearch ts I) i ho]
  simp only [computeBoundsBSearch, Array.getElem_ofFn]
  simpa only [Nat.zero_add] using
    (rankBinary_bounds (fun j => !lowerOkQ I (qAt ts i - qAt ts j)) 0 (i + 1)).2

private theorem bounds_merge_stop (ts : Array ℚ) (I : RV.Interval) (i : Nat)
    (hi : i < ts.size) : (computeBoundsMerge ts I)[i]!.2 ≤ i + 1 := by
  have ho : i < (computeBoundsMerge ts I).size := by simpa [computeBoundsMerge] using hi
  rw [getElem!_pos (computeBoundsMerge ts I) i ho]
  simp only [computeBoundsMerge, Array.getElem_ofFn]
  exact Nat.min_le_left ..

private def flipIndex (n i : Nat) : Nat := n - 1 - i

private theorem flip_lt {n i : Nat} (hi : i < n) : flipIndex n i < n := by
  unfold flipIndex
  omega

private theorem flip_flip {n i : Nat} (hi : i < n) : flipIndex n (flipIndex n i) = i := by
  unfold flipIndex
  omega

private def reverseMap (f : α → β) (xs : Array α) : Array β :=
  Array.ofFn fun i : Fin xs.size => f (xs[flipIndex xs.size i.val]'(flip_lt i.isLt))

@[simp] private theorem reverseMap_size (f : α → β) (xs : Array α) :
    (reverseMap f xs).size = xs.size := by simp [reverseMap]

private theorem reverseMap_at (f : α → β) (xs : Array α) (i : Nat) (hi : i < xs.size) :
    (reverseMap f xs)[i]'(by simpa using hi) = f (xs[flipIndex xs.size i]'(flip_lt hi)) := by
  simp [reverseMap]

private theorem qAt_reverse (ts : Array ℚ) (i : Nat) (hi : i < ts.size) :
    qAt (reverseMap Neg.neg ts) i = -qAt ts (flipIndex ts.size i) := by
  rw [show qAt (reverseMap Neg.neg ts) i = (reverseMap Neg.neg ts)[i]'(by simpa using hi) from
    qAt_get _ ⟨i, by simpa using hi⟩, reverseMap_at _ _ i hi]
  exact congrArg Neg.neg (qAt_get _ ⟨_, flip_lt hi⟩).symm

private theorem bAt_reverse (xs : Array Bool) (i : Nat) (hi : i < xs.size) :
    bAt (reverseMap id xs) i = bAt xs (flipIndex xs.size i) := by
  have h : i < (reverseMap id xs).size := by simpa using hi
  simp only [bAt, Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem (flip_lt hi), Option.getD_some]
  exact reverseMap_at _ _ i hi

private theorem reversed_mono (ts : Array ℚ) (hm : MonotoneTimes ts) :
    MonotoneTimes (reverseMap Neg.neg ts) := by
  intro i j hij
  have hi : i.val < ts.size := by simpa using i.isLt
  have hj : j.val < ts.size := by simpa using j.isLt
  change (reverseMap Neg.neg ts)[i] ≤ (reverseMap Neg.neg ts)[j]
  rw [← qAt_get, ← qAt_get, qAt_reverse ts i hi, qAt_reverse ts j hj, neg_le_neg_iff]
  exact qAt_mono hm (by unfold flipIndex; change i.val ≤ j.val at hij; omega) (flip_lt hi)

private theorem sinceSpec_reverse_iff (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (hθ : θ.size = ts.size) (hη : η.size = ts.size) (i : Nat) (hi : i < ts.size) :
    sinceSpec (reverseMap Neg.neg ts) (reverseMap id θ) (reverseMap id η) I
      (flipIndex ts.size i) ↔ untilSpec ts θ η I i := by
  have ht := flip_lt hi
  have hh (j k : Nat) (hj : j < ts.size) (hk : k < ts.size) :
      j ≤ k ↔ flipIndex ts.size k ≤ flipIndex ts.size j := by unfold flipIndex; omega
  have hθAt (k : Nat) (hk : k < ts.size) :
      bAt (reverseMap id θ) k = bAt θ (flipIndex ts.size k) := by
    rw [bAt_reverse θ k (by omega), hθ]
  have hηAt (k : Nat) (hk : k < ts.size) :
      bAt (reverseMap id η) k = bAt η (flipIndex ts.size k) := by
    rw [bAt_reverse η k (by omega), hη]
  have hdAt (k : Nat) (hk : k < ts.size) :
      qAt (reverseMap Neg.neg ts) (flipIndex ts.size i) - qAt (reverseMap Neg.neg ts) k =
        qAt ts (flipIndex ts.size k) - qAt ts i := by
    rw [qAt_reverse ts (flipIndex ts.size i) ht, qAt_reverse ts k hk, flip_flip hi]
    ring
  constructor
  · rintro ⟨j, hji, hj, hd, he, hg⟩
    rw [reverseMap_size] at hj
    refine ⟨flipIndex ts.size j, (hh i (flipIndex ts.size j) hi (flip_lt hj)).2 (by simpa [flip_flip hj] using hji),
      flip_lt hj, by simpa only [hdAt j hj] using hd, by simpa only [hηAt j hj] using he, ?_⟩
    intro k hik hkj
    have hk : k < ts.size := Nat.lt_trans hkj (flip_lt hj)
    have hfk := flip_lt hk
    have hz := hg (flipIndex ts.size k)
      (by unfold flipIndex at hkj ⊢; omega) ((hh i k hi hk).1 hik)
    simpa only [hθAt _ hfk, flip_flip hk] using hz
  · rintro ⟨j, hij, hj, hd, he, hg⟩
    have hfj := flip_lt hj
    refine ⟨flipIndex ts.size j, (hh i j hi hj).1 hij, by simpa using hfj,
      by simpa only [hdAt _ hfj, flip_flip hj] using hd,
      by simpa only [hηAt _ hfj, flip_flip hj] using he, ?_⟩
    intro k hjk hki
    have hk : k < ts.size := Nat.lt_of_le_of_lt hki ht
    rw [hθAt k hk]
    apply hg
    · unfold flipIndex at hki ⊢
      omega
    · unfold flipIndex at hjk ⊢
      omega

/-- Use one-based witness codes, with zero representing an empty prefix. -/
private def witnessCode (xs : Array Bool) (want : Bool) (i : Nat) : Nat :=
  if bAt xs i = want then i + 1 else 0

/-- Greatest earlier or current index at which the requested bit occurred,
    encoded as `i + 1`; zero is the absent value. -/
@[no_expose] def prefixMax (n : Nat) (xs : Array Bool) (want : Bool) : Array Nat :=
  prefixMaxScan n (witnessCode xs want)

/-- Least later or current index having the requested bit. `none` represents
    an empty suffix. Internally the reversed indices use the same scan tree. -/
@[no_expose] def suffixMin (xs : Array Bool) (want : Bool) : Array (Option Nat) :=
  let result := prefixMax xs.size (reverseMap id xs) want
  Array.ofFn fun i : Fin xs.size =>
    let code := result[flipIndex xs.size i.val]!
    if code = 0 then none else some (xs.size - code)

private theorem prefixMax_gt (n : Nat) (xs : Array Bool) (want : Bool)
    (i k : Nat) (hi : i < n) :
    k < (prefixMax n xs want)[i]! ↔ ∃ j, j ≤ i ∧ k ≤ j ∧ bAt xs j = want := by
  unfold prefixMax
  rw [prefixMaxScan_correct n (witnessCode xs want) i k hi]
  simp only [witnessCode]
  constructor
  · rintro ⟨j, hji, hc⟩
    split at hc
    · rename_i h
      exact ⟨j, hji, by omega, h⟩
    · omega
  · rintro ⟨j, hji, hkj, hb⟩
    exact ⟨j, hji, by simp [hb, show k < j + 1 by omega]⟩

@[no_expose] private def evalSince (ts : Array ℚ) (θ η : Array Bool)
    (bounds : ScanBounds) : Array Bool :=
  let bad := prefixMax ts.size θ false
  let good := prefixMax ts.size η true
  Array.ofFn fun i : Fin ts.size =>
    let (lo, stop) := bounds[i.val]!
    if lo < stop ∧ stop ≤ i.val + 1 then
      let a := good[stop - 1]!
      decide (lo < a ∧ bad[i.val]! ≤ a)
    else false

private theorem evalSince_size (ts : Array ℚ) (θ η : Array Bool) (bounds : ScanBounds) :
    (evalSince ts θ η bounds).size = ts.size := by simp [evalSince]

private theorem evalSince_correct (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (bounds : ScanBounds) (hb : BoundsCorrect ts I bounds)
    (hstop : ∀ i < ts.size, bounds[i]!.2 ≤ i + 1) (i : Nat) (hi : i < ts.size) :
    (evalSince ts θ η bounds)[i]! = true ↔ sinceSpec ts θ η I i := by
  let lo := bounds[i]!.1
  let stop := bounds[i]!.2
  let a := (prefixMax ts.size η true)[stop - 1]!
  let z := (prefixMax ts.size θ false)[i]!
  have he : i < (evalSince ts θ η bounds).size := by rw [evalSince_size]; exact hi
  have hs := hstop i hi
  change stop ≤ i + 1 at hs
  rw [getElem!_pos (evalSince ts θ η bounds) i he]
  simp only [evalSince, Array.getElem_ofFn]
  change (if lo < stop ∧ stop ≤ i + 1 then decide (lo < a ∧ z ≤ a) else false) = true ↔ _
  have hwin (j : Nat) (hj : j ≤ i) :
      containsQ I (qAt ts i - qAt ts j) = true ↔ lo ≤ j ∧ j < stop := by
    obtain ⟨hu, hl⟩ := hb.2 i j hi hj
    simp only [containsQ, Bool.and_eq_true]
    exact and_comm.trans (and_congr hu.symm hl.symm)
  have hscan (hpos : 0 < stop) (k : Nat) :
      k < a ↔ ∃ j, j < stop ∧ k ≤ j ∧ bAt η j = true := by
    rw [prefixMax_gt ts.size η true (stop - 1) k (by omega)]
    exact exists_congr fun j => and_congr_left' (by omega)
  have hbad (k : Nat) : z ≤ k ↔ ∀ j, k ≤ j → j ≤ i → bAt θ j = true := by
    rw [← not_lt, prefixMax_gt ts.size θ false i k hi]
    constructor
    · intro hn j hkj hji
      cases hj : bAt θ j
      · exact (hn ⟨j, hji, hkj, hj⟩).elim
      · rfl
    · rintro h ⟨j, hji, hkj, hf⟩
      simp [h j hkj hji] at hf
  constructor
  · intro h
    split at h
    · rename_i hw
      have ha : lo < a ∧ z ≤ a := of_decide_eq_true h
      obtain ⟨j, hj, hj', hej⟩ := (hscan (by omega) (a - 1)).1 (by omega)
      have hja : j < a := by
        by_contra hn
        exact (Nat.lt_irrefl a ((hscan (by omega) a).2 ⟨j, hj, by omega, hej⟩)).elim
      have hji : j ≤ i := by omega
      have hja' : a = j + 1 := by omega
      refine ⟨j, hji, Nat.lt_of_le_of_lt hji hi, (hwin j hji).2 ⟨by omega, hj⟩, hej, ?_⟩
      exact fun k hjk hki => (hbad a).1 ha.2 k (by omega) hki
    · contradiction
  · rintro ⟨j, hji, _, hd, hej, hθ⟩
    obtain ⟨hlo, hj⟩ := (hwin j hji).1 hd
    have ha : j < a := (hscan (by omega) j).2 ⟨j, hj, by omega, hej⟩
    have hz : z ≤ a := (hbad a).2 fun k hak hki => hθ k (by omega) hki
    simp [show lo < stop by omega, hs, show lo < a by omega, hz]

@[no_expose] def parallelSince (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) : Array Bool :=
  evalSince ts θ η (computeBoundsMerge ts I)

@[no_expose] def parallelSinceBSearch (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) : Array Bool :=
  evalSince ts θ η (computeBoundsBSearch ts I)

/-- The order reversal conjugates the two inclusive prefix-max scans to
    inclusive suffix-min scans. Negation preserves the timestamp differences. -/
@[no_expose] def parallelUntil (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) : Array Bool :=
  reverseMap id (parallelSince (reverseMap Neg.neg ts) (reverseMap id θ) (reverseMap id η) I)

@[no_expose] def parallelUntilBSearch (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) : Array Bool :=
  reverseMap id (parallelSinceBSearch (reverseMap Neg.neg ts) (reverseMap id θ) (reverseMap id η) I)

theorem parallelSince_length (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) :
    (parallelSince ts θ η I).size = ts.size := by rw [parallelSince, evalSince_size]

theorem parallelUntil_length (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval) :
    (parallelUntil ts θ η I).size = ts.size := by
  rw [parallelUntil, reverseMap_size, parallelSince_length, reverseMap_size]

theorem parallelSince_correct (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (_hθ : θ.size = ts.size) (_hη : η.size = ts.size) (hm : MonotoneTimes ts)
    (_hI : I.WellFormed) (i : Nat) (hi : i < ts.size) :
    (parallelSince ts θ η I)[i]! = true ↔ sinceSpec ts θ η I i := by
  rw [parallelSince]
  exact evalSince_correct ts θ η I _ (bounds_merge_correct ts I hm) (bounds_merge_stop ts I) i hi

theorem parallelSinceBSearch_correct (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (hm : MonotoneTimes ts) (i : Nat) (hi : i < ts.size) :
    (parallelSinceBSearch ts θ η I)[i]! = true ↔ sinceSpec ts θ η I i := by
  rw [parallelSinceBSearch]
  exact evalSince_correct ts θ η I _ (bounds_bsearch_correct ts I hm) (bounds_bsearch_stop ts I) i hi

private theorem reverseMap_id_get! (xs : Array Bool) (i : Nat) (hi : i < xs.size) :
    (reverseMap id xs)[i]! = xs[flipIndex xs.size i]! := by
  have hr : i < (reverseMap id xs).size := by simpa using hi
  rw [getElem!_pos (reverseMap id xs) i hr, reverseMap_at id xs i hi,
    getElem!_pos xs (flipIndex xs.size i) (flip_lt hi)]
  rfl

theorem parallelUntil_correct (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (hθ : θ.size = ts.size) (hη : η.size = ts.size) (hm : MonotoneTimes ts)
    (hI : I.WellFormed) (i : Nat) (hi : i < ts.size) :
    (parallelUntil ts θ η I)[i]! = true ↔ untilSpec ts θ η I i := by
  let rt := reverseMap Neg.neg ts
  let rθ := reverseMap id θ
  let rη := reverseMap id η
  have heq : (parallelSince rt rθ rη I).size = ts.size := by
    rw [parallelSince_length, reverseMap_size]
  have he : i < (parallelSince rt rθ rη I).size := by omega
  change (reverseMap id (parallelSince rt rθ rη I))[i]! = true ↔ _
  rw [reverseMap_id_get! _ i he, heq]
  exact (parallelSince_correct rt rθ rη I (by simpa only [rt, rθ, reverseMap_size] using hθ)
    (by simpa only [rt, rη, reverseMap_size] using hη) (reversed_mono ts hm) hI _
    (by simpa only [rt, reverseMap_size] using flip_lt hi)).trans (sinceSpec_reverse_iff ts θ η I hθ hη i hi)

theorem parallelUntilBSearch_correct (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (hθ : θ.size = ts.size) (hη : η.size = ts.size) (hm : MonotoneTimes ts)
    (i : Nat) (hi : i < ts.size) :
    (parallelUntilBSearch ts θ η I)[i]! = true ↔ untilSpec ts θ η I i := by
  let rt := reverseMap Neg.neg ts
  let rθ := reverseMap id θ
  let rη := reverseMap id η
  have heq : (parallelSinceBSearch rt rθ rη I).size = ts.size := by
    rw [parallelSinceBSearch, evalSince_size, reverseMap_size]
  have he : i < (parallelSinceBSearch rt rθ rη I).size := by omega
  change (reverseMap id (parallelSinceBSearch rt rθ rη I))[i]! = true ↔ _
  rw [reverseMap_id_get! _ i he, heq]
  exact (parallelSinceBSearch_correct rt rθ rη I (reversed_mono ts hm) _
    (by simpa only [rt, reverseMap_size] using flip_lt hi)).trans (sinceSpec_reverse_iff ts θ η I hθ hη i hi)

private def mergeBoundsCost (ts : Array ℚ) (I : RV.Interval) : Cost :=
  let lo := match I.right with
    | .infinite => Cost.step ts.size 1
    | .finite u => (Cost.step ts.size 1).seq
        (mergeRanksWithCost (decide (I.rightOpen = RV.Openness.closed)) ts (shifted ts u)).2
  let hi := (Cost.step ts.size 1).seq
    (mergeRanksWithCost (decide (I.leftOpen = RV.Openness.open)) ts (shifted ts I.left)).2
  (lo.par hi).seq (Cost.step ts.size 1)

/-- Independent binary probes use at most `clog 2 (n+2)` comparisons each.
    Materializing queries and storing their output costs one unit per row. -/
private def bsearchBoundsCost (n : Nat) : Cost :=
  Cost.step (n * (2 * Nat.clog 2 (n + 2) + 1)) (Nat.clog 2 (n + 2) + 1)

private def witnessScansCost (n : Nat) (θ η : Array Bool) : Cost :=
  ((prefixMaxScanWithCost n (witnessCode θ false)).2.par
    (prefixMaxScanWithCost n (witnessCode η true)).2).seq (Cost.step n 1)

private def reverseInputsCost (ts : Array ℚ) (θ η : Array Bool) : Cost :=
  Cost.step (ts.size + θ.size + η.size) 1

@[no_expose] def parallelSinceMergeWithCost (ts : Array ℚ) (θ η : Array Bool)
    (I : RV.Interval) : Array Bool × Cost :=
  (parallelSince ts θ η I, (mergeBoundsCost ts I).seq (witnessScansCost ts.size θ η))

@[no_expose] def parallelUntilMergeWithCost (ts : Array ℚ) (θ η : Array Bool)
    (I : RV.Interval) : Array Bool × Cost :=
  let rev := parallelSinceMergeWithCost (reverseMap Neg.neg ts) (reverseMap id θ) (reverseMap id η) I
  (reverseMap id rev.1, ((reverseInputsCost ts θ η).seq rev.2).seq (Cost.step ts.size 1))

@[no_expose] def parallelUntilBSearchWithCost (ts : Array ℚ) (θ η : Array Bool)
    (I : RV.Interval) : Array Bool × Cost :=
  let body := (bsearchBoundsCost ts.size).seq
    (witnessScansCost ts.size (reverseMap id θ) (reverseMap id η))
  (parallelUntilBSearch ts θ η I, ((reverseInputsCost ts θ η).seq body).seq (Cost.step ts.size 1))

private theorem clog_double_le (n : Nat) :
    Nat.clog 2 (n + n + 2) ≤ Nat.clog 2 (n + 2) + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_succ]
  have := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
  omega

private theorem mergeBounds_cost (ts : Array ℚ) (I : RV.Interval) :
    (mergeBoundsCost ts I).work ≤ 37 * (ts.size + 1) ∧
    (mergeBoundsCost ts I).span ≤ 4 * (Nat.clog 2 (ts.size + 2) + 2) + 2 := by
  set n := ts.size
  have hcl := clog_double_le n
  have h (a : ℚ) (tie : Bool) :
      let c := (mergeRanksWithCost tie ts (shifted ts a)).2
      c.work ≤ 8 * (n + n + 1) ∧ c.span ≤ 4 * (Nat.clog 2 (n + n + 2) + 1) := by
    simpa only [shifted_size] using mergeRanks_work_span tie ts (shifted ts a)
  obtain ⟨hlw, hls⟩ := h I.left (decide (I.leftOpen = RV.Openness.open))
  unfold mergeBoundsCost
  cases hr : I.right with
  | infinite =>
    simp only [Cost.seq_work, Cost.par_work, Cost.step_work, Cost.seq_span,
      Cost.par_span, Cost.step_span]
    omega
  | finite u =>
    obtain ⟨hrw, hrs⟩ := h u (decide (I.rightOpen = RV.Openness.closed))
    simp only [Cost.seq_work, Cost.par_work, Cost.step_work, Cost.seq_span,
      Cost.par_span, Cost.step_span]
    have hb := max_le (by omega : 1 + (mergeRanksWithCost
          (decide (I.rightOpen = RV.Openness.closed)) ts (shifted ts u)).2.span ≤
            4 * (Nat.clog 2 (n + 2) + 2) + 1)
      (by omega : 1 + (mergeRanksWithCost (decide (I.leftOpen = RV.Openness.open))
          ts (shifted ts I.left)).2.span ≤ 4 * (Nat.clog 2 (n + 2) + 2) + 1)
    omega

private theorem witnessScans_cost (n : Nat) (θ η : Array Bool) :
    (witnessScansCost n θ η).work ≤ 11 * n ∧
    (witnessScansCost n θ η).span ≤ 2 * (Nat.clog 2 (n + 2) + 1) + 2 := by
  obtain ⟨hwθ, hsθ⟩ := prefixMaxScan_work_span n (witnessCode θ false)
  obtain ⟨hwη, hsη⟩ := prefixMaxScan_work_span n (witnessCode η true)
  have hc := Nat.clog_mono_right 2 (Nat.le_add_right n 2)
  have hm : max (prefixMaxScanWithCost n (witnessCode θ false)).2.span
      (prefixMaxScanWithCost n (witnessCode η true)).2.span ≤
        2 * (Nat.clog 2 (n + 2) + 1) + 1 := max_le (by omega) (by omega)
  simp only [witnessScansCost, Cost.seq_work, Cost.par_work, Cost.step_work,
    Cost.seq_span, Cost.par_span, Cost.step_span]
  omega

/-- Both merge evaluators have linear work and logarithmic span, measured in
    indexed reads/writes, Boolean tests, and unit-cost rational operations. -/
theorem parallelScan_merge_work_span (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (hθ : θ.size = ts.size) (hη : η.size = ts.size) :
    ∀ c ∈ [(parallelUntilMergeWithCost ts θ η I).2, (parallelSinceMergeWithCost ts θ η I).2],
      c.work ≤ 64 * (ts.size + 1) ∧ c.span ≤ 64 * (Nat.clog 2 (ts.size + 2) + 1) := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨hmw, hms⟩ := mergeBounds_cost (reverseMap Neg.neg ts) I
    obtain ⟨hsw, hss⟩ := witnessScans_cost ts.size (reverseMap id θ) (reverseMap id η)
    rw [reverseMap_size] at hmw hms
    simp only [parallelUntilMergeWithCost, parallelSinceMergeWithCost, reverseInputsCost,
      Cost.seq_work, Cost.step_work, Cost.seq_span, Cost.step_span, reverseMap_size, hθ, hη]
    omega
  · obtain ⟨hmw, hms⟩ := mergeBounds_cost ts I
    obtain ⟨hsw, hss⟩ := witnessScans_cost ts.size θ η
    simp only [parallelSinceMergeWithCost, Cost.seq_work, Cost.seq_span]
    omega

theorem parallelScan_bsearch_work_span (ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)
    (hθ : θ.size = ts.size) (hη : η.size = ts.size) :
    let c := (parallelUntilBSearchWithCost ts θ η I).2
    c.work ≤ 64 * (ts.size * (Nat.clog 2 (ts.size + 2) + 1) + 1) ∧
      c.span ≤ 64 * (Nat.clog 2 (ts.size + 2) + 1) := by
  obtain ⟨hw, hs⟩ := witnessScans_cost ts.size (reverseMap id θ) (reverseMap id η)
  simp only [parallelUntilBSearchWithCost, bsearchBoundsCost, reverseInputsCost, hθ, hη,
    Cost.seq_work, Cost.step_work, Cost.seq_span, Cost.step_span, Nat.mul_add, Nat.mul_one,
    Nat.mul_left_comm ts.size 2]
  omega

end CrvBlock4
