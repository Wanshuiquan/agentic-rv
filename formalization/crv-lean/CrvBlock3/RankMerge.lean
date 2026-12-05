module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.ParallelRootSort
public import CrvBlock3.MergePartition

@[expose] public section

namespace CRV

private def rootAt (xs : Array ℚ) (i : Nat) : ℚ := xs[i]?.getD 0

private theorem rootAt_eq (xs : Array ℚ) (i : Nat) (h : i < xs.size) :
    rootAt xs i = xs[i] := by simp [rootAt, Array.getElem?_eq_getElem h]

private theorem rootAt_mono (xs : Array ℚ) (hs : xs.toList.Pairwise (· ≤ ·))
    {i j : Nat} (h : i ≤ j) (hj : j < xs.size) : rootAt xs i ≤ rootAt xs j := by
  obtain rfl | hij := h.eq_or_lt
  · exact le_rfl
  · rw [rootAt_eq xs i (hij.trans hj), rootAt_eq xs j hj]
    change xs.toList[i]'(by simpa using hij.trans hj) ≤ xs.toList[j]'(by simpa using hj)
    exact hs.rel_getElem_of_lt _ _ hij

private def cutGood (xs ys : Array ℚ) (k i : Nat) : Bool :=
  if i < k - ys.size then false
  else if min k xs.size ≤ i then true
  else decide (rootAt ys (k - i - 1) ≤ rootAt xs i)

private theorem cutGood_mono (xs ys : Array ℚ) (hx : xs.toList.Pairwise (· ≤ ·))
    (hy : ys.toList.Pairwise (· ≤ ·)) (k : Nat) :
    ∀ ⦃i j : Nat⦄, i ≤ j → cutGood xs ys k i = true → cutGood xs ys k j = true := by
  intro i j hij hp
  have hilo : ¬ i < k - ys.size := by
    intro h
    simp [cutGood, h] at hp
  have hjlo : ¬ j < k - ys.size := by omega
  by_cases hjhi : min k xs.size ≤ j
  · simp [cutGood, hjlo, hjhi]
  · have hihi : ¬ min k xs.size ≤ i := by omega
    simp only [cutGood, ite_eq_right hilo, ite_eq_right hihi, decide_eq_true_eq] at hp
    simp only [cutGood, ite_eq_right hjlo, ite_eq_right hjhi, decide_eq_true_eq]
    have hjk : j < k := by omega
    have hij' : k - j - 1 ≤ k - i - 1 := by omega
    have hyi : k - i - 1 < ys.size := by omega
    have hxj : j < xs.size := by omega
    exact (rootAt_mono ys hy hij' hyi).trans (hp.trans (rootAt_mono xs hx hij hxj))

private def cutSearch (xs ys : Array ℚ) (k : Nat) : Nat × Nat :=
  firstTrueWithProbes (cutGood xs ys k) (k - ys.size) (min k xs.size - (k - ys.size))

private abbrev leftCut (xs ys : Array ℚ) (k : Nat) : Nat := (cutSearch xs ys k).1

private theorem cutSearch_spec (xs ys : Array ℚ) (hx : xs.toList.Pairwise (· ≤ ·))
    (hy : ys.toList.Pairwise (· ≤ ·)) (k : Nat) (hk : k < xs.size + ys.size) :
    let i := leftCut xs ys k
    k - ys.size ≤ i ∧ i ≤ min k xs.size ∧ cutGood xs ys k i = true ∧
      (k - ys.size < i → cutGood xs ys k (i - 1) = false) := by
  dsimp only [leftCut, cutSearch]
  rw [firstTrueWithProbes_fst]
  let start := k - ys.size
  let stop := min k xs.size
  have hs : start ≤ stop := by dsimp [start, stop]; omega
  have hsum : start + (stop - start) = stop := by omega
  obtain ⟨hl, hh⟩ := firstTrue_bounds (cutGood xs ys k) start (stop - start)
  obtain ⟨hit, earlier⟩ := firstTrue_spec (cutGood xs ys k) start (stop - start)
    (cutGood_mono xs ys hx hy k)
  rw [hsum] at hh hit
  refine ⟨hl, hh, ?_, ?_⟩
  · obtain he | he := hh.eq_or_lt
    · rw [he]
      have h₀ : ¬ stop < k - ys.size := by omega
      simp [cutGood, h₀, stop]
    · exact hit he
  · intro h
    change start < firstTrue (cutGood xs ys k) start (stop - start) at h
    change cutGood xs ys k (firstTrue (cutGood xs ys k) start (stop - start) - 1) = false
    exact earlier _ (by omega) (by omega)

private theorem cut_cross (xs ys : Array ℚ) (hx : xs.toList.Pairwise (· ≤ ·))
    (hy : ys.toList.Pairwise (· ≤ ·)) (k : Nat) (hk : k < xs.size + ys.size) :
    let i := leftCut xs ys k
    let j := k - i
    i ≤ xs.size ∧ j ≤ ys.size ∧ i + j = k ∧
      (∀ a ∈ xs.toList.take i, ∀ b ∈ ys.toList.drop j, a ≤ b) ∧
      (∀ a ∈ ys.toList.take j, ∀ b ∈ xs.toList.drop i, a ≤ b) := by
  dsimp only
  let i := leftCut xs ys k
  let j := k - i
  obtain ⟨ilo, ihi, hi, hprev⟩ := cutSearch_spec xs ys hx hy k hk
  change k - ys.size ≤ i at ilo
  change i ≤ min k xs.size at ihi
  change cutGood xs ys k i = true at hi
  change (k - ys.size < i → cutGood xs ys k (i - 1) = false) at hprev
  change i ≤ xs.size ∧ j ≤ ys.size ∧ i + j = k ∧ _ ∧ _
  have jle : j ≤ ys.size := by dsimp [j]; omega
  have ile : i ≤ xs.size := by omega
  have hjk : i + j = k := by dsimp [j]; omega
  refine ⟨ile, jle, hjk, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨ai, hai, rfl⟩ := List.mem_take_iff_getElem.mp ha
    obtain ⟨bi, hbi, rfl⟩ := List.mem_drop_iff_getElem.mp hb
    simp only [Array.length_toList] at hai hbi
    have hi0 : k - ys.size < i := by omega
    have hp := hprev hi0
    have hp₁ : ¬ i - 1 < k - ys.size := by omega
    have hp₂ : ¬ min k xs.size ≤ i - 1 := by omega
    have hp₃ : k - (i - 1) - 1 = j := by omega
    have hab : rootAt xs (i - 1) ≤ rootAt ys j := by
      simp only [cutGood, ite_eq_right hp₁, ite_eq_right hp₂, hp₃, decide_eq_false_iff_not, not_le] at hp
      exact hp.le
    rw [Array.getElem_toList, Array.getElem_toList, ← rootAt_eq, ← rootAt_eq]
    exact (rootAt_mono xs hx (show ai ≤ i - 1 by omega) (by omega)).trans
      (hab.trans (rootAt_mono ys hy (show j ≤ j + bi by omega) (by omega)))
  · intro a ha b hb
    obtain ⟨ai, hai, rfl⟩ := List.mem_take_iff_getElem.mp ha
    obtain ⟨bi, hbi, rfl⟩ := List.mem_drop_iff_getElem.mp hb
    simp only [Array.length_toList] at hai hbi
    have hi₀ : ¬ i < k - ys.size := by omega
    have hi₁ : ¬ min k xs.size ≤ i := by omega
    have hab : rootAt ys (j - 1) ≤ rootAt xs i := by
      simpa only [cutGood, ite_eq_right hi₀, ite_eq_right hi₁, decide_eq_true_eq] using hi
    rw [Array.getElem_toList, Array.getElem_toList, ← rootAt_eq, ← rootAt_eq]
    exact (rootAt_mono ys hy (show ai ≤ j - 1 by omega) (by omega)).trans
      (hab.trans (rootAt_mono xs hx (show i ≤ i + bi by omega) (by omega)))

private def headMin : Option ℚ → Option ℚ → ℚ
  | none, none => 0
  | some a, none => a
  | none, some b => b
  | some a, some b => min a b

private def mergeList (xs ys : List ℚ) : List ℚ :=
  xs.merge ys (fun a b => decide (a ≤ b))

private theorem mergeList_head (xs ys : List ℚ) :
    (mergeList xs ys).head?.getD 0 = headMin xs.head? ys.head? := by
  cases xs with
  | nil => cases ys <;> simp [mergeList, headMin]
  | cons a xs =>
      cases ys with
      | nil => simp [mergeList, headMin]
      | cons b ys => simp [mergeList, List.cons_merge_cons, headMin, min_def]; split <;> simp_all

private def mergeLane (xs ys : Array ℚ) (k : Nat) : ℚ × Nat :=
  let cut := cutSearch xs ys k
  (headMin xs[cut.1]? ys[k - cut.1]?, cut.2)

private theorem mergeLane_fst (xs ys : Array ℚ) (hx : xs.toList.Pairwise (· ≤ ·))
    (hy : ys.toList.Pairwise (· ≤ ·)) (k : Nat) (hk : k < xs.size + ys.size) :
    (mergeLane xs ys k).1 = (mergeList xs.toList ys.toList)[k]?.getD 0 := by
  let i := leftCut xs ys k
  let j := k - i
  obtain ⟨hi, hj, hij, hab, hba⟩ := cut_cross xs ys hx hy k hk
  change i ≤ xs.size at hi
  change j ≤ ys.size at hj
  change i + j = k at hij
  have h₀ : (mergeList (xs.toList.take i) (ys.toList.take j)).length = k := by
    simpa [mergeList, List.length_take, Nat.min_eq_left hi, Nat.min_eq_left hj] using hij
  have hsplit : mergeList xs.toList ys.toList =
      mergeList (xs.toList.take i) (ys.toList.take j) ++
      mergeList (xs.toList.drop i) (ys.toList.drop j) := by
    exact merge_eq_merge_take_append_merge_drop hx hy hab hba
  rw [hsplit, List.getElem?_append_right (by rw [h₀]), h₀, Nat.sub_self]
  rw [← List.head?_eq_getElem?, mergeList_head]
  simp only [List.head?_drop, Array.getElem?_toList]
  rfl

/-- Independent indexed lanes write their results to distinct array positions.
Each lane uses one binary search and a final comparison of the two remaining heads.
The two projections account for total lane work and the maximum lane depth. -/
private def rankMerge (xs ys : Array ℚ) : Array ℚ × Cost :=
  let lanes : Array (ℚ × Nat) := Array.ofFn (n := xs.size + ys.size)
    (fun k => mergeLane xs ys k.val)
  let laneCosts := lanes.toList.map (fun lane => 16 * (lane.2 + 1))
  (lanes.map Prod.fst, ⟨laneCosts.sum, laneCosts.foldl max 0⟩)

private theorem rankMerge_size (xs ys : Array ℚ) :
    (rankMerge xs ys).1.size = xs.size + ys.size := by
  simp [rankMerge]

private theorem rankMerge_fst (xs ys : Array ℚ) (hx : xs.toList.Pairwise (· ≤ ·))
    (hy : ys.toList.Pairwise (· ≤ ·)) :
    (rankMerge xs ys).1.toList = mergeList xs.toList ys.toList := by
  have hh : (mergeList xs.toList ys.toList).length = xs.size + ys.size := by simp [mergeList]
  apply List.ext_getElem
  · rw [Array.length_toList, rankMerge_size, hh]
  · intro i h₁ h₂
    have hi : i < xs.size + ys.size := hh ▸ h₂
    have h := mergeLane_fst xs ys hx hy i hi
    rw [List.getElem?_eq_getElem h₂] at h
    simpa [rankMerge] using h

private theorem sum_le_length_mul (xs : List Nat) (b : Nat) (h : ∀ a ∈ xs, a ≤ b) :
    xs.sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ha := h a (by simp)
      have ht := ih (fun q hq => h q (by simp [hq]))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem foldl_max_le (xs : List Nat) (a b : Nat) (ha : a ≤ b)
    (h : ∀ x ∈ xs, x ≤ b) : xs.foldl max a ≤ b := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      exact ih (max a x) (max_le ha (h x (by simp))) (fun q hq => h q (by simp [hq]))

private theorem rankMerge_cost (xs ys : Array ℚ) (N : Nat) (hN : xs.size + ys.size ≤ N) :
    (rankMerge xs ys).2.work ≤ (xs.size + ys.size) * (16 * (Nat.clog 2 (N + 2) + 1)) ∧
    (rankMerge xs ys).2.span ≤ 16 * (Nat.clog 2 (N + 2) + 1) := by
  let lanes := Array.ofFn (n := xs.size + ys.size) (fun k => mergeLane xs ys k.val)
  let costs := lanes.toList.map (fun p => 16 * (p.2 + 1))
  let bound := 16 * (Nat.clog 2 (N + 2) + 1)
  have hc : ∀ a ∈ costs, a ≤ bound := by
    intro a ha
    obtain ⟨lane, hl, rfl⟩ := List.mem_map.mp ha
    have hl' : lane ∈ List.ofFn (fun k : Fin (xs.size + ys.size) => mergeLane xs ys k.val) := by
      simpa [lanes] using hl
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl'
    have h := firstTrueWithProbes_snd (cutGood xs ys k.val) (k.val - ys.size)
      (min k.val xs.size - (k.val - ys.size))
    have hm : min k.val xs.size - (k.val - ys.size) + 1 ≤ N + 2 := by omega
    have hh := Nat.clog_mono_right 2 hm
    change (mergeLane xs ys k.val).2 ≤ _ at h
    dsimp [bound]
    omega
  have hlen : costs.length = xs.size + ys.size := by simp [costs, lanes]
  change costs.sum ≤ _ ∧ costs.foldl max 0 ≤ _
  exact ⟨hlen ▸ sum_le_length_mul costs bound hc, foldl_max_le costs 0 bound (by omega) hc⟩

private def half (n : Nat) : Nat := (n + 1) / 2

private def leftHalf (xs : Array ℚ) : Array ℚ := xs.extract 0 (half xs.size)
private def rightHalf (xs : Array ℚ) : Array ℚ := xs.extract (half xs.size) xs.size

private theorem leftHalf_size (xs : Array ℚ) : (leftHalf xs).size = half xs.size := by
  have h : half xs.size ≤ xs.size := by unfold half; omega
  simp [leftHalf, Nat.min_eq_left h]

private theorem rightHalf_size (xs : Array ℚ) : (rightHalf xs).size = xs.size - half xs.size := by
  simp [rightHalf]

private theorem halves_size (xs : Array ℚ) : (leftHalf xs).size + (rightHalf xs).size = xs.size := by
  rw [leftHalf_size, rightHalf_size]
  unfold half
  omega

private theorem halves_toList (xs : Array ℚ) : (leftHalf xs).toList ++ (rightHalf xs).toList = xs.toList := by
  simp only [leftHalf, rightHalf, Array.toList_extract, List.extract_eq_take_drop,
    List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (l := xs.toList.drop (half xs.size))
    (i := xs.size - half xs.size) (by simp), List.take_append_drop]

private def rankSort : Nat → Array ℚ → Array ℚ × Cost
  | 0, xs => (xs, Cost.zero)
  | fuel + 1, xs =>
      if xs.size ≤ 1 then (xs, Cost.zero)
      else
        let a := rankSort fuel (leftHalf xs)
        let b := rankSort fuel (rightHalf xs)
        let mesh := rankMerge a.1 b.1
        (mesh.1, (Cost.step xs.size 1).seq ((a.2.par b.2).seq mesh.2))

private theorem rankSort_size (fuel : Nat) (xs : Array ℚ) :
    (rankSort fuel xs).1.size = xs.size := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
      rw [rankSort]
      split
      · rfl
      · exact (rankMerge_size ..).trans (by rw [ih, ih, halves_size])

private theorem mergeSort_eq_of_short (xs : List ℚ) (h : xs.length ≤ 1) :
    xs.mergeSort (fun a b => decide (a ≤ b)) = xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · simp
  · simp
  · simp at h

private theorem rankSort_fst (fuel : Nat) (xs : Array ℚ) (h : xs.size ≤ 2 ^ fuel) :
    (rankSort fuel xs).1.toList = xs.toList.mergeSort (fun a b => decide (a ≤ b)) := by
  induction fuel generalizing xs with
  | zero =>
      change xs.toList = _
      exact (mergeSort_eq_of_short _ (by simpa using h)).symm
  | succ fuel ih =>
      rw [rankSort]
      split
      · exact (mergeSort_eq_of_short _ (by simpa using ‹xs.size ≤ 1›)).symm
      · rw [pow_succ] at h
        have hl : (leftHalf xs).size ≤ 2 ^ fuel := by rw [leftHalf_size]; unfold half; omega
        have hr : (rightHalf xs).size ≤ 2 ^ fuel := by rw [rightHalf_size]; unfold half; omega
        have ha := ih (leftHalf xs) hl
        have hb := ih (rightHalf xs) hr
        have hsl : (rightHalf xs).toList.length ≤ (leftHalf xs).toList.length := by
          simp only [Array.length_toList, rightHalf_size, leftHalf_size, half]; omega
        have hsr : (leftHalf xs).toList.length ≤ (rightHalf xs).toList.length + 1 := by
          simp only [Array.length_toList, rightHalf_size, leftHalf_size, half]; omega
        have hs₁ : ((rankSort fuel (leftHalf xs)).1.toList).Pairwise (· ≤ ·) := by
          rw [ha]
          exact List.sortedLE_mergeSort.pairwise
        have hs₂ : ((rankSort fuel (rightHalf xs)).1.toList).Pairwise (· ≤ ·) := by
          rw [hb]
          exact List.sortedLE_mergeSort.pairwise
        change (rankMerge (rankSort fuel (leftHalf xs)).1 (rankSort fuel (rightHalf xs)).1).1.toList = _
        rw [rankMerge_fst _ _ hs₁ hs₂, ha, hb, ← halves_toList xs,
          List.mergeSort_append _ _ hsl hsr]
        rfl

private theorem rankSort_cost (fuel : Nat) (N : Nat) (xs : Array ℚ) (hN : xs.size ≤ N) :
    let l := Nat.clog 2 (N + 2) + 1
    (rankSort fuel xs).2.work ≤ xs.size * (fuel * (20 * l)) ∧
    (rankSort fuel xs).2.span ≤ fuel * (20 * l) := by
  dsimp only
  let l := Nat.clog 2 (N + 2) + 1
  have hl : 1 ≤ l := by dsimp [l]; omega
  induction fuel generalizing xs with
  | zero => simp [rankSort]
  | succ fuel ih =>
      rw [rankSort]
      split
      · simp
      · let a := leftHalf xs
        let b := rightHalf xs
        have hsum : a.size + b.size = xs.size := halves_size xs
        have hsa : a.size ≤ N := by omega
        have hsb : b.size ≤ N := by omega
        obtain ⟨wa, sa⟩ := ih a hsa
        obtain ⟨wb, sb⟩ := ih b hsb
        have hm : (rankSort fuel a).1.size + (rankSort fuel b).1.size = xs.size := by
          rw [rankSort_size, rankSort_size, hsum]
        obtain ⟨wm, sm⟩ := rankMerge_cost (rankSort fuel a).1 (rankSort fuel b).1 N (hm ▸ hN)
        rw [hm] at wm
        change _ ≤ xs.size * ((fuel + 1) * (20 * l)) ∧ _ ≤ (fuel + 1) * (20 * l)
        simp only [Cost.seq_work, Cost.step_work, Cost.par_work, Cost.seq_span,
          Cost.step_span, Cost.par_span, Nat.add_mul, Nat.one_mul]
        have hw : (rankSort fuel a).2.work + (rankSort fuel b).2.work ≤ xs.size * (fuel * (20 * l)) := by
          rw [← hsum, Nat.add_mul]
          exact Nat.add_le_add wa wb
        have hx : xs.size * (16 * l) ≤ xs.size * (19 * l) :=
          Nat.mul_le_mul_left _ (by omega)
        have hxl : xs.size ≤ xs.size * l := by
          simpa using Nat.mul_le_mul_left xs.size hl
        have hwork : xs.size + xs.size * (16 * l) ≤ xs.size * (20 * l) := by
          calc
            _ ≤ xs.size * l + xs.size * (19 * l) := Nat.add_le_add hxl hx
            _ = _ := by ring
        have hs := max_le sa sb
        change _ ≤ fuel * (20 * l) at hs
        change _ ≤ xs.size * (16 * l) at wm
        change _ ≤ 16 * l at sm
        change xs.size + ((rankSort fuel a).2.work + (rankSort fuel b).2.work +
            (rankMerge (rankSort fuel a).1 (rankSort fuel b).1).2.work) ≤
            xs.size * (fuel * (20 * l) + 20 * l) ∧
          1 + (max (rankSort fuel a).2.span (rankSort fuel b).2.span +
            (rankMerge (rankSort fuel a).1 (rankSort fuel b).1).2.span) ≤
            fuel * (20 * l) + 20 * l
        simp only [Nat.mul_add]
        exact ⟨by omega, by omega⟩

/-- Balanced merge sort with independent binary co-rank searches at each merge. -/
@[no_expose] def parallelRootSort (xs : Array ℚ) : Array ℚ × Cost :=
  rankSort (Nat.clog 2 xs.size) xs

theorem parallelRootSort_fst (xs : Array ℚ) :
    (parallelRootSort xs).1.toList = xs.toList.mergeSort (fun a b => decide (a ≤ b)) :=
  rankSort_fst _ _ (Nat.le_pow_clog (by decide) _)

theorem parallelRootSort_cost (xs : Array ℚ) :
    ∃ c : Nat, c = 20 ∧
      (parallelRootSort xs).2.work ≤
        c * xs.size * (Nat.clog 2 (xs.size + 2) + 1) ^ 2 ∧
      (parallelRootSort xs).2.span ≤ c * (Nat.clog 2 (xs.size + 2) + 1) ^ 2 := by
  let l := Nat.clog 2 (xs.size + 2) + 1
  have hf : Nat.clog 2 xs.size ≤ l :=
    (Nat.clog_mono_right 2 (by omega : xs.size ≤ xs.size + 2)).trans (Nat.le_succ _)
  have hn := Nat.mul_le_mul_right (20 * l) hf
  obtain ⟨hw, hs⟩ := rankSort_cost (Nat.clog 2 xs.size) xs.size xs le_rfl
  refine ⟨20, rfl, ?_, ?_⟩
  · calc
      _ ≤ xs.size * (Nat.clog 2 xs.size * (20 * l)) := hw
      _ ≤ xs.size * (l * (20 * l)) := Nat.mul_le_mul_left _ hn
      _ = 20 * xs.size * l ^ 2 := by ring
  · calc
      _ ≤ Nat.clog 2 xs.size * (20 * l) := hs
      _ ≤ l * (20 * l) := hn
      _ = 20 * l ^ 2 := by ring

end CRV
