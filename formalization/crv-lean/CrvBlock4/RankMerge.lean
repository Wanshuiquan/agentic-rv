module

public import CrvBase
public import CrvBlock2

@[expose] public section

namespace CrvBlock4

open CRV

/-- Find the boundary of a false prefix in a half-open range. Each recursion
inspects one midpoint of the current nonempty range. -/
def rankBinary (p : Nat → Bool) (start : Nat) (len : Nat) : Nat :=
  if h : len = 0 then start else
    let k := len / 2
    if p (start + k) then rankBinary p start k
    else rankBinary p (start + k + 1) (len - (k + 1))
termination_by len
decreasing_by all_goals omega

theorem rankBinary_bounds (p : Nat → Bool) (start len : Nat) :
    start ≤ rankBinary p start len ∧ rankBinary p start len ≤ start + len := by
  induction len using Nat.strong_induction_on generalizing start with
  | ind len ih =>
    rw [rankBinary]
    split
    · omega
    · rename_i h
      dsimp only
      split
      · have hb := ih (len / 2) (by omega) start
        omega
      · have hb := ih (len - (len / 2 + 1)) (by omega) (start + len / 2 + 1)
        omega

theorem rankBinary_correct (p : Nat → Bool) (start len : Nat)
    (hm : ∀ i j, start ≤ i → i ≤ j → j < start + len → p i = true → p j = true)
    (i : Nat) (hi : start ≤ i) (hir : i < start + len) :
    i < rankBinary p start len ↔ p i = false := by
  induction len using Nat.strong_induction_on generalizing start with
  | ind len ih =>
    rw [rankBinary]
    split
    · omega
    · rename_i hz
      dsimp only
      split
      · rename_i hp
        by_cases hil : i < start + len / 2
        · apply ih (len / 2) (by omega) start _ hi hil
          exact fun a b ha hab hb => hm a b ha hab (by omega)
        · have hb := rankBinary_bounds p start (len / 2)
          have ht := hm (start + len / 2) i (by omega) (by omega) hir hp
          simp [show ¬ i < rankBinary p start (len / 2) by omega, ht]
      · rename_i hp
        by_cases hil : i < start + len / 2 + 1
        · have hb := rankBinary_bounds p (start + len / 2 + 1) (len - (len / 2 + 1))
          have hf : p i = false := by
            cases hi' : p i
            · rfl
            · exact (hp (hm i (start + len / 2) hi (by omega) (by omega) hi')).elim
          simp [show i < rankBinary p (start + len / 2 + 1) (len - (len / 2 + 1)) by omega, hf]
        · apply ih (len - (len / 2 + 1)) (by omega) (start + len / 2 + 1) _ (by omega) (by omega)
          exact fun a b ha hab hb => hm a b (by omega) hab (by omega)

/-- Is the left key ordered before the right key? The flag selects which side
wins ties. Bounds at every call are checked separately from the comparison. -/
private def before (rightFirst : Bool) (xs ys : Array ℚ) (i j : Nat) : Bool :=
  match xs[i]?, ys[j]? with
  | some x, some y => if rightFirst then decide (x < y) else decide (x ≤ y)
  | _, _ => false

private theorem before_iff (rightFirst : Bool) (xs ys : Array ℚ)
    (i : Fin xs.size) (j : Fin ys.size) :
    before rightFirst xs ys i j = true ↔ (if rightFirst then xs[i] < ys[j] else xs[i] ≤ ys[j]) := by
  cases rightFirst <;> simp [before, i.isLt, j.isLt]

private structure MergeOrder (p : Nat → Nat → Bool) (nx ny : Nat) : Prop where
  left : ∀ i i' j, i ≤ i' → i' < nx → j < ny → p i' j = true → p i j = true
  right : ∀ i j j', j ≤ j' → i < nx → j' < ny → p i j = true → p i j' = true

private theorem before_order (rightFirst : Bool) (xs ys : Array ℚ)
    (hx : Monotone (fun i : Fin xs.size => xs[i]))
    (hy : Monotone (fun j : Fin ys.size => ys[j])) :
    MergeOrder (before rightFirst xs ys) xs.size ys.size := by
  constructor
  · intro i i' j hij hi' hj hp
    have hi : i < xs.size := by omega
    have h := hx (a := ⟨i, hi⟩) (b := ⟨i', hi'⟩) hij
    change before rightFirst xs ys (⟨i', hi'⟩ : Fin xs.size) (⟨j, hj⟩ : Fin ys.size) = true at hp
    rw [before_iff] at hp
    change before rightFirst xs ys (⟨i, hi⟩ : Fin xs.size) (⟨j, hj⟩ : Fin ys.size) = true
    rw [before_iff]
    cases rightFirst <;> simp_all <;> linarith
  · intro i j j' hjj hi hj' hp
    have hj : j < ys.size := by omega
    have h := hy (a := ⟨j, hj⟩) (b := ⟨j', hj'⟩) hjj
    change before rightFirst xs ys (⟨i, hi⟩ : Fin xs.size) (⟨j, hj⟩ : Fin ys.size) = true at hp
    rw [before_iff] at hp
    change before rightFirst xs ys (⟨i, hi⟩ : Fin xs.size) (⟨j', hj'⟩ : Fin ys.size) = true
    rw [before_iff]
    cases rightFirst <;> simp_all <;> linarith

/-- A diagonal cut in the stable merge matrix at output rank `r`. -/
private def coRank (p : Nat → Nat → Bool) (nx ny r : Nat) : Nat :=
  let lo := r - ny
  let hi := min r nx
  rankBinary (fun a => !p a (r - a - 1)) lo (hi - lo)

/-- A cursor certifies that the two consumed prefixes precede both unconsumed
suffixes in the chosen stable interleaving. -/
private structure MergeCut (p : Nat → Nat → Bool) (nx ny a b : Nat) : Prop where
  left_le : a ≤ nx
  right_le : b ≤ ny
  left_first : ∀ i j, i < a → b ≤ j → j < ny → p i j = true
  right_first : ∀ i j, a ≤ i → i < nx → j < b → p i j = false

private theorem coRank_bounds (p : Nat → Nat → Bool) (nx ny r : Nat) (hr : r ≤ nx + ny) :
    r - ny ≤ coRank p nx ny r ∧ coRank p nx ny r ≤ min r nx := by
  have h := rankBinary_bounds (fun a => !p a (r - a - 1)) (r - ny) (min r nx - (r - ny))
  dsimp only [coRank]
  omega

private theorem coRank_cut {p : Nat → Nat → Bool} {nx ny r : Nat}
    (ho : MergeOrder p nx ny) (hr : r ≤ nx + ny) :
    MergeCut p nx ny (coRank p nx ny r) (r - coRank p nx ny r) := by
  let a := coRank p nx ny r
  let lo := r - ny
  let hi := min r nx
  have hlo : lo ≤ hi := by dsimp [lo, hi]; omega
  obtain ⟨ha₀, ha₁⟩ := coRank_bounds p nx ny r hr
  change lo ≤ a at ha₀
  change a ≤ hi at ha₁
  have har : a ≤ r := ha₁.trans (Nat.min_le_left ..)
  have han : a ≤ nx := ha₁.trans (Nat.min_le_right ..)
  have htest (i : Nat) (hli : lo ≤ i) (hih : i < hi) :
      i < a ↔ p i (r - i - 1) = true := by
    change i < rankBinary (fun a => !p a (r - a - 1)) lo (hi - lo) ↔ _
    rw [rankBinary_correct _ _ _ _ i hli (by omega)]
    · simp
    · intro u v hlu huv hv hp
      have hv' : v < hi := by omega
      have hvr : v < r := hv'.trans_le (Nat.min_le_left ..)
      have hvx : v < nx := hv'.trans_le (Nat.min_le_right ..)
      by_contra hn
      have htrue : p v (r - v - 1) = true := by simpa using hn
      have hvu : r - v - 1 ≤ r - u - 1 := by omega
      have huy : r - u - 1 < ny := by dsimp [lo] at hlu; omega
      have hu := ho.left u v (r - v - 1) huv hvx (by omega) htrue
      have hu' := ho.right u (r - v - 1) (r - u - 1) hvu (by omega) huy hu
      simp [hu'] at hp
  refine ⟨han, by dsimp [lo] at ha₀; omega, ?_, ?_⟩
  · intro i j hia hb hj
    change i < a at hia
    change r - a ≤ j at hb
    have hb' : r - a < ny := by omega
    have hprev : lo ≤ a - 1 := by dsimp [lo]; omega
    have hpr : a - 1 < hi := by omega
    have hpos : a - 1 < a := by omega
    have hc := (htest (a - 1) hprev hpr).1 hpos
    have heq : r - (a - 1) - 1 = r - a := by omega
    rw [heq] at hc
    exact ho.right i (r - a) j hb (by omega) hj
      (ho.left i (a - 1) (r - a) (by omega) (by omega) hb' hc)
  · intro i j hai hi' hj
    change a ≤ i at hai
    change j < r - a at hj
    have hlt : a < hi := by dsimp [hi]; omega
    cases hp : p i j with
    | false => rfl
    | true =>
      have hc := ho.left a i j hai hi' (by dsimp [lo] at ha₀; omega) hp
      have hc' := ho.right a j (r - a - 1) (by omega) (by omega)
        (by dsimp [lo] at ha₀; omega) hc
      exact (Nat.lt_irrefl a ((htest a ha₀ hlt).2 hc')).elim

private def takeLeft (p : Nat → Nat → Bool) (nx ny a b : Nat) : Bool :=
  decide (a < nx) && (decide (ny ≤ b) || p a b)

private theorem cut_step_left {p : Nat → Nat → Bool} {nx ny a b : Nat}
    (ho : MergeOrder p nx ny) (hc : MergeCut p nx ny a b)
    (h : takeLeft p nx ny a b = true) : MergeCut p nx ny (a + 1) b := by
  simp only [takeLeft, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨by omega, hc.right_le, ?_, ?_⟩
  · intro i j hi hj hjn
    by_cases hia : i < a
    · exact hc.left_first i j hia hj hjn
    · have hia' : i = a := by omega
      subst i
      rcases h.2 with hb | hp
      · omega
      · exact ho.right a b j hj h.1 hjn hp
  · intro i j hi hin hj
    exact hc.right_first i j (by omega) hin hj

private theorem cut_step_right {p : Nat → Nat → Bool} {nx ny a b : Nat}
    (ho : MergeOrder p nx ny) (hc : MergeCut p nx ny a b) (hr : a + b < nx + ny)
    (h : takeLeft p nx ny a b = false) : MergeCut p nx ny a (b + 1) := by
  have ha := hc.left_le
  have hb := hc.right_le
  have hb' : b < ny := by
    by_contra hn
    have hl : a < nx := by omega
    simp [takeLeft, hl, show ny ≤ b by omega] at h
  refine ⟨ha, by omega, ?_, ?_⟩
  · intro i j hi hj hjn
    exact hc.left_first i j hi (by omega) hjn
  · intro i j hi hin hj
    by_cases hjb : j < b
    · exact hc.right_first i j hi hin hjb
    · have hjb' : j = b := by omega
      subst j
      cases hp : p i b with
      | false => rfl
      | true =>
        have hp' := ho.left a i b hi hin hb' hp
        have ha' : a < nx := by omega
        simp [takeLeft, ha', hp'] at h

private theorem cut_unique_left {p : Nat → Nat → Bool} {nx ny a b a' b' : Nat}
    (hc : MergeCut p nx ny a b) (hc' : MergeCut p nx ny a' b')
    (hs : a + b = a' + b') : a = a' := by
  have ha := hc.left_le
  have hb := hc.right_le
  have ha' := hc'.left_le
  have hb' := hc'.right_le
  rcases lt_trichotomy a a' with h | h | h
  · have hf := hc.right_first a b' (by omega) (by omega) (by omega)
    have ht := hc'.left_first a b' h (by omega) (by omega)
    simp [hf] at ht
  · exact h
  · have hf := hc'.right_first a' b (by omega) (by omega) (by omega)
    have ht := hc.left_first a' b h (by omega) (by omega)
    simp [hf] at ht

/-- Merge a block of `count` output ranks. A right entry emits its input index
and the exact number of left entries before it. Left entries emit no write. -/
private def chunkWrites (p : Nat → Nat → Bool) (nx ny : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | count + 1, a, b =>
      if takeLeft p nx ny a b then chunkWrites p nx ny count (a + 1) b
      else (b, a) :: chunkWrites p nx ny count a (b + 1)

private def scatter (ranks : Array Nat) (writes : List (Nat × Nat)) : Array Nat :=
  writes.foldl (fun out (j, a) => out.set! j a) ranks

private def RanksThrough (p : Nat → Nat → Bool) (nx ny b : Nat) (ranks : Array Nat) : Prop :=
  ranks.size = ny ∧
  ∀ j, j < b → ranks[j]! ≤ nx ∧ ∀ i, i < nx → (i < ranks[j]! ↔ p i j = true)

private theorem scatter_chunk {p : Nat → Nat → Bool} {nx ny : Nat}
    (ho : MergeOrder p nx ny) (count a b : Nat) (ranks : Array Nat)
    (hc : MergeCut p nx ny a b) (hr : a + b + count ≤ nx + ny)
    (hout : RanksThrough p nx ny b ranks) :
    ∃ a' b', a' + b' = a + b + count ∧ MergeCut p nx ny a' b' ∧
      RanksThrough p nx ny b' (scatter ranks (chunkWrites p nx ny count a b)) := by
  induction count generalizing a b ranks with
  | zero => exact ⟨a, b, by omega, hc, hout⟩
  | succ count ih =>
    rw [chunkWrites]
    split
    · rename_i h
      obtain ⟨a', b', hs, hc', hout'⟩ := ih (a + 1) b ranks (cut_step_left ho hc h)
        (by omega) hout
      exact ⟨a', b', by omega, hc', hout'⟩
    · rename_i h
      have hf : takeLeft p nx ny a b = false := by simpa using h
      have hnext := cut_step_right ho hc (by omega) hf
      have hb : b < ny := by have := hnext.right_le; omega
      have hbout : b < ranks.size := by rw [hout.1]; exact hb
      have houtCreate : RanksThrough p nx ny (b + 1) (ranks.set! b a) := by
        refine ⟨(Array.size_set! ..).trans hout.1, ?_⟩
        intro j hj
        by_cases he : b = j
        · subst j
          rw [Array.getElem!_set!_self _ _ _ hbout]
          refine ⟨hc.left_le, ?_⟩
          intro i hi
          constructor
          · intro hia
            exact hc.left_first i b hia (by omega) hb
          · intro ht
            by_contra hia
            have := hnext.right_first i b (by omega) hi (by omega)
            simp [ht] at this
        · rw [Array.getElem!_set!_ne _ _ _ _ he]
          exact hout.2 j (by omega)
      change ∃ a' b', a' + b' = a + b + (count + 1) ∧ MergeCut p nx ny a' b' ∧
        RanksThrough p nx ny b' (scatter (ranks.set! b a) (chunkWrites p nx ny count a (b + 1)))
      obtain ⟨a', b', hs, hc', hout'⟩ := ih a (b + 1) (ranks.set! b a) hnext (by omega) houtCreate
      exact ⟨a', b', by omega, hc', hout'⟩

private def writeBlock (p : Nat → Nat → Bool) (nx ny width r : Nat) : List (Nat × Nat) :=
  let a := coRank p nx ny r
  chunkWrites p nx ny (min width (nx + ny - r)) a (r - a)

private def blockWidth (nx ny : Nat) : Nat := Nat.clog 2 (nx + ny + 2)
private def blockCount (nx ny w : Nat) : Nat := (nx + ny + w - 1) / w

/-- Compute the stable ranks of all right keys. The partition searches and
bounded merge blocks are independent. Scatter writes target distinct right
indices on sorted inputs. The pure Lean evaluator commits them in block order. -/
@[no_expose] def mergeRanks (rightFirst : Bool) (xs ys : Array ℚ) : Array Nat :=
  let width := blockWidth xs.size ys.size
  let count := blockCount xs.size ys.size width
  (List.range count).foldl (fun out j =>
    scatter out (writeBlock (before rightFirst xs ys) xs.size ys.size width (j * width)))
    (Array.replicate ys.size 0)

private theorem scatter_size (out : Array Nat) (writes : List (Nat × Nat)) :
    (scatter out writes).size = out.size := by
  induction writes generalizing out with
  | nil => rfl
  | cons w ws ih => exact (ih (out.set! w.1 w.2)).trans (Array.size_set! ..)

theorem mergeRanks_length (rightFirst : Bool) (xs ys : Array ℚ) :
    (mergeRanks rightFirst xs ys).size = ys.size := by
  dsimp only [mergeRanks]
  generalize blockWidth xs.size ys.size = width
  generalize List.range (blockCount xs.size ys.size width) = starts
  suffices h : ∀ (out : Array Nat), (starts.foldl (fun out j =>
      scatter out (writeBlock (before rightFirst xs ys) xs.size ys.size width (j * width))) out).size = out.size by
    rw [h, Array.size_replicate]
  induction starts with
  | nil => simp
  | cons j js ih =>
      intro out
      rw [List.foldl_cons, ih, scatter_size]

private theorem blockWidth_pos (nx ny : Nat) : 0 < blockWidth nx ny :=
  Nat.clog_pos (by decide) (by omega)

private theorem blocks_cover (nx ny w : Nat) (hw : 0 < w) : nx + ny ≤ blockCount nx ny w * w := by
  let n := nx + ny
  have h := Nat.mod_add_div (n + w - 1) w
  have hr := Nat.mod_lt (n + w - 1) hw
  change n ≤ ((n + w - 1) / w) * w
  rw [Nat.mul_comm]
  omega

private theorem mergeRanks_through (rightFirst : Bool) (xs ys : Array ℚ)
    (hx : Monotone (fun i : Fin xs.size => xs[i]))
    (hy : Monotone (fun i : Fin ys.size => ys[i])) :
    RanksThrough (before rightFirst xs ys) xs.size ys.size ys.size (mergeRanks rightFirst xs ys) := by
  let nx := xs.size
  let ny := ys.size
  let p := before rightFirst xs ys
  let w := blockWidth nx ny
  let n := nx + ny
  let run (k : Nat) := (List.range k).foldl (fun out j =>
    scatter out (writeBlock p nx ny w (j * w))) (Array.replicate ny 0)
  have ho : MergeOrder p nx ny := before_order rightFirst xs ys hx hy
  have hrun (k : Nat) : ∃ a b, a + b = min (k * w) n ∧ MergeCut p nx ny a b ∧
      RanksThrough p nx ny b (run k) := by
    induction k with
    | zero =>
      refine ⟨0, 0, by simp, ⟨by omega, by omega, ?_, ?_⟩, ?_⟩
      · intro i j hi; omega
      · intro i j hi hix hj; omega
      · exact ⟨Array.size_replicate, fun j hj => by omega⟩
    | succ k ih =>
      obtain ⟨a, b, hs, hc, hout⟩ := ih
      unfold run at hout ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hn : n = nx + ny := rfl
      by_cases hr : k * w ≤ n
      · rw [Nat.min_eq_left hr] at hs
        have hc' := coRank_cut ho (r := k * w) (by omega)
        have ha' := hc'.left_le
        have hb' := hc'.right_le
        have hcap : coRank p nx ny (k * w) ≤ k * w :=
          (coRank_bounds p nx ny (k * w) (by omega)).2.trans (Nat.min_le_left ..)
        have haeq := cut_unique_left hc hc' (by omega)
        have hbeq : b = k * w - coRank p nx ny (k * w) := by omega
        have hwrite : writeBlock p nx ny w (k * w) = chunkWrites p nx ny
            (min w (nx + ny - k * w)) a b := by
          simp only [writeBlock, haeq, hbeq]
        rw [hwrite]
        obtain ⟨a', b', hs', hc'', hout'⟩ := scatter_chunk ho (min w (nx + ny - k * w))
          a b _ hc (by omega) hout
        refine ⟨a', b', ?_, hc'', hout'⟩
        rw [Nat.succ_mul]
        omega
      · have hz : min w (nx + ny - k * w) = 0 := by omega
        unfold writeBlock
        rw [hz, chunkWrites]
        refine ⟨a, b, ?_, hc, hout⟩
        rw [Nat.succ_mul]
        omega
  obtain ⟨a, b, hs, hc, hout⟩ := hrun (blockCount nx ny w)
  have hcover := blocks_cover nx ny w (blockWidth_pos nx ny)
  have ha := hc.left_le
  have hb := hc.right_le
  have hbeq : b = ny := by dsimp [n] at hs; omega
  rw [hbeq] at hout
  exact hout

theorem mergeRanks_le (rightFirst : Bool) (xs ys : Array ℚ)
    (hx : Monotone (fun i : Fin xs.size => xs[i]))
    (hy : Monotone (fun j : Fin ys.size => ys[j])) (j : Fin ys.size) :
    (mergeRanks rightFirst xs ys)[j.val]! ≤ xs.size :=
  ((mergeRanks_through rightFirst xs ys hx hy).2 j j.isLt).1

theorem mergeRanks_correct (rightFirst : Bool) (xs ys : Array ℚ)
    (hx : Monotone (fun i : Fin xs.size => xs[i]))
    (hy : Monotone (fun j : Fin ys.size => ys[j])) (i : Fin xs.size) (j : Fin ys.size) :
    i.val < (mergeRanks rightFirst xs ys)[j.val]! ↔
      (if rightFirst then xs[i] < ys[j] else xs[i] ≤ ys[j]) :=
  (((mergeRanks_through rightFirst xs ys hx hy).2 j j.isLt).2 i i.isLt).trans
    (before_iff rightFirst xs ys i j)

/-- The number of midpoint tests taken by `rankBinary`. -/
def rankBinaryComparisons (p : Nat → Bool) (start len : Nat) : Nat :=
  if h : len = 0 then 0 else
    let k := len / 2
    1 + if p (start + k) then rankBinaryComparisons p start k
      else rankBinaryComparisons p (start + k + 1) (len - (k + 1))
termination_by len
decreasing_by all_goals omega

theorem rankBinary_comparisons_le (p : Nat → Bool) (start len : Nat) :
    rankBinaryComparisons p start len ≤ Nat.clog 2 (len + 1) := by
  induction len using Nat.strong_induction_on generalizing start with
  | ind len ih =>
    rw [rankBinaryComparisons]
    split
    · omega
    · rename_i h
      rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < len + 1)]
      dsimp only
      split
      · have hb := ih (len / 2) (by omega) start
        have hl := Nat.clog_mono_right 2 (show len / 2 + 1 ≤ (len + 1 + 2 - 1) / 2 by omega)
        omega
      · have hb := ih (len - (len / 2 + 1)) (by omega) (start + len / 2 + 1)
        have hl := Nat.clog_mono_right 2
          (show len - (len / 2 + 1) + 1 ≤ (len + 1 + 2 - 1) / 2 by omega)
        omega

private theorem chunkWrites_length_le (p : Nat → Nat → Bool) (nx ny count a b : Nat) :
    (chunkWrites p nx ny count a b).length ≤ count := by
  induction count generalizing a b with
  | zero => simp [chunkWrites]
  | succ count ih =>
    rw [chunkWrites]
    split
    · exact (ih (a + 1) b).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih a (b + 1))

private theorem coRank_comparisons_le (p : Nat → Nat → Bool) (nx ny r : Nat) :
    rankBinaryComparisons (fun a => !p a (r - a - 1)) (r - ny) (min r nx - (r - ny))
      ≤ blockWidth nx ny := by
  exact (rankBinary_comparisons_le ..).trans
    (Nat.clog_mono_right 2 (by omega))

/-- Unit-cost schedule for initialization, block creation, co-ranking, local
merge and parallel scatter. A block charges at most `width` tests for its
co-rank, `width` merge iterations and `width` scatter writes. A balanced
fork tree adds at most one operation per block and one level per binary split. -/
@[no_expose] def mergeRanksWithCost (rightFirst : Bool) (xs ys : Array ℚ) : Array Nat × Cost :=
  let width := blockWidth xs.size ys.size
  let count := blockCount xs.size ys.size width
  (mergeRanks rightFirst xs ys,
    ⟨ys.size + count * (3 * width + 1) + 1, 3 * width + Nat.clog 2 count + 2⟩)

theorem mergeRanksWithCost_fst (rightFirst : Bool) (xs ys : Array ℚ) :
    (mergeRanksWithCost rightFirst xs ys).1 = mergeRanks rightFirst xs ys := by simp only [mergeRanksWithCost]

private theorem blockWidth_le (nx ny : Nat) : blockWidth nx ny ≤ nx + ny + 1 := by
  apply Nat.clog_le_of_le_pow
  exact Nat.lt_pow_self (n := nx + ny + 1) (by decide : 1 < 2)

private theorem blockCount_mul_le (nx ny w : Nat) :
    blockCount nx ny w * w ≤ nx + ny + w - 1 := by
  unfold blockCount
  exact Nat.div_mul_le_self ..

private theorem blockCount_le (nx ny w : Nat) (hw : 0 < w) : blockCount nx ny w ≤ nx + ny := by
  unfold blockCount
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hw).2
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
  have h := Nat.mul_le_mul_left (nx + ny) (show 1 ≤ w by omega)
  simp only [Nat.mul_one] at h
  omega

theorem mergeRanks_work_span (rightFirst : Bool) (xs ys : Array ℚ) :
    let c := (mergeRanksWithCost rightFirst xs ys).2
    c.work ≤ 8 * (xs.size + ys.size + 1) ∧
      c.span ≤ 4 * (Nat.clog 2 (xs.size + ys.size + 2) + 1) := by
  let nx := xs.size
  let ny := ys.size
  let w := blockWidth nx ny
  let k := blockCount nx ny w
  have hw := blockWidth_le nx ny
  have hk := blockCount_le nx ny w (blockWidth_pos ..)
  have hkw := blockCount_mul_le nx ny w
  have hcl : Nat.clog 2 k ≤ w := Nat.clog_mono_right 2 (hk.trans (by omega))
  change ny + k * (3 * w + 1) + 1 ≤ 8 * (nx + ny + 1) ∧
    3 * w + Nat.clog 2 k + 2 ≤ 4 * (w + 1)
  change w ≤ nx + ny + 1 at hw
  change k ≤ nx + ny at hk
  change k * w ≤ nx + ny + w - 1 at hkw
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm k 3 w]
  omega

end CrvBlock4
