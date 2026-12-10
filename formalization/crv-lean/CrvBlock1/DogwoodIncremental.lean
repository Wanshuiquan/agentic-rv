module

public import CrvBase
public import CrvBlock1.DogwoodBridge

@[expose] public section

namespace CRV.Dogwood

/-! # Incremental Sliding-Window Sum & Deduplicated Projection Monitors

Formalizes the stateful online monitors for `crv-dogwood` (§3.2–§3.3):
- `ExactSumWindow`: maintains an unclamped `runningSum : ℤ` across window entry/expiry and
  applies `clampI64` solely at the query output boundary (`[M-8]`), plus concrete
  counterexample `internal_clamp_unsound_example` showing internal clamping fails on expiry;
- `DedupWindow`: reference-counted sliding-window distinct count (`DedupCount`) and
  deduplicated sum (`DedupSum`) proved equivalent to `List.eraseDups` over `activeWindow`.
-/

/-- Active sliding window `[now - W, now]` over a timestamped event history. -/
def activeWindow {α : Type} (W now : ℤ) (hist : List (ℤ × α)) : List (ℤ × α) :=
  hist.filter (fun p => decide (now - W ≤ p.1 ∧ p.1 ≤ now))

private theorem activeWindow_advance {α : Type} (W prev : ℤ) (hist : List (ℤ × α))
    (e : ℤ × α) (hW : 0 ≤ W) (hnow : prev ≤ e.1) (hhist : ∀ x ∈ hist, x.1 ≤ prev) :
    activeWindow W e.1 (hist ++ [e]) =
      (activeWindow W prev hist).filter (fun p => decide (e.1 - W ≤ p.1)) ++ [e] := by
  unfold activeWindow
  rw [List.filter_append, List.filter_filter]
  have he : e.1 - W ≤ e.1 := by omega
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, he, le_refl, and_self, ite_true]
  congr 1
  apply List.filter_congr
  intro x hx
  have hxp : x.1 ≤ prev := hhist x hx
  have hxe : x.1 ≤ e.1 := hxp.trans hnow
  by_cases h : e.1 - W ≤ x.1
  · have hprev : prev - W ≤ x.1 := by omega
    simp [h, hxp, hxe, hprev]
  · simp [h]

private theorem dropWhile_lt_eq_filter_le {α : Type} (cut : ℤ) (xs : List (ℤ × α))
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    xs.dropWhile (fun p => decide (p.1 < cut)) = xs.filter (fun p => decide (cut ≤ p.1)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at hs
    by_cases h : a.1 < cut
    · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using not_le.mpr h)]
      simpa only [List.dropWhile_cons, h, decide_true, ite_true] using ih hs.2
    · have ha : cut ≤ a.1 := le_of_not_gt h
      have hxs : xs.filter (fun p => decide (cut ≤ p.1)) = xs :=
        List.filter_eq_self.2 fun b hb => decide_eq_true (ha.trans (hs.1 b hb))
      rw [List.filter_cons_of_pos (a := a) (decide_eq_true ha), hxs]
      simp only [List.dropWhile_cons, h, decide_false, Bool.false_eq_true, ite_false]

/-! ## Exact Unclamped Sliding-Window Sum (`[M-8]`) -/

/-- Sliding-window sum state retaining exact unclamped `runningSum` internally. -/
structure ExactSumWindow where
  fifo : List (ℤ × ℤ)
  runningSum : ℤ
  deriving DecidableEq, Repr

namespace ExactSumWindow

def empty : ExactSumWindow := ⟨[], 0⟩

def output (st : ExactSumWindow) : ℤ := clampI64 st.runningSum

def update (W : ℤ) (st : ExactSumWindow) (e : ℤ × ℤ) : ExactSumWindow :=
  let expired := st.fifo.takeWhile (fun p => decide (p.1 < e.1 - W))
  let kept := st.fifo.dropWhile (fun p => decide (p.1 < e.1 - W))
  let afterExpire := expired.foldl (fun acc p => acc - p.2) st.runningSum
  ⟨kept ++ [e], afterExpire + e.2⟩

def step (W : ℤ) (st : ExactSumWindow) (e : ℤ × ℤ) : ℤ × ExactSumWindow :=
  let next := update W st e
  (next.output, next)

def Invariant (W now : ℤ) (hist : List (ℤ × ℤ)) (st : ExactSumWindow) : Prop :=
  st.fifo = activeWindow W now hist ∧
  st.runningSum = (st.fifo.map Prod.snd).sum

@[simp] theorem empty_inv (W now : ℤ) : Invariant W now [] empty := by
  simp [Invariant, activeWindow, empty]

end ExactSumWindow

private theorem foldl_sub_eq (xs : List (ℤ × ℤ)) (s : ℤ) :
    xs.foldl (fun acc p => acc - p.2) s = s - (xs.map Prod.snd).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons p xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem exactSumWindow_inv_preserved (W prev : ℤ) (hist : List (ℤ × ℤ))
    (st : ExactSumWindow) (e : ℤ × ℤ)
    (hW : 0 ≤ W) (hnow : prev ≤ e.1)
    (hm : hist.Pairwise (fun a b => a.1 ≤ b.1))
    (hhist : ∀ x ∈ hist, x.1 ≤ prev)
    (h : ExactSumWindow.Invariant W prev hist st) :
    ExactSumWindow.Invariant W e.1 (hist ++ [e]) (ExactSumWindow.step W st e).2 := by
  rcases h with ⟨hfifo, hsum⟩
  let p := fun x : ℤ × ℤ => decide (x.1 < e.1 - W)
  let expired := st.fifo.takeWhile p
  let kept := st.fifo.dropWhile p
  have hsplit : expired ++ kept = st.fifo := List.takeWhile_append_dropWhile
  have hwinPair : (activeWindow W prev hist).Pairwise (fun a b => a.1 ≤ b.1) := hm.filter _
  have hfifoPair : st.fifo.Pairwise (fun a b => a.1 ≤ b.1) := hfifo ▸ hwinPair
  have hkept : kept = (activeWindow W prev hist).filter (fun x => decide (e.1 - W ≤ x.1)) := by
    simpa only [kept, p, hfifo] using dropWhile_lt_eq_filter_le (e.1 - W) st.fifo hfifoPair
  have hsumSplit : (st.fifo.map Prod.snd).sum =
      (expired.map Prod.snd).sum + (kept.map Prod.snd).sum := by
    rw [← hsplit, List.map_append, List.sum_append]
  have hnewFifo : kept ++ [e] = activeWindow W e.1 (hist ++ [e]) := by
    rw [hkept, activeWindow_advance W prev hist e hW hnow hhist]
  change ExactSumWindow.Invariant W e.1 (hist ++ [e]) (ExactSumWindow.update W st e)
  refine ⟨hnewFifo, ?_⟩
  change expired.foldl (fun acc x => acc - x.2) st.runningSum + e.2 =
    ((kept ++ [e]).map Prod.snd).sum
  rw [foldl_sub_eq, hsum, hsumSplit, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem exactSumWindow_step_correct (W prev : ℤ) (hist : List (ℤ × ℤ))
    (st : ExactSumWindow) (e : ℤ × ℤ)
    (hW : 0 ≤ W) (hnow : prev ≤ e.1)
    (hm : hist.Pairwise (fun a b => a.1 ≤ b.1))
    (hhist : ∀ x ∈ hist, x.1 ≤ prev)
    (h : ExactSumWindow.Invariant W prev hist st) :
    (ExactSumWindow.step W st e).1 =
      clampI64 ((activeWindow W e.1 (hist ++ [e])).map Prod.snd).sum := by
  have hinv := exactSumWindow_inv_preserved W prev hist st e hW hnow hm hhist h
  change (ExactSumWindow.update W st e).output = _
  have h1 : (ExactSumWindow.update W st e).fifo = activeWindow W e.1 (hist ++ [e]) := hinv.1
  have h2 : (ExactSumWindow.update W st e).runningSum =
      ((ExactSumWindow.update W st e).fifo.map Prod.snd).sum := hinv.2
  rw [ExactSumWindow.output, h2, h1]

/-- Faulty incremental sum that clamps internal state at every step (`[M-8]` anti-pattern). -/
def naiveClampedSumStep (W : ℤ) (st : ExactSumWindow) (e : ℤ × ℤ) : ℤ × ExactSumWindow :=
  let expired := st.fifo.takeWhile (fun p => decide (p.1 < e.1 - W))
  let kept := st.fifo.dropWhile (fun p => decide (p.1 < e.1 - W))
  let afterExpire := expired.foldl (fun acc p => clampI64 (acc - p.2)) st.runningSum
  let nextSum := clampI64 (afterExpire + e.2)
  (nextSum, ⟨kept ++ [e], nextSum⟩)

/-- Concrete counterexample demonstrating `[M-8]`: clamping internal `runningSum` at
    step 1 saturates to `i64Max`, corrupting subtraction when `(0, i64Max - 5)` expires at step 2
    (`5` instead of true clamped window sum `100`). -/
theorem internal_clamp_unsound_example :
    let W : ℤ := 1
    let e0 : ℤ × ℤ := (0, i64Max - 5)
    let e1 : ℤ × ℤ := (1, 100)
    let e2 : ℤ × ℤ := (2, 0)
    let st0 := (naiveClampedSumStep W ExactSumWindow.empty e0).2
    let st1 := (naiveClampedSumStep W st0 e1).2
    let faultyOut := (naiveClampedSumStep W st1 e2).1
    let exactOut := clampI64 ((activeWindow W e2.1 [e0, e1, e2]).map Prod.snd).sum
    faultyOut = 5 ∧ exactOut = 100 ∧ faultyOut ≠ exactOut := by
  simp only [naiveClampedSumStep, ExactSumWindow.empty, activeWindow, clampI64, i64Max, i64Min]
  decide

/-! ## Reference-Counted Deduplicated Sliding-Window `DedupCount` & `DedupSum` -/

abbrev RefCounts (κ : Type) := List (κ × Nat)

def refLookup {κ : Type} [BEq κ] (k : κ) : RefCounts κ → Nat
  | [] => 0
  | (y, n) :: xs => if k == y then n else refLookup k xs

def refAdjust {κ : Type} [BEq κ] (f : Nat → Nat) (k : κ) : RefCounts κ → RefCounts κ
  | [] =>
      let n := f 0
      if n = 0 then [] else [(k, n)]
  | (y, n) :: xs =>
      if k == y then
        let n' := f n
        if n' = 0 then xs else (y, n') :: xs
      else (y, n) :: refAdjust f k xs

def RefUnique {κ : Type} : RefCounts κ → Prop
  | [] => True
  | (k, _) :: xs => k ∉ xs.map Prod.fst ∧ RefUnique xs

def RefPositive {κ : Type} : RefCounts κ → Prop
  | [] => True
  | (_, n) :: xs => 0 < n ∧ RefPositive xs

private theorem mem_refAdjust_keys {κ : Type} [BEq κ] [LawfulBEq κ] {x z : κ}
    (f : Nat → Nat) (table : RefCounts κ)
    (h : z ∈ (refAdjust f x table).map Prod.fst) :
    z = x ∨ z ∈ table.map Prod.fst := by
  induction table with
  | nil =>
    by_cases hz : f 0 = 0
    · simp [refAdjust, hz] at h
    · exact Or.inl (by simpa [refAdjust, hz] using h)
  | cons p table ih =>
    obtain ⟨y, n⟩ := p
    cases hbeq : (x == y)
    · simp only [refAdjust, hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.mem_cons] at h ⊢
      rcases h with hz | hz
      · exact Or.inr (Or.inl hz)
      · exact (ih hz).imp id Or.inr
    · have hxy : x = y := eq_of_beq hbeq
      subst y
      by_cases hz : f n = 0
      · have ht : z ∈ table.map Prod.fst := by simpa [refAdjust, hz] using h
        exact Or.inr (List.mem_cons_of_mem _ ht)
      · simpa [refAdjust, hz] using Or.inr (a := z = x) h

private theorem refAdjust_unique {κ : Type} [BEq κ] [LawfulBEq κ] (f : Nat → Nat) (x : κ)
    (table : RefCounts κ) (hu : RefUnique table) : RefUnique (refAdjust f x table) := by
  induction table with
  | nil => by_cases h : f 0 = 0 <;> simp [RefUnique, refAdjust, h]
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    rcases hu with ⟨hy, ht⟩
    cases hbeq : (x == y)
    · have hxy : x ≠ y := ne_of_beq_false hbeq
      simp only [refAdjust, hbeq, Bool.false_eq_true, ↓reduceIte, RefUnique]
      refine ⟨fun hm => ?_, ih ht⟩
      rcases mem_refAdjust_keys f table hm with rfl | hm'
      · exact hxy rfl
      · exact hy hm'
    · have hxy : x = y := eq_of_beq hbeq
      subst x
      by_cases hz : f n = 0 <;> simp [RefUnique, refAdjust, hz, hy, ht]

private theorem refAdjust_positive {κ : Type} [BEq κ] [LawfulBEq κ] (f : Nat → Nat) (x : κ)
    (table : RefCounts κ) (hp : RefPositive table) : RefPositive (refAdjust f x table) := by
  induction table with
  | nil => by_cases h : f 0 = 0 <;> simp [RefPositive, refAdjust, h, Nat.pos_of_ne_zero]
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    rcases hp with ⟨hn, ht⟩
    cases hbeq : (x == y)
    · simp only [refAdjust, hbeq, Bool.false_eq_true, ↓reduceIte, RefPositive]
      exact ⟨hn, ih ht⟩
    · have hxy : x = y := eq_of_beq hbeq
      subst x
      by_cases hz : f n = 0 <;> simp [RefPositive, refAdjust, hz, ht, Nat.pos_of_ne_zero]

private theorem refUnique_keys_nodup {κ : Type} (table : RefCounts κ) (hu : RefUnique table) :
    (table.map Prod.fst).Nodup := by
  induction table with
  | nil => simp
  | cons p table ih =>
    rcases p with ⟨x, n⟩
    rcases hu with ⟨hx, ht⟩
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨hx, ih ht⟩

private theorem refLookup_eq_zero_of_not_mem {κ : Type} [BEq κ] [LawfulBEq κ] {x : κ} :
    ∀ table : RefCounts κ, x ∉ table.map Prod.fst → refLookup x table = 0 := by
  intro table
  induction table with
  | nil => simp [refLookup]
  | cons p table ih =>
    rcases p with ⟨z, n⟩
    intro h
    have hzx : x ≠ z := fun e => h (by simp [e])
    have hbeq : (x == z) = false := beq_false_of_ne hzx
    simp [refLookup, hbeq, ih (fun hx => h (by simp [hx]))]

private theorem refLookup_adjust {κ : Type} [BEq κ] [LawfulBEq κ]
    (f : Nat → Nat) (x y : κ) (table : RefCounts κ) (hu : RefUnique table) :
    refLookup y (refAdjust f x table) =
      if y == x then f (refLookup y table) else refLookup y table := by
  induction table with
  | nil =>
    cases h : (y == x)
    · by_cases hz : f 0 = 0 <;> simp [refLookup, refAdjust, h, hz]
    · have hyx : y = x := eq_of_beq h
      subst y
      by_cases hz : f 0 = 0 <;> simp [refLookup, refAdjust, hz]
  | cons p table ih =>
    rcases p with ⟨z, n⟩
    rcases hu with ⟨huniq, hut⟩
    cases hbeqxz : (x == z)
    · have hxy : x ≠ z := ne_of_beq_false hbeqxz
      cases hbeqyz : (y == z)
      · simp [refLookup, refAdjust, hbeqxz, hbeqyz, ih hut]
      · have hyz : y = z := eq_of_beq hbeqyz
        subst y
        have hbeqzx : (z == x) = false := beq_false_of_ne (Ne.symm hxy)
        simp [refLookup, refAdjust, hbeqxz, hbeqzx]
    · have hxy : x = z := eq_of_beq hbeqxz
      subst z
      cases hy : (y == x)
      · by_cases hz : f n = 0 <;> simp [refLookup, refAdjust, hy, hz]
      · have hyx : y = x := eq_of_beq hy
        subst y
        have hx0 := refLookup_eq_zero_of_not_mem table huniq
        by_cases hz : f n = 0 <;> simp [refLookup, refAdjust, hz, hx0]

private theorem refPositive_mem_pos {κ : Type} {table : RefCounts κ} {x : κ} {n : Nat}
    (hp : RefPositive table) (hm : (x, n) ∈ table) : 0 < n := by
  induction table with
  | nil => simp at hm
  | cons p table ih =>
    obtain ⟨y, m⟩ := p
    obtain ⟨hn, ht⟩ := hp
    rcases List.mem_cons.1 hm with he | hm
    · have hnm : n = m := congrArg Prod.snd he
      rw [hnm]
      exact hn
    · exact ih ht hm

private theorem refLookup_entry {κ : Type} [BEq κ] [LawfulBEq κ] {x : κ} {n : Nat}
    (table : RefCounts κ) (hu : RefUnique table) (hm : (x, n) ∈ table) :
    refLookup x table = n := by
  induction table with
  | nil => simp at hm
  | cons p table ih =>
    rcases p with ⟨y, m⟩
    rcases hu with ⟨hy, ht⟩
    cases hbeq : (x == y)
    · have hxy : x ≠ y := ne_of_beq_false hbeq
      have hm' : (x, n) ∈ table := by
        rcases List.mem_cons.mp hm with h | h
        · exact (hxy (congrArg Prod.fst h)).elim
        · exact h
      simp [refLookup, hbeq, ih ht hm']
    · have hxy : x = y := eq_of_beq hbeq
      subst y
      rcases List.mem_cons.mp hm with h | hm
      · have hnm : m = n := congrArg Prod.snd h |>.symm
        rw [hnm]
        simp [refLookup]
      · exact (hy (List.mem_map.mpr ⟨(x, n), hm, rfl⟩)).elim

private theorem mem_refKeys_iff_pos {κ : Type} [BEq κ] [LawfulBEq κ]
    (table : RefCounts κ) (hu : RefUnique table) (hp : RefPositive table) (x : κ) :
    x ∈ table.map Prod.fst ↔ 0 < refLookup x table := by
  constructor
  · intro hx
    rcases List.mem_map.1 hx with ⟨⟨y, n⟩, hm, rfl⟩
    rw [refLookup_entry table hu hm]
    exact refPositive_mem_pos hp hm
  · intro hpos
    by_contra hnot
    rw [refLookup_eq_zero_of_not_mem table hnot] at hpos
    omega

private theorem refKeys_adjust_dec_one {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (k : κ) (table : RefCounts κ) (hu : RefUnique table) (hk : refLookup k table = 1) :
    (refAdjust (fun n => n - 1) k table).length + 1 = table.length ∧
      ((refAdjust (fun n => n - 1) k table).map (fun p => weight p.1)).sum + weight k =
        (table.map (fun p => weight p.1)).sum := by
  induction table with
  | nil => simp [refLookup] at hk
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    rcases hu with ⟨hy, ht⟩
    cases hbeq : (k == y)
    · simp only [refLookup, hbeq, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨ihLen, ihSum⟩ := ih ht hk
      simp only [refAdjust, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.map_cons, List.sum_cons]
      omega
    · have hxy : k = y := eq_of_beq hbeq
      subst y
      simp only [refLookup, beq_self_eq_true, ↓reduceIte] at hk
      subst hk
      simp only [refAdjust, beq_self_eq_true, ↓reduceIte, Nat.sub_self, List.length_cons,
        List.map_cons, List.sum_cons, true_and]
      omega

private theorem refKeys_adjust_dec_gt_one {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (k : κ) (table : RefCounts κ) (hgt : 1 < refLookup k table) :
    (refAdjust (fun n => n - 1) k table).length = table.length ∧
      ((refAdjust (fun n => n - 1) k table).map (fun p => weight p.1)).sum =
        (table.map (fun p => weight p.1)).sum := by
  induction table with
  | nil => simp [refLookup] at hgt
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    cases hbeq : (k == y)
    · simp only [refLookup, hbeq, Bool.false_eq_true, ↓reduceIte] at hgt
      obtain ⟨ihLen, ihSum⟩ := ih hgt
      simp only [refAdjust, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.map_cons, List.sum_cons, ihLen, ihSum, and_self]
    · have hxy : k = y := eq_of_beq hbeq
      subst y
      simp only [refLookup, beq_self_eq_true, ↓reduceIte] at hgt
      have hne : n - 1 ≠ 0 := by omega
      simp [refAdjust, hne]

private theorem refKeys_adjust_inc_zero {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (k : κ) (table : RefCounts κ) (hp : RefPositive table) (hk : refLookup k table = 0) :
    (refAdjust (· + 1) k table).length = table.length + 1 ∧
      ((refAdjust (· + 1) k table).map (fun p => weight p.1)).sum =
        (table.map (fun p => weight p.1)).sum + weight k := by
  induction table with
  | nil => simp [refAdjust]
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    rcases hp with ⟨hn, htp⟩
    cases hbeq : (k == y)
    · simp only [refLookup, hbeq, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨ihLen, ihSum⟩ := ih htp hk
      simp only [refAdjust, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.map_cons, List.sum_cons]
      omega
    · have hxy : k = y := eq_of_beq hbeq
      subst y
      simp only [refLookup, beq_self_eq_true, ↓reduceIte] at hk
      omega

private theorem refKeys_adjust_inc_pos {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (k : κ) (table : RefCounts κ) (hpos : 0 < refLookup k table) :
    (refAdjust (· + 1) k table).length = table.length ∧
      ((refAdjust (· + 1) k table).map (fun p => weight p.1)).sum =
        (table.map (fun p => weight p.1)).sum := by
  induction table with
  | nil => simp [refLookup] at hpos
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    cases hbeq : (k == y)
    · simp only [refLookup, hbeq, Bool.false_eq_true, ↓reduceIte] at hpos
      obtain ⟨ihLen, ihSum⟩ := ih hpos
      simp only [refAdjust, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.map_cons, List.sum_cons, ihLen, ihSum, and_self]
    · have hxy : k = y := eq_of_beq hbeq
      subst y
      simp [refAdjust]

/-- Incremental reference-counted sliding-window deduplicating monitor supporting both
    distinct key count (`DedupCount`) and deduplicated sum (`DedupSum`). -/
structure DedupWindow (κ : Type) where
  fifo : List (ℤ × κ)
  counts : RefCounts κ
  distinctCount : Nat
  dedupSum : ℤ
  deriving Repr

def DedupCount {κ : Type} (st : DedupWindow κ) : Nat := st.distinctCount

def DedupSum {κ : Type} (st : DedupWindow κ) : ℤ := clampI64 st.dedupSum

namespace DedupWindow

def empty {κ : Type} : DedupWindow κ := ⟨[], [], 0, 0⟩

def decKey {κ : Type} [BEq κ] (weight : κ → ℤ)
    (acc : RefCounts κ × Nat × ℤ) (k : κ) : RefCounts κ × Nat × ℤ :=
  let c := refLookup k acc.1
  let counts' := refAdjust (fun n => n - 1) k acc.1
  if c == 1 then
    (counts', acc.2.1 - 1, acc.2.2 - weight k)
  else
    (counts', acc.2.1, acc.2.2)

def incKey {κ : Type} [BEq κ] (weight : κ → ℤ)
    (acc : RefCounts κ × Nat × ℤ) (k : κ) : RefCounts κ × Nat × ℤ :=
  let c := refLookup k acc.1
  let counts' := refAdjust (· + 1) k acc.1
  if c == 0 then
    (counts', acc.2.1 + 1, acc.2.2 + weight k)
  else
    (counts', acc.2.1, acc.2.2)

def update {κ : Type} [BEq κ] (weight : κ → ℤ) (W : ℤ)
    (st : DedupWindow κ) (e : ℤ × κ) : DedupWindow κ :=
  let expired := st.fifo.takeWhile (fun p => decide (p.1 < e.1 - W))
  let kept := st.fifo.dropWhile (fun p => decide (p.1 < e.1 - W))
  let afterExpire := expired.foldl (fun acc p => decKey weight acc p.2)
    (st.counts, st.distinctCount, st.dedupSum)
  let afterInsert := incKey weight afterExpire e.2
  ⟨kept ++ [e], afterInsert.1, afterInsert.2.1, afterInsert.2.2⟩

def step {κ : Type} [BEq κ] (weight : κ → ℤ) (W : ℤ)
    (st : DedupWindow κ) (e : ℤ × κ) : (Nat × ℤ) × DedupWindow κ :=
  let next := update weight W st e
  ((DedupCount next, DedupSum next), next)

def Invariant {κ : Type} [BEq κ] (weight : κ → ℤ) (W now : ℤ)
    (hist : List (ℤ × κ)) (st : DedupWindow κ) : Prop :=
  let win := activeWindow W now hist
  st.fifo = win ∧
  RefUnique st.counts ∧
  RefPositive st.counts ∧
  (∀ k, refLookup k st.counts = (win.map Prod.snd).count k) ∧
  st.distinctCount = st.counts.length ∧
  st.dedupSum = (st.counts.map (fun p => weight p.1)).sum

@[simp] theorem empty_inv {κ : Type} [BEq κ] (weight : κ → ℤ) (W now : ℤ) :
    Invariant weight W now [] (empty : DedupWindow κ) := by
  simp [Invariant, activeWindow, empty, RefUnique, RefPositive, refLookup]

end DedupWindow

private structure RefAggInv {κ : Type} [BEq κ] (weight : κ → ℤ)
    (acc : RefCounts κ × Nat × ℤ) (queue : List (ℤ × κ)) : Prop where
  uniq : RefUnique acc.1
  pos : RefPositive acc.1
  count_eq : ∀ k, refLookup k acc.1 = (queue.map Prod.snd).count k
  len_eq : acc.2.1 = acc.1.length
  sum_eq : acc.2.2 = (acc.1.map (fun p => weight p.1)).sum

private theorem foldl_decKey_inv {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (old rest : List (ℤ × κ)) (acc : RefCounts κ × Nat × ℤ)
    (h : RefAggInv weight acc (old ++ rest)) :
    RefAggInv weight (old.foldl (fun a p => DedupWindow.decKey weight a p.2) acc) rest := by
  induction old generalizing acc with
  | nil => exact h
  | cons p old ih =>
    apply ih
    rcases acc with ⟨counts, dcnt, dsum⟩
    have hcnt_p : 0 < refLookup p.2 counts := by
      rw [h.count_eq p.2]
      simp
    have huniq' := refAdjust_unique (fun n => n - 1) p.2 counts h.uniq
    have hpos' := refAdjust_positive (fun n => n - 1) p.2 counts h.pos
    have hcount' : ∀ k, refLookup k (refAdjust (fun n => n - 1) p.2 counts) =
        ((old ++ rest).map Prod.snd).count k := by
      intro k
      rw [refLookup_adjust _ _ _ _ h.uniq, h.count_eq k]
      simp only [List.cons_append, List.map_cons, List.count_cons]
      cases hbeq : (k == p.2)
      · have hk : k ≠ p.2 := ne_of_beq_false hbeq
        have hbeq' : (p.2 == k) = false := beq_false_of_ne (Ne.symm hk)
        simp [hbeq']
      · have hk : k = p.2 := eq_of_beq hbeq
        subst k
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
    dsimp only [DedupWindow.decKey]
    by_cases hc1 : refLookup p.2 counts = 1
    · obtain ⟨hlen', hsum'⟩ := refKeys_adjust_dec_one weight p.2 counts h.uniq hc1
      have hlen_pos : 0 < counts.length := by omega
      simp only [hc1, beq_self_eq_true, ↓reduceIte]
      refine ⟨huniq', hpos', hcount', ?_, ?_⟩
      · change dcnt - 1 = (refAdjust (fun n => n - 1) p.2 counts).length
        have hlen := h.len_eq
        dsimp only at hlen
        omega
      · change dsum - weight p.2 =
          ((refAdjust (fun n => n - 1) p.2 counts).map (fun q => weight q.1)).sum
        have hsum := h.sum_eq
        dsimp only at hsum
        omega
    · have hgt : 1 < refLookup p.2 counts := by omega
      obtain ⟨hlen', hsum'⟩ := refKeys_adjust_dec_gt_one weight p.2 counts hgt
      have hbeq : (refLookup p.2 counts == 1) = false := beq_false_of_ne hc1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨huniq', hpos', hcount', by rw [hlen', h.len_eq], by rw [hsum', h.sum_eq]⟩

private theorem incKey_inv {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (acc : RefCounts κ × Nat × ℤ) (xs : List (ℤ × κ)) (e : ℤ × κ)
    (h : RefAggInv weight acc xs) :
    RefAggInv weight (DedupWindow.incKey weight acc e.2) (xs ++ [e]) := by
  rcases acc with ⟨counts, dcnt, dsum⟩
  have huniq' := refAdjust_unique (· + 1) e.2 counts h.uniq
  have hpos' := refAdjust_positive (· + 1) e.2 counts h.pos
  have hcount' : ∀ k, refLookup k (refAdjust (· + 1) e.2 counts) =
      ((xs ++ [e]).map Prod.snd).count k := by
    intro k
    rw [refLookup_adjust _ _ _ _ h.uniq, h.count_eq k]
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons,
      List.count_nil]
    cases hbeq : (k == e.2)
    · have hk : k ≠ e.2 := ne_of_beq_false hbeq
      have hbeq' : (e.2 == k) = false := beq_false_of_ne (Ne.symm hk)
      simp [hbeq']
    · have hk : k = e.2 := eq_of_beq hbeq
      subst k
      simp
  dsimp only [DedupWindow.incKey]
  by_cases hc0 : refLookup e.2 counts = 0
  · obtain ⟨hlen', hsum'⟩ := refKeys_adjust_inc_zero weight e.2 counts h.pos hc0
    simp only [hc0, beq_self_eq_true, ↓reduceIte]
    refine ⟨huniq', hpos', hcount', ?_, ?_⟩
    · change dcnt + 1 = (refAdjust (· + 1) e.2 counts).length
      have hlen := h.len_eq
      dsimp only at hlen
      omega
    · change dsum + weight e.2 =
        ((refAdjust (· + 1) e.2 counts).map (fun q => weight q.1)).sum
      have hsum := h.sum_eq
      dsimp only at hsum
      omega
  · have hpos : 0 < refLookup e.2 counts := Nat.pos_of_ne_zero hc0
    obtain ⟨hlen', hsum'⟩ := refKeys_adjust_inc_pos weight e.2 counts hpos
    have hbeq : (refLookup e.2 counts == 0) = false := beq_false_of_ne hc0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨huniq', hpos', hcount', by rw [hlen', h.len_eq], by rw [hsum', h.sum_eq]⟩

theorem dedupWindow_inv_preserved {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (W prev : ℤ) (hist : List (ℤ × κ)) (st : DedupWindow κ) (e : ℤ × κ)
    (hW : 0 ≤ W) (hnow : prev ≤ e.1)
    (hm : hist.Pairwise (fun a b => a.1 ≤ b.1))
    (hhist : ∀ x ∈ hist, x.1 ≤ prev)
    (h : DedupWindow.Invariant weight W prev hist st) :
    DedupWindow.Invariant weight W e.1 (hist ++ [e]) (DedupWindow.step weight W st e).2 := by
  rcases h with ⟨hfifo, huniq, hpos, hcnt, hlen, hsum⟩
  let p := fun x : ℤ × κ => decide (x.1 < e.1 - W)
  let expired := st.fifo.takeWhile p
  let kept := st.fifo.dropWhile p
  have hsplit : expired ++ kept = st.fifo := List.takeWhile_append_dropWhile
  have hwinPair : (activeWindow W prev hist).Pairwise (fun a b => a.1 ≤ b.1) := hm.filter _
  have hfifoPair : st.fifo.Pairwise (fun a b => a.1 ≤ b.1) := hfifo ▸ hwinPair
  have hkept : kept = (activeWindow W prev hist).filter (fun x => decide (e.1 - W ≤ x.1)) := by
    simpa only [kept, p, hfifo] using dropWhile_lt_eq_filter_le (e.1 - W) st.fifo hfifoPair
  have hnewFifo : kept ++ [e] = activeWindow W e.1 (hist ++ [e]) := by
    rw [hkept, activeWindow_advance W prev hist e hW hnow hhist]
  have hstart : RefAggInv weight (st.counts, st.distinctCount, st.dedupSum) (expired ++ kept) :=
    ⟨huniq, hpos, fun k => by rw [hsplit, hfifo]; exact hcnt k, hlen, hsum⟩
  have hexp : RefAggInv weight
      (expired.foldl (fun a x => DedupWindow.decKey weight a x.2)
        (st.counts, st.distinctCount, st.dedupSum)) kept :=
    foldl_decKey_inv weight expired kept _ hstart
  have hins := incKey_inv weight _ kept e hexp
  change DedupWindow.Invariant weight W e.1 (hist ++ [e]) (DedupWindow.update weight W st e)
  refine ⟨hnewFifo, hins.uniq, hins.pos, ?_, hins.len_eq, hins.sum_eq⟩
  intro k
  rw [← hnewFifo]
  exact hins.count_eq k

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      have hlen : (as.filter fun b => !b == a).length < (a :: as).length :=
        Nat.lt_succ_of_le (List.length_filter_le ..)
      refine ⟨?_, ih _ (hn ▸ hlen) _ rfl⟩
      intro ha
      rw [List.mem_eraseDups, List.mem_filter] at ha
      simp at ha

private theorem nodup_perm_of_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.Perm l₂ := by
  rw [List.perm_ext_iff_of_nodup h1 h2]
  exact hmem

theorem dedupWindow_step_correct {κ : Type} [BEq κ] [LawfulBEq κ] (weight : κ → ℤ)
    (W prev : ℤ) (hist : List (ℤ × κ)) (st : DedupWindow κ) (e : ℤ × κ)
    (hW : 0 ≤ W) (hnow : prev ≤ e.1)
    (hm : hist.Pairwise (fun a b => a.1 ≤ b.1))
    (hhist : ∀ x ∈ hist, x.1 ≤ prev)
    (h : DedupWindow.Invariant weight W prev hist st) :
    let next := (DedupWindow.step weight W st e).2
    let dedupKeys := ((activeWindow W e.1 (hist ++ [e])).map Prod.snd).eraseDups
    (DedupWindow.step weight W st e).1 = (dedupKeys.length, clampI64 (dedupKeys.map weight).sum) ∧
      DedupCount next = dedupKeys.length ∧
      next.dedupSum = (dedupKeys.map weight).sum ∧
      DedupSum next = clampI64 (dedupKeys.map weight).sum := by
  intro next dedupKeys
  have hinv := dedupWindow_inv_preserved weight W prev hist st e hW hnow hm hhist h
  rcases hinv with ⟨_, huniq, hpos, hcnt, hlen, hsum⟩
  have hnodup1 : (next.counts.map Prod.fst).Nodup := refUnique_keys_nodup next.counts huniq
  have hnodup2 : dedupKeys.Nodup := eraseDups_nodup _
  have hmem : ∀ k, k ∈ next.counts.map Prod.fst ↔ k ∈ dedupKeys := by
    intro k
    rw [mem_refKeys_iff_pos next.counts huniq hpos k, hcnt k, List.count_pos_iff]
    exact (List.mem_eraseDups (l := (activeWindow W e.1 (hist ++ [e])).map Prod.snd)).symm
  have hperm : (next.counts.map Prod.fst).Perm dedupKeys :=
    nodup_perm_of_mem_iff hnodup1 hnodup2 hmem
  have hcountEq : DedupCount next = dedupKeys.length := by
    change next.distinctCount = dedupKeys.length
    rw [hlen, ← List.length_map (f := Prod.fst), hperm.length_eq]
  have hsumEq : next.dedupSum = (dedupKeys.map weight).sum := by
    rw [hsum]
    have hmap : next.counts.map (fun p => weight p.1) = (next.counts.map Prod.fst).map weight := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact (hperm.map weight).sum_eq
  have hclampEq : DedupSum next = clampI64 (dedupKeys.map weight).sum := by
    simp [DedupSum, hsumEq]
  refine ⟨?_, hcountEq, hsumEq, hclampEq⟩
  change (DedupCount next, DedupSum next) = _
  rw [hcountEq, hclampEq]

end CRV.Dogwood
