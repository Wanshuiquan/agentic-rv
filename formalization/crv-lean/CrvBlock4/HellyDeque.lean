module

public import CrvBase
public import CrvBlock2
public import CrvBlock4.ExclCounts
public import CrvBlock4.QueueCost
public import CrvBlock4.WindowChain

@[expose] public section

namespace CrvBlock4

open CRV

structure HellyContribution where
  ts : ℚ
  guardOk : Bool
  optLower : Option (LowerBound ℚ)
  optUpper : Option (UpperBound ℚ)
  optExcl : Option ℚ
  deriving Repr

/-- The false-guard and exclusion FIFOs have independent lifetimes from the
monotone lower and upper chains. All lists put the newest entry last. -/
structure HellyDequeState where
  falseGuards : List ℚ
  dequeL : List (ℚ × LowerBound ℚ)
  dequeU : List (ℚ × UpperBound ℚ)
  exclQueue : List (ℚ × ℚ)
  exclCounts : ExclCounts
  deriving Repr

namespace HellyDeque

def empty : HellyDequeState := ⟨[], [], [], [], []⟩

def activeAt (W now : ℚ) (hist : List HellyContribution) : List HellyContribution :=
  hist.filter (fun c => decide (now - W ≤ c.ts ∧ c.ts ≤ now))

def guardEntry (c : HellyContribution) : Option ℚ :=
  if c.guardOk then none else some c.ts

def lowerEntry (c : HellyContribution) : Option (ℚ × LowerBound ℚ) :=
  c.optLower.map (fun b => (c.ts, b))

def upperEntry (c : HellyContribution) : Option (ℚ × UpperBound ℚ) :=
  c.optUpper.map (fun b => (c.ts, b))

def exclEntry (c : HellyContribution) : Option (ℚ × ℚ) :=
  c.optExcl.map (fun x => (c.ts, x))

private def expired (W now : ℚ) (t : ℚ) : Bool := decide (t < now - W)

private def expire {α : Type} (time : α → ℚ) (W now : ℚ) (xs : List α) : List α :=
  xs.dropWhile (fun x => expired W now (time x))

private def backDrop {α : Type} (p : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile p).reverse

private def pushLower (xs : List (ℚ × LowerBound ℚ)) (p : ℚ × LowerBound ℚ) :=
  backDrop (fun b => decide (b.2 ≤ p.2)) xs ++ [p]

private def pushUpper (xs : List (ℚ × UpperBound ℚ)) (p : ℚ × UpperBound ℚ) :=
  backDrop (fun b => decide (p.2 ≤ b.2)) xs ++ [p]

private def decrement (counts : ExclCounts) (p : ℚ × ℚ) : ExclCounts :=
  adjust (fun n => n - 1) p.2 counts

private def addOptional (counts : ExclCounts) (p : Option (ℚ × ℚ)) : ExclCounts :=
  match p with
  | none => counts
  | some (_, x) => adjust (· + 1) x counts

@[no_expose] def update (W : ℚ) (st : HellyDequeState) (c : HellyContribution) : HellyDequeState :=
  let guards := expire id W c.ts st.falseGuards
  let lower := expire Prod.fst W c.ts st.dequeL
  let upper := expire Prod.fst W c.ts st.dequeU
  let old := st.exclQueue.takeWhile (fun p => expired W c.ts p.1)
  let counts := old.foldl decrement st.exclCounts
  let x := exclEntry c
  ⟨guards ++ (guardEntry c).toList,
    (lowerEntry c).elim lower (pushLower lower),
    (upperEntry c).elim upper (pushUpper upper),
    expire Prod.fst W c.ts st.exclQueue ++ x.toList,
    addOptional counts x⟩

private def lowerHead (st : HellyDequeState) : List (LowerBound ℚ) :=
  (st.dequeL.head?.map Prod.snd).toList

private def upperHead (st : HellyDequeState) : List (UpperBound ℚ) :=
  (st.dequeU.head?.map Prod.snd).toList

/-- An exclusion lookup is needed only for a closed singleton window intersection. -/
private def excludedSingleton (st : HellyDequeState) : List ℚ :=
  match lowerHead st, upperHead st with
  | [.finite l false], [.finite u false] =>
    if l = u && 0 < lookup l st.exclCounts then [l] else []
  | _, _ => []

@[no_expose] def decideState (st : HellyDequeState) : Bool :=
  if st.falseGuards.isEmpty then
    hellyDecideQ st.falseGuards.isEmpty (lowerHead st) (upperHead st) (excludedSingleton st)
  else false

@[no_expose] def step (W : ℚ) (st : HellyDequeState) (c : HellyContribution) : Bool × HellyDequeState :=
  let next := update W st c
  (decideState next, next)

/-- The reference verdict applies the Helly reduction directly to all events in `window`. -/
def decideWindow (window : List HellyContribution) : Bool :=
  hellyDecideQ (window.all HellyContribution.guardOk)
    ((window.filterMap lowerEntry).map Prod.snd)
    ((window.filterMap upperEntry).map Prod.snd)
    ((window.filterMap exclEntry).map Prod.snd)

def ExclInv (counts : ExclCounts) (queue : List (ℚ × ℚ)) : Prop :=
  Unique counts ∧ ∀ x, lookup x counts = (queue.map Prod.snd).count x

private theorem expire_filter {α : Type} (time : α → ℚ) (W now : ℚ) (xs : List α)
    (hs : xs.Pairwise (fun a b => time a ≤ time b)) :
    expire time W now xs = xs.filter (fun a => decide (now - W ≤ time a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at hs
    by_cases h : time a < now - W
    · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using not_le.mpr h)]
      simpa only [expire, expired, List.dropWhile_cons, h, decide_true, ite_true] using ih hs.2
    · have ha : now - W ≤ time a := le_of_not_gt h
      have hx : (xs.filter fun b => decide (now - W ≤ time b)) = xs :=
        List.filter_eq_self.2 fun b hb => decide_eq_true (ha.trans (hs.1 b hb))
      rw [List.filter_cons_of_pos (p := fun b => decide (now - W ≤ time b)) (a := a) (decide_eq_true ha), hx]
      simp only [expire, expired, List.dropWhile_cons, h, decide_false, Bool.false_eq_true, ite_false]

private theorem filterMap_expire {α : Type} (time : α → ℚ) (entry : HellyContribution → Option α)
    (ht : ∀ c a, entry c = some a → time a = c.ts) (W now : ℚ) (hist : List HellyContribution) :
    (hist.filterMap entry).filter (fun a => decide (now - W ≤ time a)) =
      (hist.filter (fun c => decide (now - W ≤ c.ts))).filterMap entry := by
  induction hist with
  | nil => rfl
  | cons c hist ih =>
    cases he : entry c with
    | none =>
      by_cases hw : now - W ≤ c.ts
      · rw [List.filter_cons_of_pos (p := fun b : HellyContribution => decide (now - W ≤ b.ts)) (a := c) (decide_eq_true hw)]
        simpa only [List.filterMap_cons, he] using ih
      · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using hw)]
        simpa only [List.filterMap_cons, he] using ih
    | some a =>
      simp only [List.filterMap_cons, he, List.filter_cons, ht c a he, ih]
      split <;> simp only [List.filterMap_cons, he]

private theorem entry_order {α : Type} (time : α → ℚ) (entry : HellyContribution → Option α)
    (ht : ∀ c a, entry c = some a → time a = c.ts) (hist : List HellyContribution)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) :
    (hist.filterMap entry).Pairwise (fun a b => time a ≤ time b) := by
  apply List.Pairwise.filterMap _ _ hm
  intro a b hab a' ha b' hb
  rw [ht a a' ha, ht b b' hb]
  exact hab

private theorem guard_time (c : HellyContribution) (a : ℚ) (h : guardEntry c = some a) :
    a = c.ts := by cases hg : c.guardOk <;> simp [guardEntry, hg] at h; exact h.symm

private theorem lower_time (c : HellyContribution) (a : ℚ × LowerBound ℚ)
    (h : lowerEntry c = some a) : a.1 = c.ts := by
  cases hh : c.optLower <;> simp [lowerEntry, hh] at h
  rw [← h]

private theorem upper_time (c : HellyContribution) (a : ℚ × UpperBound ℚ)
    (h : upperEntry c = some a) : a.1 = c.ts := by
  cases hh : c.optUpper <;> simp [upperEntry, hh] at h
  rw [← h]

private theorem excl_time (c : HellyContribution) (a : ℚ × ℚ)
    (h : exclEntry c = some a) : a.1 = c.ts := by
  cases hh : c.optExcl <;> simp [exclEntry, hh] at h
  rw [← h]

private theorem filterMap_singleton {α β : Type} (f : α → Option β) (a : α) :
    [a].filterMap f = (f a).toList := by cases h : f a <;> simp [h]

private theorem active_advance (W prev : ℚ) (hist : List HellyContribution) (c : HellyContribution)
    (hW : 0 ≤ W) (hnow : prev ≤ c.ts) (hhist : ∀ e ∈ hist, e.ts ≤ prev) :
    activeAt W c.ts (hist ++ [c]) =
      ((activeAt W prev hist).filter fun e => decide (c.ts - W ≤ e.ts)) ++ [c] := by
  unfold activeAt
  rw [List.filter_append, List.filter_filter]
  have he : c.ts - W ≤ c.ts := by linarith
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, he, le_refl, and_self, ite_true]
  congr 1
  apply List.filter_congr
  intro e hm
  have hw (he' : c.ts - W ≤ e.ts) : prev - W ≤ e.ts := by linarith
  by_cases h : c.ts - W ≤ e.ts <;> simp [h, (hhist e hm).trans hnow, hhist e hm, hw]

private theorem fold_decrement_inv (old rest : List (ℚ × ℚ)) (counts : ExclCounts)
    (h : ExclInv counts (old ++ rest)) (hp : Positive counts) :
    ExclInv (old.foldl decrement counts) rest ∧ Positive (old.foldl decrement counts) := by
  induction old generalizing counts with
  | nil => exact ⟨h, hp⟩
  | cons p old ih =>
    have hx : ExclInv (decrement counts p) (old ++ rest) := by
      refine ⟨adjust_unique _ _ _ h.1, ?_⟩
      intro x
      rw [decrement, lookup_adjust _ _ _ _ h.1, h.2 x]
      simp only [List.cons_append, List.map_cons, List.count_cons]
      by_cases he : x = p.2
      · simp [he]
      · simp [he, Ne.symm he]
    exact ih _ hx (adjust_positive _ _ _ hp)

private theorem addOptional_inv (counts : ExclCounts) (xs : List (ℚ × ℚ))
    (p : Option (ℚ × ℚ)) (h : ExclInv counts xs) (hp : Positive counts) :
    ExclInv (addOptional counts p) (xs ++ p.toList) ∧ Positive (addOptional counts p) := by
  cases p with
  | none => simpa [addOptional] using And.intro h hp
  | some p =>
    obtain ⟨t, x⟩ := p
    refine ⟨⟨adjust_unique _ _ _ h.1, ?_⟩, adjust_positive _ _ _ hp⟩
    intro y
    rw [addOptional, lookup_adjust _ _ _ _ h.1, h.2 y]
    by_cases he : y = x
    · simp [he]
    · simp [he, Ne.symm he]

private theorem update_excl_inv (W : ℚ) (st : HellyDequeState) (c : HellyContribution)
    (hi : ExclInv st.exclCounts st.exclQueue) (hp : Positive st.exclCounts) :
    ExclInv (update W st c).exclCounts (update W st c).exclQueue ∧
      Positive (update W st c).exclCounts := by
  let p := fun a : ℚ × ℚ => expired W c.ts a.1
  let old := st.exclQueue.takeWhile p
  let rest := st.exclQueue.dropWhile p
  have hsplit : old ++ rest = st.exclQueue := List.takeWhile_append_dropWhile
  have hx : ExclInv st.exclCounts (old ++ rest) := by rwa [hsplit]
  obtain ⟨hn, hpn⟩ := fold_decrement_inv old rest st.exclCounts hx hp
  exact addOptional_inv (old.foldl decrement st.exclCounts) rest (exclEntry c) hn hpn

private theorem all_guards (xs : List HellyContribution) :
    (xs.filterMap guardEntry).isEmpty = xs.all HellyContribution.guardOk := by
  induction xs with
  | nil => rfl
  | cons c xs ih => cases h : c.guardOk <;> simp [guardEntry, h, ih]

private theorem excludedSingleton_correct (st : HellyDequeState)
    (h : ExclInv st.exclCounts st.exclQueue) :
    hellyDecideQ st.falseGuards.isEmpty (lowerHead st) (upperHead st) (excludedSingleton st) =
      hellyDecideQ st.falseGuards.isEmpty (lowerHead st) (upperHead st) (st.exclQueue.map Prod.snd) := by
  unfold hellyDecideQ hellyDecideK
  split
  · have hlo : (lowerHead st).length ≤ 1 := by
      unfold lowerHead
      cases st.dequeL.head? <;> simp
    have hup : (upperHead st).length ≤ 1 := by
      unfold upperHead
      cases st.dequeU.head? <;> simp
    unfold excludedSingleton
    generalize lowerHead st = lo at hlo ⊢
    generalize upperHead st = up at hup ⊢
    cases lo with
    | nil => simp [hellyDecideBounds]
    | cons l lo =>
      have he : lo = [] := by cases lo <;> simp_all
      subst lo
      cases up with
      | nil => cases l <;> simp [hellyDecideBounds]
      | cons u up =>
        have he : up = [] := by cases up <;> simp_all
        subst up
        cases l with
        | negInf => simp [hellyDecideBounds]
        | finite l ls =>
          cases u with
          | posInf => simp [hellyDecideBounds]
          | finite u us =>
            simp only [List.foldl_cons, List.foldl_nil, maxLower_left_id, minUpper_left_id,
              hellyDecideBounds]
            rcases lt_trichotomy l u with hlu | rfl | hul
            · simp [hlu]
            · cases ls <;> cases us <;> simp [h.2, List.count_pos_iff]
            · simp [hul, hul.not_gt]
  · rfl

private theorem decideState_eq (st : HellyDequeState) (h : ExclInv st.exclCounts st.exclQueue) :
    decideState st = hellyDecideQ st.falseGuards.isEmpty (lowerHead st) (upperHead st)
      (st.exclQueue.map Prod.snd) := by
  unfold decideState
  split
  · exact excludedSingleton_correct st h
  · rename_i hn
    have hb : st.falseGuards.isEmpty = false := by simpa using hn
    simp [hellyDecideQ, hellyDecideK, hb]

private theorem keep_suffix {α : Type} (ok : α → Bool) (xs : List α)
    (h : xs.Pairwise (fun a b => ok a = true → ok b = true)) :
    xs.dropWhile (fun a => !ok a) = xs.filter ok := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    cases ha : ok a
    · simpa [List.dropWhile, ha] using ih h.2
    · have hxs : xs.filter ok = xs := List.filter_eq_self.2 (fun b hb => h.1 b hb ha)
      simp [List.dropWhile, ha, hxs]

private theorem pushChain {β : Type} [LinearOrder β] (xs : List (ℚ × β)) (p : ℚ × β) :
    backDrop (fun b => decide (b.2 ≤ p.2)) (windowChain xs) ++ [p] = windowChain (xs ++ [p]) := by
  let ok := fun b : ℚ × β => decide (p.2 < b.2)
  have he : (fun b : ℚ × β => decide (b.2 ≤ p.2)) = (fun b => !ok b) := by
    funext b
    by_cases h : b.2 ≤ p.2 <;> simp [h, ok, lt_of_not_ge, not_lt_of_ge]
  have h := (windowChain_decreasing xs).reverse
  have hpair : (windowChain xs).reverse.Pairwise (fun a b => ok a = true → ok b = true) := by
    apply h.imp
    intro a b hab ha
    exact decide_eq_true (lt_trans (of_decide_eq_true ha) hab)
  rw [backDrop, he, keep_suffix ok _ hpair, List.filter_reverse, List.reverse_reverse,
    windowChain_append]

private def upperChain : List (ℚ × UpperBound ℚ) → List (ℚ × UpperBound ℚ) :=
  windowChain (β := (UpperBound ℚ)ᵒᵈ)

/-- Relative to the full history, the deques are the exact suffix-undominated
chains and each exclusion FIFO occurrence contributes one to its count. -/
@[no_expose] def Invariant (W now : ℚ) (hist : List HellyContribution) (st : HellyDequeState) : Prop :=
  let win := activeAt W now hist
  st.falseGuards = win.filterMap guardEntry ∧
  st.dequeL = windowChain (win.filterMap lowerEntry) ∧
  st.dequeU = upperChain (win.filterMap upperEntry) ∧
  st.exclQueue = win.filterMap exclEntry ∧
  ExclInv st.exclCounts st.exclQueue ∧ Positive st.exclCounts

@[simp] theorem empty_inv (W now : ℚ) : Invariant W now [] empty := by
  simp [Invariant, activeAt, empty, windowChain, upperChain, ExclInv, Positive, Unique, lookup, List.foldl_nil]; rfl

private theorem advance_entries {α : Type} (time : α → ℚ) (entry : HellyContribution → Option α)
    (ht : ∀ c a, entry c = some a → time a = c.ts) (W now : ℚ)
    (win : List HellyContribution) (hm : win.Pairwise (fun a b => a.ts ≤ b.ts)) :
    expire time W now (win.filterMap entry) =
      (win.filter (fun c => decide (now - W ≤ c.ts))).filterMap entry := by
  rw [expire_filter time W now _ (entry_order time entry ht win hm), filterMap_expire time entry ht]

private theorem advance_chain {β : Type} [LinearOrder β]
    (entry : HellyContribution → Option (ℚ × β))
    (ht : ∀ c a, entry c = some a → a.1 = c.ts) (W now : ℚ)
    (win : List HellyContribution) (hm : win.Pairwise (fun a b => a.ts ≤ b.ts)) :
    expire Prod.fst W now (windowChain (win.filterMap entry)) =
      windowChain ((win.filter (fun c => decide (now - W ≤ c.ts))).filterMap entry) := by
  have ho := entry_order Prod.fst entry ht win hm
  rw [expire_filter Prod.fst W now _ (ho.sublist (windowChain_sublist _)),
    windowChain_filter_time _ _ ho, filterMap_expire Prod.fst entry ht]

theorem hellyDeque_inv_preserved (W prev : ℚ) (hist : List HellyContribution) (st : HellyDequeState)
    (c : HellyContribution) (hW : 0 ≤ W) (hnow : prev ≤ c.ts)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (hhist : ∀ e ∈ hist, e.ts ≤ prev)
    (h : Invariant W prev hist st) : Invariant W c.ts (hist ++ [c]) (step W st c).2 := by
  let win := activeAt W prev hist
  let rest := win.filter fun e => decide (c.ts - W ≤ e.ts)
  obtain ⟨hg, hl, hu, hx, hc, hp⟩ := h
  have hwin : win.Pairwise (fun a b => a.ts ≤ b.ts) := hm.filter _
  have hall := active_advance W prev hist c hW hnow hhist
  have ⟨hcnt, hpos⟩ := update_excl_inv W st c hc hp
  change Invariant W c.ts (hist ++ [c]) (update W st c)
  unfold Invariant
  rw [hall]
  simp only [List.filterMap_append, filterMap_singleton]
  refine ⟨?_, ?_, ?_, ?_, hcnt, hpos⟩
  · change expire id W c.ts st.falseGuards ++ _ = _
    rw [hg, advance_entries id guardEntry guard_time W c.ts win hwin]
  · change (lowerEntry c).elim _ _ = _
    rw [hl, advance_chain lowerEntry lower_time W c.ts win hwin]
    cases he : lowerEntry c with
    | none => simp only [Option.elim_none, Option.toList_none, List.append_nil]; rfl
    | some p => exact pushChain (rest.filterMap lowerEntry) p
  · change (upperEntry c).elim _ _ = _
    rw [hu]
    have he := advance_chain (β := (UpperBound ℚ)ᵒᵈ) upperEntry upper_time W c.ts win hwin
    change expire Prod.fst W c.ts (upperChain (win.filterMap upperEntry)) =
      upperChain (rest.filterMap upperEntry) at he
    rw [he]
    cases hv : upperEntry c with
    | none => simp only [Option.elim_none, Option.toList_none, List.append_nil]; rfl
    | some p => exact pushChain (β := (UpperBound ℚ)ᵒᵈ) (rest.filterMap upperEntry) p
  · change expire Prod.fst W c.ts st.exclQueue ++ _ = _
    rw [hx, advance_entries Prod.fst exclEntry excl_time W c.ts win hwin]

private theorem fold_head_max (a : Option (LowerBound ℚ)) :
    a.toList.foldl maxLower .negInf = a.getD .negInf := by cases a <;> simp

private theorem fold_head_min (a : Option (UpperBound ℚ)) :
    a.toList.foldl minUpper .posInf = a.getD .posInf := by cases a <;> simp

private theorem decideState_eq_window (W now : ℚ) (hist : List HellyContribution)
    (st : HellyDequeState) (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts))
    (hi : Invariant W now hist st) : decideState st = decideWindow (activeAt W now hist) := by
  let win := activeAt W now hist
  have hw : win.Pairwise (fun a b => a.ts ≤ b.ts) := hm.filter _
  obtain ⟨hg, hl, hu, hx, hc, _⟩ := hi
  have hlo : (lowerHead st).foldl maxLower .negInf = (win.filterMap lowerEntry |>.map Prod.snd).foldl maxLower .negInf := by
    rw [lowerHead, fold_head_max, hl, List.foldl_map]
    exact windowChain_head_fold (win.filterMap lowerEntry) LowerBound.negInf leLower_negInf
      (entry_order Prod.fst lowerEntry lower_time win hw)
  have hup : (upperHead st).foldl minUpper .posInf = (win.filterMap upperEntry |>.map Prod.snd).foldl minUpper .posInf := by
    rw [upperHead, fold_head_min, hu, List.foldl_map]
    exact windowChain_head_fold (β := (UpperBound ℚ)ᵒᵈ) (win.filterMap upperEntry)
      UpperBound.posInf leUpper_posInf (entry_order Prod.fst upperEntry upper_time win hw)
  rw [decideState_eq st hc, decideWindow, hellyDecideQ, hellyDecideQ, hellyDecideK, hellyDecideK,
    hg, all_guards, hlo, hup, hx]

theorem hellyDeque_step_correct (W prev : ℚ) (hist : List HellyContribution) (st : HellyDequeState)
    (c : HellyContribution) (hW : 0 ≤ W) (hnow : prev ≤ c.ts)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (hhist : ∀ e ∈ hist, e.ts ≤ prev)
    (h : Invariant W prev hist st) :
    (step W st c).1 = decideWindow (activeAt W c.ts (hist ++ [c])) := by
  have hm' : (hist ++ [c]).Pairwise (fun a b => a.ts ≤ b.ts) := List.pairwise_append.2
    ⟨hm, by simp, fun a ha b hb => (List.mem_singleton.1 hb).symm ▸ (hhist a ha).trans hnow⟩
  exact decideState_eq_window W c.ts (hist ++ [c]) (step W st c).2 hm'
    (hellyDeque_inv_preserved W prev hist st c hW hnow hm hhist h)

/-- The event contributes a guard, up to two bounds and up to one excluded point. -/
def ContributionHolds (c : HellyContribution) (z : ℝ) : Prop :=
  c.guardOk = true ∧
  (∀ a, lowerEntry c = some a → (castLower a.2).satisfies z) ∧
  (∀ b, upperEntry c = some b → (castUpper b.2).satisfies z) ∧
  (∀ x, exclEntry c = some x → z ≠ (x.2 : ℝ))

private theorem all_filterMap_map {α β γ : Type} (hist : List α) (f : α → Option β)
    (g : β → γ) (p : γ → Prop) :
    (∀ y ∈ (hist.filterMap f).map g, p y) ↔ ∀ e ∈ hist, ∀ v, f e = some v → p (g v) := by
  simp only [List.mem_map, List.mem_filterMap]
  constructor
  · intro h e he v hv
    exact h (g v) ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro h y ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact h e he v hv

theorem decideWindow_iff_exists_real (win : List HellyContribution) :
    decideWindow win = true ↔ ∃ z : ℝ, ∀ e ∈ win, ContributionHolds e z := by
  rw [decideWindow, hellyDecideQ_iff_exists_real]
  simp only [List.map_map, Function.comp_def, satisfiesConj, List.all_eq_true]
  constructor
  · rintro ⟨hg, z, hl, hu, hx⟩
    refine ⟨z, fun e he => ⟨hg e he, ?_, ?_, ?_⟩⟩
    · exact (all_filterMap_map win lowerEntry _ _).1 hl e he
    · exact (all_filterMap_map win upperEntry _ _).1 hu e he
    · intro a ha hza
      exact hx (List.mem_map.2 ⟨a, List.mem_filterMap.2 ⟨e, he, ha⟩, hza.symm⟩)
  · rintro ⟨z, hz⟩
    refine ⟨fun e he => (hz e he).1, z, ?_, ?_, ?_⟩
    · exact (all_filterMap_map win lowerEntry _ _).2 fun e he => (hz e he).2.1
    · exact (all_filterMap_map win upperEntry _ _).2 fun e he => (hz e he).2.2.1
    · intro hx
      obtain ⟨a, ha, heq⟩ := List.mem_map.1 hx
      obtain ⟨e, he, hea⟩ := List.mem_filterMap.1 ha
      exact (hz e he).2.2.2 a hea heq.symm

theorem hellyDeque_step_correct_real (W prev : ℚ) (hist : List HellyContribution)
    (st : HellyDequeState) (c : HellyContribution) (hW : 0 ≤ W) (hnow : prev ≤ c.ts)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (hhist : ∀ e ∈ hist, e.ts ≤ prev)
    (h : Invariant W prev hist st) :
    (step W st c).1 = true ↔
      ∃ z : ℝ, ∀ e ∈ activeAt W c.ts (hist ++ [c]), ContributionHolds e z := by
  rw [hellyDeque_step_correct W prev hist st c hW hnow hm hhist h, decideWindow_iff_exists_real]

/-- Potential counts only the four queues. The association list is accounted
for separately, and removing a dominated bound affects only the potential. -/
def queueSize (st : HellyDequeState) : Nat :=
  st.falseGuards.length + st.dequeL.length + st.dequeU.length + st.exclQueue.length

def pushes (c : HellyContribution) : Nat :=
  (guardEntry c).toList.length + (lowerEntry c).toList.length +
    (upperEntry c).toList.length + (exclEntry c).toList.length

private theorem option_length {α : Type} (x : Option α) : x.toList.length ≤ 1 := by
  cases x <;> simp

private theorem pushes_le (c : HellyContribution) : pushes c ≤ 4 := by
  have hg := option_length (guardEntry c)
  have hl := option_length (lowerEntry c)
  have hu := option_length (upperEntry c)
  have hx := option_length (exclEntry c)
  unfold pushes
  omega

private theorem expire_length {α : Type} (time : α → ℚ) (W now : ℚ) (xs : List α) :
    (expire time W now xs).length ≤ xs.length := List.length_dropWhile_le ..

private theorem backDrop_length {α : Type} (p : α → Bool) (xs : List α) :
    (backDrop p xs).length ≤ xs.length := by
  simpa only [backDrop, List.length_reverse] using (List.length_dropWhile_le p (xs.reverse))

private theorem optional_push_length {α : Type} (xs : List α) (entry : Option α)
    (push : List α → α → List α) (h : ∀ a, (push xs a).length ≤ xs.length + 1) :
    (entry.elim xs (push xs)).length ≤ xs.length + entry.toList.length := by
  cases entry with
  | none => simp
  | some a => exact h a

private theorem update_size (W : ℚ) (st : HellyDequeState) (c : HellyContribution) :
    queueSize (update W st c) ≤ queueSize st + pushes c := by
  have hfg := expire_length id W c.ts st.falseGuards
  have heq := expire_length Prod.fst W c.ts st.exclQueue
  have hl := expire_length Prod.fst W c.ts st.dequeL
  have hu := expire_length Prod.fst W c.ts st.dequeU
  have hl' := optional_push_length (expire Prod.fst W c.ts st.dequeL) (lowerEntry c) pushLower
    (fun p => by simp only [pushLower, List.length_append, List.length_singleton];
                 exact Nat.add_le_add_right (backDrop_length ..) 1)
  have hu' := optional_push_length (expire Prod.fst W c.ts st.dequeU) (upperEntry c) pushUpper
    (fun p => by simp only [pushUpper, List.length_append, List.length_singleton];
                 exact Nat.add_le_add_right (backDrop_length ..) 1)
  simp only [queueSize, update, pushes, List.length_append]
  omega

/-- One logical operation for each push and each removed queue occurrence. -/
def stepCost (W : ℚ) (st : HellyDequeState) (c : HellyContribution) : Nat :=
  queueStepCost queueSize pushes (update W) st c

def runCost (W : ℚ) (hist : List HellyContribution) : Nat :=
  (runQueueCost queueSize pushes (update W) empty hist).1

/-- A trace starting at the empty state uses at most eight logical deque
operations per contribution in aggregate. -/
theorem hellyDeque_amortized_bound (W : ℚ) (hist : List HellyContribution) :
    runCost W hist ≤ 8 * hist.length := by
  have hp : (hist.map pushes).sum ≤ 4 * hist.length := by
    induction hist with
    | nil => simp
    | cons c hist ih =>
      have hc := pushes_le c
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h := runQueueCost_potential queueSize pushes (update W) empty hist (update_size W)
  change (runQueueCost queueSize pushes (update W) empty hist).1 + _ = 0 + _ at h
  unfold runCost
  omega

/-- Association-list lookup and single-key updates charge at most linearly
in the number of active events, including when duplicate keys occur. -/
theorem exclCounts_work_le (W now : ℚ) (hist : List HellyContribution) (st : HellyDequeState)
    (h : Invariant W now hist st) (x : ℚ) (f : Nat → Nat) :
    lookupVisits x st.exclCounts ≤ (activeAt W now hist).length ∧
      adjustVisits f x st.exclCounts ≤ (activeAt W now hist).length + 1 := by
  obtain ⟨_, _, _, hx, hc, hp⟩ := h
  have hlen := length_le_live st.exclCounts (st.exclQueue.map Prod.snd) hc.1 hp hc.2
  rw [List.length_map, hx] at hlen
  have he := hlen.trans (List.length_filterMap_le ..)
  exact ⟨(lookupVisits_le_length x _).trans he,
    (adjustVisits_le_length_add_one f x _).trans (Nat.add_le_add_right he 1)⟩

end HellyDeque

export HellyDeque (hellyDeque_inv_preserved hellyDeque_step_correct
  hellyDeque_step_correct_real hellyDeque_amortized_bound)

end CrvBlock4
