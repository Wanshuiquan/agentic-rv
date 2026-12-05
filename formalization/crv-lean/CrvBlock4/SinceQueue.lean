module

public import CrvBase
public import CrvBlock2
public import CrvBlock4.DualScan
public import CrvBlock4.QueueCost

@[expose] public section

namespace CrvBlock4

open RV CRV

abbrev SinceEvent := ℚ × Bool × Bool

structure SinceQueueState where
  anchors : List ℚ
  deriving DecidableEq, Repr

namespace SinceQueue

def empty : SinceQueueState := ⟨[]⟩

private def candidates (q : List ℚ) (t : ℚ) (θ η : Bool) : List ℚ :=
  (if θ then q else []) ++ (if η then [t] else [])

@[no_expose] def step (I : Interval) (st : SinceQueueState) (t : ℚ)
    (θ η : Bool) : Bool × SinceQueueState :=
  let q := (candidates st.anchors t θ η).dropWhile (fun a => !upperOkQ I (t - a))
  let answer := match q with
    | [] => false
    | a :: _ => lowerOkQ I (t - a)
  (answer, ⟨q⟩)

end SinceQueue

open SinceQueue (candidates)

/-- The order-preserving sequence of guard-surviving anchors, prior to the
upper-endpoint test. The recursive specification treats each position separately. -/
def rawAnchors : List SinceEvent → List ℚ
  | [] => []
  | e :: hist =>
      if e.2.2 && hist.all (fun e => e.2.1) then e.1 :: rawAnchors hist else rawAnchors hist

private theorem rawAnchors_snoc (hist : List SinceEvent) (t : ℚ) (θ η : Bool) :
    rawAnchors (hist ++ [(t, θ, η)]) = candidates (rawAnchors hist) t θ η := by
  induction hist with
  | nil => cases θ <;> cases η <;> rfl
  | cons e hist ih =>
    cases θ <;> cases η <;>
      simp only [List.cons_append, rawAnchors, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_false, ih, candidates, Bool.false_eq_true,
        ite_true, ite_false, List.append_nil, List.nil_append]
    split <;> rfl

private theorem rawAnchors_sublist (hist : List SinceEvent) :
    List.Sublist (rawAnchors hist) (hist.map Prod.fst) := by
  induction hist with
  | nil => exact List.Sublist.slnil
  | cons e hist ih =>
    rw [rawAnchors, List.map_cons]
    split
    · exact ih.cons_cons _
    · exact ih.cons _

/-- Filter the live anchors at the last timestamp of the history. -/
@[no_expose] def survivingAnchorsSpec (I : RV.Interval) (hist : List SinceEvent) : List ℚ :=
  let latest := (hist.getLast?.map Prod.fst).getD 0
  (rawAnchors hist).filter (fun a => upperOkQ I (latest - a))

def SinceQueueInvariant (I : RV.Interval) (hist : List SinceEvent) (st : SinceQueueState) : Prop :=
  st.anchors = survivingAnchorsSpec I hist

private theorem upper_at_anti (I : RV.Interval) {a b : ℚ} (h : a ≤ b) (hb : upperOkQ I b = true) :
    upperOkQ I a = true :=
  (upperOkQ_iff ..).2 (upperOk_anti I (by exact_mod_cast h) ((upperOkQ_iff ..).1 hb))

private theorem lower_at_mono (I : RV.Interval) {a b : ℚ} (h : a ≤ b) (ha : lowerOkQ I a = true) :
    lowerOkQ I b = true :=
  (lowerOkQ_iff ..).2 (lowerOk_mono I (by exact_mod_cast h) ((lowerOkQ_iff ..).1 ha))

private theorem anchors_order (hist : List SinceEvent) (hm : hist.Pairwise (fun a b => a.1 ≤ b.1)) :
    (rawAnchors hist).Pairwise (· ≤ ·) := by
  exact (List.pairwise_map.2 hm).sublist (rawAnchors_sublist hist)

private theorem dropWhile_not_eq_filter {α : Type} (ok : α → Bool) (xs : List α)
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

private theorem candidates_order (xs : List ℚ) (t : ℚ) (θ η : Bool)
    (hs : xs.Pairwise (· ≤ ·)) (ht : ∀ a ∈ xs, a ≤ t) :
    (candidates xs t θ η).Pairwise (· ≤ ·) := by
  cases θ <;> cases η <;> simp [candidates, List.pairwise_append, hs]
  exact ht

private theorem step_eq_filter (I : RV.Interval) (st : SinceQueueState) (t : ℚ) (θ η : Bool)
    (hs : st.anchors.Pairwise (· ≤ ·)) (ht : ∀ a ∈ st.anchors, a ≤ t) :
    (SinceQueue.step I st t θ η).2.anchors =
      (candidates st.anchors t θ η).filter (fun a => upperOkQ I (t - a)) := by
  unfold SinceQueue.step
  apply dropWhile_not_eq_filter
  exact (candidates_order _ t θ η hs ht).imp fun hab ha =>
    upper_at_anti I (sub_le_sub_left hab _) ha

theorem sinceQueue_inv_preserved (I : RV.Interval) (hist : List SinceEvent)
    (st : SinceQueueState) (t : ℚ) (θ η : Bool)
    (hm : hist.Pairwise (fun a b => a.1 ≤ b.1)) (ht : ∀ e ∈ hist, e.1 ≤ t)
    (h : SinceQueueInvariant I hist st) :
    SinceQueueInvariant I (hist ++ [(t, θ, η)]) (SinceQueue.step I st t θ η).2 := by
  have hraw : ∀ a ∈ rawAnchors hist, a ≤ t := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((rawAnchors_sublist hist).subset ha)
    exact ht e he
  have hst : st.anchors.Pairwise (· ≤ ·) := by
    rw [show st.anchors = _ from h, survivingAnchorsSpec]
    exact (anchors_order hist hm).sublist (List.filter_sublist ..)
  have hstt : ∀ a ∈ st.anchors, a ≤ t := by
    intro a ha
    rw [show st.anchors = _ from h, survivingAnchorsSpec] at ha
    exact hraw a (List.mem_filter.1 ha).1
  change (SinceQueue.step I st t θ η).2.anchors = _
  rw [step_eq_filter I st t θ η hst hstt, show st.anchors = _ from h]
  simp only [survivingAnchorsSpec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.map_some, Option.getD_some, rawAnchors_snoc]
  have hfilters : ((rawAnchors hist).filter (fun a =>
      upperOkQ I ((hist.getLast?.map Prod.fst).getD 0 - a))).filter (fun a => upperOkQ I (t-a)) =
      (rawAnchors hist).filter (fun a => upperOkQ I (t-a)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a ha
    have hl : (hist.getLast?.map Prod.fst).getD 0 ≤ t := by
      cases hh : hist.getLast? with
      | none =>
        have hemp : hist = [] := List.getLast?_eq_none_iff.1 hh
        simp [hemp, rawAnchors] at ha
      | some e => simpa [hh] using ht e (List.mem_of_getLast? hh)
    cases ha' : upperOkQ I (t - a)
    · simp
    · simp [upper_at_anti I (sub_le_sub_right hl a) ha']
  cases θ <;> cases η <;> simp [candidates, hfilters]

private def pushCount (e : SinceEvent) : Nat := if e.2.2 then 1 else 0

private def update (I : RV.Interval) (st : SinceQueueState) (e : SinceEvent) : SinceQueueState :=
  (SinceQueue.step I st e.1 e.2.1 e.2.2).2

private theorem update_size (I : RV.Interval) (st : SinceQueueState) (e : SinceEvent) :
    (update I st e).anchors.length ≤ st.anchors.length + pushCount e := by
  unfold update SinceQueue.step
  apply (List.length_dropWhile_le ..).trans
  rcases e with ⟨t, θ, η⟩
  cases θ <;> cases η <;> simp [candidates, pushCount]

/-- Count a push when `η` holds, plus each entry removed by clear or expiry.
    Cardinality loss counts removals because step only appends or drops entries. -/
@[no_expose] def stepCost (I : RV.Interval) (st : SinceQueueState) (e : SinceEvent) : Nat :=
  queueStepCost (fun s : SinceQueueState => s.anchors.length) pushCount (update I) st e

@[no_expose] def sinceQueueRunCost (I : RV.Interval) (hist : List SinceEvent) : Nat :=
  (runQueueCost (fun s : SinceQueueState => s.anchors.length) pushCount (update I) SinceQueue.empty hist).1

theorem sinceQueue_amortized_bound (I : RV.Interval) (hist : List SinceEvent) :
    sinceQueueRunCost I hist ≤ 2 * hist.length := by
  unfold sinceQueueRunCost
  apply runQueueCost_total_le_two_mul (fun s : SinceQueueState => s.anchors.length)
    pushCount (update I) SinceQueue.empty hist rfl (update_size I)
  intro e
  unfold pushCount
  split <;> omega

/-- At step `n` (where the prefix including that step has length `n`),
    at most `n` entries can be removed. Counting a push as well gives `n + 1`. -/
theorem sinceQueue_stepCost_le (I : RV.Interval) (st : SinceQueueState) (e : SinceEvent) (n : Nat)
    (hlen : st.anchors.length < n) : stepCost I st e ≤ n + 1 := by
  simp only [stepCost, queueStepCost, pushCount]
  split <;> omega

private theorem upper_zero_of_wellFormed (I : RV.Interval) (hI : I.WellFormed) :
    upperOkQ I 0 = true := by
  obtain ⟨hl, x, hx⟩ := hI
  obtain ⟨hlo, hup⟩ := (contains_iff_lowerOk_and_upperOk I x).1 hx
  have hl' : (0 : ℝ) ≤ (I.left : ℝ) := by exact_mod_cast hl
  have hix : (I.left : ℝ) ≤ x := by
    unfold CRV.Interval.lowerOk at hlo
    cases he : I.leftOpen
    · exact (show (I.left : ℝ) < x by simpa only [he] using hlo).le
    · simpa only [he] using hlo
  apply (upperOkQ_iff I 0).2
  simpa only [Rat.cast_zero] using upperOk_anti I (hl'.trans hix) hup

/-- A well-formed interval keeps a newly pushed age-zero anchor during the
expiry pass. At a step ending a prefix of length `n`, at most `n` logical
queue operations are needed. A batch expiry can attain this linear bound. -/
theorem sinceQueue_stepCost_le_of_wellFormed (I : RV.Interval) (hI : I.WellFormed)
    (st : SinceQueueState) (e : SinceEvent) (n : Nat) (hlen : st.anchors.length < n) :
    stepCost I st e ≤ n := by
  obtain ⟨t, θ, η⟩ := e
  cases η
  · simp only [stepCost, queueStepCost, pushCount, Bool.false_eq_true, ite_false, Nat.add_zero, Nat.zero_add]
    omega
  · have hn : 0 < (update I st (t, θ, true)).anchors.length := by
      have hzero := upper_zero_of_wellFormed I hI
      change 0 < (((if θ then st.anchors else []) ++ [t]).dropWhile
        (fun a => !upperOkQ I (t - a))).length
      rw [List.dropWhile_append]
      split <;> simp [hzero, List.dropWhile]
      split <;> simp
    simp only [stepCost, queueStepCost, pushCount, ite_true]
    omega

private theorem rawAnchors_mem (hist : List SinceEvent) (a : ℚ) :
    a ∈ rawAnchors hist ↔ ∃ (j : Nat) (hj : j < hist.length),
      hist[j].1 = a ∧ hist[j].2.2 = true ∧
        ∀ (k : Nat) (hk : k < hist.length), j < k → hist[k].2.1 = true := by
  induction hist with
  | nil => simp [rawAnchors]
  | cons e hist ih =>
    have heq : a ∈ rawAnchors (e :: hist) ↔
        (e.1 = a ∧ e.2.2 = true ∧ hist.all (fun e => e.2.1) = true) ∨ a ∈ rawAnchors hist := by
      rw [rawAnchors]
      split <;> rename_i hh
      · have hb := Bool.and_eq_true_iff.mp hh
        simp [List.mem_cons, hb, eq_comm (a := a)]
      · rw [Bool.and_eq_true_iff] at hh
        exact ⟨Or.inr, fun h => h.elim (fun h => (hh h.2).elim) id⟩
    rw [heq, ih]
    constructor
    · rintro (⟨he, heη, hAll⟩ | ⟨j, hj, he, heη, hg⟩)
      · refine ⟨0, by simp, he, heη, ?_⟩
        intro k hk hkj
        cases k with
        | zero => omega
        | succ k =>
          have hk' : k < hist.length := by simpa using hk
          exact List.all_eq_true.1 hAll (hist[k]'hk') (List.getElem_mem ..)
      · refine ⟨j + 1, by simpa using hj, he, heη, ?_⟩
        intro k hk hkj
        cases k with
        | zero => omega
        | succ k => exact hg k (by simpa using hk) (by omega)
    · rintro ⟨j, hj, he, heη, hg⟩
      cases j with
      | zero =>
        refine Or.inl ⟨he, heη, List.all_eq_true.2 ?_⟩
        intro e' he'
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he'
        exact hg (k + 1) (by simpa using hk) (by omega)
      | succ j =>
        exact Or.inr ⟨j, by simpa using hj, he, heη, fun k hk hjk =>
          hg (k + 1) (by simpa using hk) (by omega)⟩

def historyTimes (hist : List SinceEvent) : Array ℚ := (hist.map Prod.fst).toArray
def historyTheta (hist : List SinceEvent) : Array Bool := (hist.map (fun e => e.2.1)).toArray
def historyEta (hist : List SinceEvent) : Array Bool := (hist.map (fun e => e.2.2)).toArray

private theorem historyTimes_at (hist : List SinceEvent) (i : Nat) (hi : i < hist.length) :
    qAt (historyTimes hist) i = hist[i].1 := by
  simp [qAt, historyTimes, hi]

private theorem historyTheta_at (hist : List SinceEvent) (i : Nat) (hi : i < hist.length) :
    bAt (historyTheta hist) i = hist[i].2.1 := by
  simp [bAt, historyTheta, hi]

private theorem historyEta_at (hist : List SinceEvent) (i : Nat) (hi : i < hist.length) :
    bAt (historyEta hist) i = hist[i].2.2 := by
  simp [bAt, historyEta, hi]

private def firstLower (I : RV.Interval) (t : ℚ) : List ℚ → Bool
  | [] => false
  | a :: _ => lowerOkQ I (t - a)

private theorem firstLower_correct (I : RV.Interval) (t : ℚ) (xs : List ℚ)
    (hm : xs.Pairwise (· ≤ ·)) :
    firstLower I t xs = true ↔ ∃ a ∈ xs, lowerOkQ I (t - a) = true := by
  cases xs with
  | nil => simp [firstLower]
  | cons a xs =>
    constructor
    · exact fun h => ⟨a, List.mem_cons_self .., h⟩
    · rintro ⟨b, hb, h⟩
      rcases List.mem_cons.1 hb with hb | hb
      · subst b; exact h
      · exact lower_at_mono I (sub_le_sub_left ((List.pairwise_cons.1 hm).1 b hb) t) h

private theorem verdict_of_spec (I : RV.Interval) (hist : List SinceEvent) (t : ℚ) (θ η : Bool)
    (hm : (hist ++ [(t, θ, η)]).Pairwise (fun a b => a.1 ≤ b.1)) :
    let es := hist ++ [(t, θ, η)]
    firstLower I t (survivingAnchorsSpec I es) = true ↔
      sinceSpec (historyTimes es) (historyTheta es) (historyEta es) I hist.length := by
  let es := hist ++ [(t, θ, η)]
  have he : es.length = hist.length + 1 := by simp [es]
  have hl : es.getLast? = some (t, θ, η) := List.getLast?_concat
  have hti : qAt (historyTimes es) hist.length = t := by
    rw [historyTimes_at es _ (by omega)]
    simp [es, List.getElem_append_right]
  change firstLower I t (survivingAnchorsSpec I es) = true ↔
    sinceSpec (historyTimes es) (historyTheta es) (historyEta es) I hist.length
  have hsorted : (survivingAnchorsSpec I es).Pairwise (· ≤ ·) :=
    (anchors_order es hm).sublist (List.filter_sublist ..)
  rw [firstLower_correct I t (survivingAnchorsSpec I es) hsorted]
  simp only [survivingAnchorsSpec, hl, Option.map_some, Option.getD_some, List.mem_filter,
    rawAnchors_mem, sinceSpec, historyTimes, List.size_toArray, List.length_map]
  constructor
  · rintro ⟨a, ⟨⟨j, hj, hja, hη, hg⟩, hu⟩, hd⟩
    refine ⟨j, by omega, hj, ?_, ?_, ?_⟩
    · change containsQ I (qAt (historyTimes es) hist.length - qAt (historyTimes es) j) = true
      rw [hti, historyTimes_at es j hj, hja]
      exact Bool.and_eq_true_iff.2 ⟨hd, hu⟩
    · simpa only [historyEta_at es j hj] using hη
    · intro k hjk hki
      rw [historyTheta_at es k (by omega)]
      exact hg k (by omega) hjk
  · rintro ⟨j, hji, hj, hd, hη, hg⟩
    change containsQ I (qAt (historyTimes es) hist.length - qAt (historyTimes es) j) = true at hd
    rw [hti, historyTimes_at es j hj] at hd
    obtain ⟨hlo, hup⟩ := Bool.and_eq_true_iff.1 hd
    refine ⟨es[j].1, ⟨⟨j, hj, rfl, ?_, ?_⟩, hup⟩, hlo⟩
    · simpa only [historyEta_at es j hj] using hη
    · intro k hk hjk
      simpa only [historyTheta_at es k hk] using hg k hjk (by omega)

/-- The state after consuming the supplied history. -/
@[no_expose] def sinceQueueState (I : RV.Interval) (hist : List SinceEvent) : SinceQueueState :=
  hist.foldl (update I) SinceQueue.empty

theorem sinceQueue_state_correct (I : RV.Interval) (hist : List SinceEvent)
    (hm : hist.Pairwise (fun a b => a.1 ≤ b.1)) :
    SinceQueueInvariant I hist (sinceQueueState I hist) := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist e ih =>
    obtain ⟨t, θ, η⟩ := e
    have hb := List.pairwise_append.1 hm
    have hstep := sinceQueue_inv_preserved I hist (sinceQueueState I hist) t θ η hb.1
      (fun e he => hb.2.2 e he _ (List.mem_singleton_self _)) (ih hb.1)
    simpa only [sinceQueueState, List.foldl_append, List.foldl_cons, List.foldl_nil, update] using hstep

/-- After consuming `hist`, the next verdict equals the temporal specification
    on the prefix ending in the newly read event at index `hist.length`. -/
theorem sinceQueue_run_correct (I : RV.Interval) (_hI : I.WellFormed) (hist : List SinceEvent)
    (t : ℚ) (θ η : Bool) (hm : (hist ++ [(t, θ, η)]).Pairwise (fun a b => a.1 ≤ b.1)) :
    let es := hist ++ [(t, θ, η)]
    (SinceQueue.step I (sinceQueueState I hist) t θ η).1 = true ↔
      sinceSpec (historyTimes es) (historyTheta es) (historyEta es) I hist.length := by
  have hs := sinceQueue_state_correct I (hist ++ [(t, θ, η)]) hm
  change (sinceQueueState I (hist ++ [(t, θ, η)])).anchors = _ at hs
  simp only [sinceQueueState, List.foldl_append, List.foldl_cons, List.foldl_nil, update] at hs
  change firstLower I t (SinceQueue.step I (sinceQueueState I hist) t θ η).2.anchors = true ↔ _
  rw [show (SinceQueue.step I (sinceQueueState I hist) t θ η).2.anchors =
    survivingAnchorsSpec I (hist ++ [(t, θ, η)]) from hs]
  exact verdict_of_spec I hist t θ η hm

abbrev SingleAnchorState := Option ℚ

namespace SingleAnchor

private def candidate (st : SingleAnchorState) (t : ℚ) (θ η : Bool) : Option ℚ :=
  if η then some t else if θ then st else none

/-- Keep the newest eligible anchor. Clear precedes insertion, and expiration
is tested at most once. -/
@[no_expose] def step (I : RV.Interval) (st : SingleAnchorState) (t : ℚ) (θ η : Bool) :
    Bool × SingleAnchorState :=
  let a := (candidate st t θ η).filter (fun a => upperOkQ I (t - a))
  (a.isSome, a)

/-- A unit-cost budget for deciding which anchor to retain, performing one
upper-endpoint check, and returning the verdict and state. -/
@[no_expose] def stepCost (_I : RV.Interval) (st : SingleAnchorState) (t : ℚ) (θ η : Bool) : Nat :=
  (if η then 1 else if θ then 2 else 1) +
    (if (candidate st t θ η).isSome then 1 else 0) + 1

end SingleAnchor

private theorem latest_filter_eq {α : Type} (ok : α → Bool) (xs : List α)
    (h : xs.Pairwise (fun a b => ok a = true → ok b = true)) :
    (xs.filter ok).getLast? = xs.getLast?.filter ok := by
  cases hl : xs.getLast? with
  | none =>
    have he := List.getLast?_eq_none_iff.1 hl
    subst xs
    rfl
  | some a =>
    obtain ⟨prev, rfl⟩ := List.getLast?_eq_some_iff.1 hl
    cases ha : ok a
    · have hp := (List.pairwise_append.1 h).2.2
      have he : prev.filter ok = [] := by
        apply List.eq_nil_iff_forall_not_mem.2
        intro b hb
        obtain ⟨hb₁, hb₂⟩ := List.mem_filter.1 hb
        have hab := hp b hb₁ a (List.mem_singleton_self a) hb₂
        simp [ha] at hab
      simp [List.filter_append, ha, he, Option.filter]
    · simp [List.filter_append, ha, Option.filter]

private theorem latest_candidates (q : List ℚ) (t : ℚ) (θ η : Bool) :
    (candidates q t θ η).getLast? = SingleAnchor.candidate q.getLast? t θ η := by
  cases θ <;> cases η <;> simp [candidates, SingleAnchor.candidate]

private theorem firstLower_eq_isSome (I : RV.Interval) (t : ℚ) (q : List ℚ)
    (ht : ∀ a ∈ q, a ≤ t) (h0 : I.Contains (0 : ℝ)) :
    firstLower I t q = q.getLast?.isSome := by
  cases q with
  | nil => rfl
  | cons a xs =>
    have h := (contains_iff_lowerOk_and_upperOk I 0).1 h0
    have hl := lowerOk_mono I (show (0 : ℝ) ≤ ((t - a : ℚ) : ℝ) by
        exact_mod_cast sub_nonneg.mpr (ht a (List.mem_cons_self ..))) h.1
    have hh := (lowerOkQ_iff ..).2 hl
    simp [firstLower, hh]

/-- The refinement invariant relates the option to the newest FIFO entry. -/
theorem singleAnchor_correct (I : RV.Interval) (h0 : I.Contains (0 : ℝ))
    (q : SinceQueueState) (s : SingleAnchorState) (t : ℚ) (θ η : Bool)
    (hs : s = q.anchors.getLast?) (hm : q.anchors.Pairwise (· ≤ ·))
    (ht : ∀ a ∈ q.anchors, a ≤ t) :
    (SingleAnchor.step I s t θ η).1 = (SinceQueue.step I q t θ η).1 ∧
      (SingleAnchor.step I s t θ η).2 = (SinceQueue.step I q t θ η).2.anchors.getLast? := by
  let ok := fun a => upperOkQ I (t - a)
  have hf := step_eq_filter I q t θ η hm ht
  have hpair := (candidates_order q.anchors t θ η hm ht).imp (S := fun a b => ok a = true → ok b = true)
    (fun hb ha => upper_at_anti I (sub_le_sub_left hb _) ha)
  have hstate : (SingleAnchor.step I s t θ η).2 = (SinceQueue.step I q t θ η).2.anchors.getLast? := by
    change (SingleAnchor.candidate s t θ η).filter ok = _
    rw [hf, latest_filter_eq ok _ hpair, latest_candidates, hs]
  refine ⟨?_, hstate⟩
  change (SingleAnchor.step I s t θ η).2.isSome =
    firstLower I t (SinceQueue.step I q t θ η).2.anchors
  rw [hstate, firstLower_eq_isSome I t _ _ h0]
  intro a ha
  rw [hf] at ha
  have hb := (List.mem_filter.1 ha).1
  cases θ <;> cases η <;> simp only [candidates, Bool.false_eq_true, ite_false, ite_true,
    List.nil_append, List.append_nil, List.mem_nil_iff, List.mem_singleton, List.mem_append] at hb
  · subst a; exact le_rfl
  · exact ht a hb
  · rcases hb with ha | rfl
    · exact ht a ha
    · exact le_rfl

theorem singleAnchor_worstCase_O1 (I : RV.Interval) (s : SingleAnchorState) (t : ℚ) (θ η : Bool) :
    SingleAnchor.stepCost I s t θ η ≤ 4 ∧
      ((SingleAnchor.step I s t θ η).2.toList).length ≤ 1 := by
  constructor
  · unfold SingleAnchor.stepCost
    cases θ <;> cases η <;> cases s <;> simp [SingleAnchor.candidate]
  · cases h : (SingleAnchor.step I s t θ η).2 <;> simp

end CrvBlock4
