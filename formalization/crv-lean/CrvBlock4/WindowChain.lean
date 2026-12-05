module

public import CrvBase
public import CrvBlock2

@[expose] public section

namespace CrvBlock4

open CRV

/-- Right-to-left suffix chain.  A newly appended item removes all older
    representatives that it dominates, while preserving the representatives
    strictly larger than it. -/
def windowChain {β : Type} [LinearOrder β] : List (ℚ × β) → List (ℚ × β) :=
  List.foldl (fun acc x => acc.filter (fun q => decide (x.2 < q.2)) ++ [x]) []

theorem windowChain_append {β : Type} [LinearOrder β]
    (xs : List (ℚ × β)) (p : ℚ × β) :
    windowChain (xs ++ [p]) =
      (windowChain xs).filter (fun q => decide (p.2 < q.2)) ++ [p] := by
  simp [windowChain, List.foldl_append]

/-- The head survives exactly when it is stronger than every later entry.
Equal bounds keep the later occurrence. -/
theorem windowChain_cons {β : Type} [LinearOrder β] (a : ℚ × β) (xs : List (ℚ × β)) :
    windowChain (a :: xs) =
      if xs.all (fun b => decide (b.2 < a.2)) then a :: windowChain xs else windowChain xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [windowChain]
  | append_singleton xs p ih =>
    rw [← List.cons_append, windowChain_append, ih, windowChain_append, List.all_append]
    cases xs.all (fun b => decide (b.2 < a.2)) <;>
      by_cases hp : p.2 < a.2 <;> simp [hp]

theorem windowChain_sublist {β : Type} [LinearOrder β]
    (xs : List (ℚ × β)) : (windowChain xs).Sublist xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [windowChain]
  | append_singleton xs p ih =>
      rw [windowChain_append]
      apply List.Sublist.append
      · exact (List.Sublist.filter _ ih).trans List.filter_sublist
      · exact List.Sublist.refl _

theorem windowChain_decreasing {β : Type} [LinearOrder β]
    (xs : List (ℚ × β)) :
    (windowChain xs).Pairwise (fun a b => b.2 < a.2) := by
  induction xs using List.reverseRecOn with
  | nil => simp [windowChain]
  | append_singleton xs p ih =>
      rw [windowChain_append]
      apply List.pairwise_append.2
      refine ⟨List.Pairwise.filter _ ih, by simp, ?_⟩
      intro q hq b hb
      simp only [List.mem_singleton] at hb
      subst b
      simp only [List.mem_filter] at hq
      exact of_decide_eq_true hq.2

theorem windowChain_filter_time {β : Type} [LinearOrder β] (cut : ℚ)
    (xs : List (ℚ × β)) (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (windowChain xs).filter (fun a => decide (cut ≤ a.1)) =
      windowChain (xs.filter (fun a => decide (cut ≤ a.1))) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    let ok := fun a : ℚ × β => decide (cut ≤ a.1)
    let stronger := fun a : ℚ × β => decide (p.2 < a.2)
    have hb := List.pairwise_append.1 hm
    change (windowChain (xs ++ [p])).filter ok = windowChain ((xs ++ [p]).filter ok)
    have hmove : ((windowChain xs).filter stronger).filter ok =
        ((windowChain xs).filter ok).filter stronger := by
      simp only [List.filter_filter, Bool.and_comm]
    rw [windowChain_append, List.filter_append, List.filter_append, hmove, ih hb.1]
    by_cases h : cut ≤ p.1
    · have hp : [p].filter ok = [p] := by simp [ok, h]
      rw [hp, windowChain_append]
    · have hp : [p].filter ok = [] := by simp [ok, h]
      have hx : xs.filter ok = [] := List.filter_eq_nil_iff.2 fun a ha ho =>
        h ((of_decide_eq_true ho).trans (hb.2.2 a ha p (List.mem_singleton_self _)))
      rw [hp, hx]
      rfl

/-- Any removed bound is covered by a surviving bound at least as strong
and at least as recent. -/
theorem windowChain_covers {β : Type} [LinearOrder β] (xs : List (ℚ × β))
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) (a : ℚ × β) (ha : a ∈ xs) :
    ∃ b ∈ windowChain xs, a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton xs p ih =>
    rw [windowChain_append]
    have hb := List.pairwise_append.1 hm
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨b, hb', htime, hbound⟩ := ih hb.1 ha
      by_cases h : p.2 < b.2
      · exact ⟨b, List.mem_append_left _ (List.mem_filter.2 ⟨hb', decide_eq_true h⟩), htime, hbound⟩
      · exact ⟨p, List.mem_append_right _ (List.mem_singleton_self _),
          hb.2.2 a ha p (List.mem_singleton_self _), hbound.trans (le_of_not_gt h)⟩
    · exact ⟨a, List.mem_append_right _ (List.mem_singleton_self _), le_rfl, le_rfl⟩

private theorem fold_max_le_iff {β : Type} [LinearOrder β] (xs : List (ℚ × β)) (s v : β) :
    xs.foldl (fun b p => max b p.2) s ≤ v ↔ s ≤ v ∧ ∀ p ∈ xs, p.2 ≤ v := by
  induction xs generalizing s with
  | nil => simp
  | cons p xs ih => simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]

/-- The first remaining item gives the extremal bound, with `bot` for an empty chain. -/
theorem windowChain_head_fold {β : Type} [LinearOrder β] (xs : List (ℚ × β)) (bot : β)
    (hbot : ∀ b, bot ≤ b) (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    ((windowChain xs).head?.map Prod.snd).getD bot = xs.foldl (fun b p => max b p.2) bot := by
  cases h : windowChain xs with
  | nil =>
    have hx : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro a ha
      obtain ⟨b, hb, _⟩ := windowChain_covers xs hm a ha
      rw [h] at hb
      exact List.not_mem_nil hb
    simp [hx]
  | cons top more =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    have ht : top ∈ xs := (windowChain_sublist xs).subset (by rw [h]; simp)
    have hc := windowChain_decreasing xs
    rw [h, List.pairwise_cons] at hc
    apply le_antisymm
    · exact (fold_max_le_iff xs bot _).1 le_rfl |>.2 top ht
    · apply (fold_max_le_iff xs bot _).2
      refine ⟨hbot _, fun a ha => ?_⟩
      obtain ⟨b, hb, _, hd⟩ := windowChain_covers xs hm a ha
      rw [h, List.mem_cons] at hb
      exact hd.trans (hb.elim (fun he => by rw [he]) (fun he => (hc.1 _ he).le))

end CrvBlock4
