module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SortedCells

@[expose] public section

namespace CRV

theorem merge_eq_merge_take_append_merge_drop
    {xs ys : List ℚ} {i j : Nat}
    (hxs : xs.Pairwise (· ≤ ·)) (hys : ys.Pairwise (· ≤ ·))
    (hcross₁ : ∀ a ∈ xs.take i, ∀ b ∈ ys.drop j, a ≤ b)
    (hcross₂ : ∀ a ∈ ys.take j, ∀ b ∈ xs.drop i, a ≤ b) :
    List.merge xs ys (fun a b => decide (a ≤ b)) =
      List.merge (xs.take i) (ys.take j) (fun a b => decide (a ≤ b)) ++
        List.merge (xs.drop i) (ys.drop j) (fun a b => decide (a ≤ b)) := by
  let cmp := fun a b : ℚ => decide (a ≤ b)
  have hp := List.merge_perm_append (xs := xs.take i) (ys := ys.take j) cmp
  have hq := List.merge_perm_append (xs := xs.drop i) (ys := ys.drop j) cmp
  have hswap : ((xs.take i ++ ys.take j) ++ (xs.drop i ++ ys.drop j)).Perm
      ((xs.take i ++ xs.drop i) ++ (ys.take j ++ ys.drop j)) := by
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := ys.take j) (l₂ := xs.drop i)).append_right
        (ys.drop j)).append_left (xs.take i)
  have hperm := (hp.append hq).trans hswap
  rw [List.take_append_drop, List.take_append_drop] at hperm
  refine List.Perm.eq_of_pairwise' (r := fun a b : ℚ => a ≤ b) ?_ ?_
    ((List.merge_perm_append (xs := xs) (ys := ys) cmp).trans hperm.symm)
  · exact hxs.merge hys
  · apply List.pairwise_append.mpr
    refine ⟨hxs.take.merge hys.take, hxs.drop.merge hys.drop, ?_⟩
    intro a ha b hb
    rw [List.mem_merge] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hxs.rel_of_mem_take_of_mem_drop ha hb
    · exact hcross₁ a ha b hb
    · exact hcross₂ a ha b hb
    · exact hys.rel_of_mem_take_of_mem_drop ha hb

end CRV
