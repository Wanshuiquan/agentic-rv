module

public import CrvBase
public import CrvBlock2

@[expose] public section

namespace CrvBlock4

open CRV

private inductive ScanTree where
  | empty
  | leaf (index value : Nat)
  | fork (maximum : Nat) (left right : ScanTree)

private def ScanTree.maximum : ScanTree → Nat
  | .empty => 0
  | .leaf _ x => x
  | .fork x _ _ => x

private def ScanTree.build (f : Nat → Nat) (start : Nat) : (count : Nat) → ScanTree
  | 0 => .empty
  | 1 => .leaf start (f start)
  | n + 2 =>
    let leftSize := (n + 2) / 2
    let left := build f start leftSize
    let right := build f (start + leftSize) (n + 2 - leftSize)
    .fork (max left.maximum right.maximum) left right
termination_by count => count
decreasing_by all_goals omega

private def ScanTree.emit (carry : Nat) (out : Array Nat) : ScanTree → Array Nat
  | .empty => out
  | .leaf i x => out.set! i (max carry x)
  | .fork _ l r => r.emit (max carry l.maximum) (l.emit carry out)

private theorem ScanTree.emit_size (tree : ScanTree) (carry : Nat) (out : Array Nat) :
    (tree.emit carry out).size = out.size := by
  induction tree generalizing carry out with
  | empty => rfl
  | leaf i x => simp [emit]
  | fork m l r ihl ihr => simp only [emit, ihr, ihl]

private theorem build_maximum_gt (f : Nat → Nat) (start count k : Nat) :
    k < (ScanTree.build f start count).maximum ↔
      ∃ j, start ≤ j ∧ j < start + count ∧ k < f j := by
  induction count using Nat.strong_induction_on generalizing start with
  | ind count ih =>
    match count with
    | 0 => simp [ScanTree.build, ScanTree.maximum]; omega
    | 1 =>
      simp only [ScanTree.build, ScanTree.maximum]
      constructor
      · intro h
        exact ⟨start, by omega, by omega, h⟩
      · rintro ⟨j, h₁, h₂, h⟩
        obtain rfl : j = start := by omega
        exact h
    | n + 2 =>
      let left := (n + 2) / 2
      rw [ScanTree.build]
      change k < max (ScanTree.build f start left).maximum
        (ScanTree.build f (start + left) (n + 2 - left)).maximum ↔ _
      have hl : left < n + 2 := by dsimp [left]; omega
      have hr : n + 2 - left < n + 2 := by dsimp [left]; omega
      rw [lt_max_iff, ih left hl start, ih (n + 2 - left) hr (start + left)]
      constructor
      · rintro (⟨j, h₁, h₂, hj⟩ | ⟨j, h₁, h₂, hj⟩) <;> exact ⟨j, by omega, by omega, hj⟩
      · rintro ⟨j, h₁, h₂, hj⟩
        by_cases h : j < start + left
        · exact Or.inl ⟨j, h₁, h, hj⟩
        · exact Or.inr ⟨j, by omega, by omega, hj⟩

private theorem build_emit_outside (f : Nat → Nat) (start count carry : Nat) (out : Array Nat)
    (i : Nat) (hi : i < start ∨ start + count ≤ i) :
    ((ScanTree.build f start count).emit carry out)[i]! = out[i]! := by
  induction count using Nat.strong_induction_on generalizing start carry out with
  | ind count ih =>
    match count with
    | 0 => simp [ScanTree.build, ScanTree.emit]
    | 1 =>
      simp only [ScanTree.build, ScanTree.emit]
      exact Array.getElem!_set!_ne out start i _ (by omega)
    | n + 2 =>
      let left := (n + 2) / 2
      rw [ScanTree.build]
      change ((ScanTree.build f (start + left) (n + 2 - left)).emit _
        ((ScanTree.build f start left).emit carry out))[i]! = out[i]!
      have hl : left < n + 2 := by dsimp [left]; omega
      have hr : n + 2 - left < n + 2 := by dsimp [left]; omega
      rw [ih (n + 2 - left) hr (start + left) _ _ (by omega), ih left hl start _ _ (by omega)]

private theorem build_emit_inside (f : Nat → Nat) (start count carry : Nat) (out : Array Nat)
    (i k : Nat) (hs : start + count ≤ out.size) (hlo : start ≤ i) (hhi : i < start + count) :
    k < ((ScanTree.build f start count).emit carry out)[i]! ↔
      k < carry ∨ ∃ j, start ≤ j ∧ j ≤ i ∧ k < f j := by
  induction count using Nat.strong_induction_on generalizing start carry out with
  | ind count ih =>
    match count with
    | 0 => omega
    | 1 =>
      have he : i = start := by omega
      subst i
      simp only [ScanTree.build, ScanTree.emit,
        Array.getElem!_set!_self out start (max carry (f start)) (by omega), lt_max_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨start, by omega, by omega, h⟩
      · rintro (h | ⟨j, h₁, h₂, h⟩)
        · exact Or.inl h
        · obtain rfl : j = start := by omega
          exact Or.inr h
    | n + 2 =>
      let left := (n + 2) / 2
      let lt := ScanTree.build f start left
      rw [ScanTree.build]
      change k < ((ScanTree.build f (start + left) (n + 2 - left)).emit
        (max carry lt.maximum) (lt.emit carry out))[i]! ↔ _
      have hl : left < n + 2 := by dsimp [left]; omega
      have hr : n + 2 - left < n + 2 := by dsimp [left]; omega
      by_cases h : i < start + left
      · rw [build_emit_outside _ _ _ _ _ i (Or.inl h)]
        exact ih left hl start carry out (by omega) hlo h
      · have ho : (lt.emit carry out).size = out.size := ScanTree.emit_size ..
        rw [ih (n + 2 - left) hr (start + left) _ _ (by omega) (by omega) (by omega),
          lt_max_iff, build_maximum_gt]
        constructor
        · rintro ((hc | ⟨j, h₁, h₂, hj⟩) | ⟨j, h₁, h₂, hj⟩)
          · exact Or.inl hc
          · exact Or.inr ⟨j, h₁, by omega, hj⟩
          · exact Or.inr ⟨j, by omega, h₂, hj⟩
        · rintro (hc | ⟨j, h₁, h₂, hj⟩)
          · exact Or.inl (Or.inl hc)
          · by_cases hb : j < start + left
            · exact Or.inl (Or.inr ⟨j, h₁, hb, hj⟩)
            · exact Or.inr ⟨j, by omega, h₂, hj⟩

/-- Inclusive prefix scan with a balanced upsweep and a downsweep. The
children of a downsweep can write their disjoint ranges concurrently. -/
@[no_expose] def prefixMaxScan (n : Nat) (leaf : Nat → Nat) : Array Nat :=
  (ScanTree.build leaf 0 n).emit 0 (Array.replicate n 0)

theorem prefixMaxScan_size (n : Nat) (leaf : Nat → Nat) : (prefixMaxScan n leaf).size = n := by
  rw [prefixMaxScan, ScanTree.emit_size, Array.size_replicate]

theorem prefixMaxScan_correct (n : Nat) (leaf : Nat → Nat) (i k : Nat) (hi : i < n) :
    k < (prefixMaxScan n leaf)[i]! ↔ ∃ j ≤ i, k < leaf j := by
  unfold prefixMaxScan
  simpa only [Nat.zero_le, true_and, Nat.not_lt_zero, false_or] using
    build_emit_inside leaf 0 n 0 (Array.replicate n 0) i k (by simp) (Nat.zero_le i) (by omega)

private def ScanTree.cost : ScanTree → Cost
  | .empty => Cost.zero
  | .leaf _ _ => Cost.step 2 2
  | .fork _ l r => (l.cost.par r.cost).seq (Cost.step 2 2)

private theorem build_cost (leaf : Nat → Nat) (start n : Nat) :
    let c := (ScanTree.build leaf start n).cost
    c.work ≤ 4 * n - 2 ∧ c.span ≤ 2 * (Nat.clog 2 n + 1) := by
  induction n using Nat.strong_induction_on generalizing start with
  | ind n ih =>
    match n with
    | 0 => simp [ScanTree.build, ScanTree.cost]
    | 1 => simp [ScanTree.build, ScanTree.cost]
    | n + 2 =>
      rw [ScanTree.build]
      let l := (n + 2) / 2
      let r := n + 2 - l
      have hl : l < n + 2 := by dsimp [l]; omega
      have hr : r < n + 2 := by dsimp [r, l]; omega
      have hsum : l + r = n + 2 := by dsimp [r]; omega
      have hl₀ : 0 < l := by dsimp [l]; omega
      have hr₀ : 0 < r := by dsimp [r, l]; omega
      obtain ⟨hlw, hls⟩ := ih l hl start
      obtain ⟨hrw, hrs⟩ := ih r hr (start + l)
      change _ ∧ _ ≤ 2 * (Nat.clog 2 (n + 2) + 1)
      simp only [ScanTree.cost, Cost.seq_work, Cost.par_work, Cost.step_work,
        Cost.seq_span, Cost.par_span, Cost.step_span]
      constructor
      · change (ScanTree.build leaf start l).cost.work +
          (ScanTree.build leaf (start + l) r).cost.work + 2 ≤ _
        omega
      · change max (ScanTree.build leaf start l).cost.span
          (ScanTree.build leaf (start + l) r).cost.span + 2 ≤ _
        rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n + 2)]
        have hl' : l ≤ (n + 2 + 2 - 1) / 2 := by dsimp [l]; omega
        have hr' : r ≤ (n + 2 + 2 - 1) / 2 := by dsimp [r, l]; omega
        have hlg := Nat.clog_mono_right 2 hl'
        have hrg := Nat.clog_mono_right 2 hr'
        have hmax : max (ScanTree.build leaf start l).cost.span
            (ScanTree.build leaf (start + l) r).cost.span ≤
                2 * (Nat.clog 2 ((n + 2 + 2 - 1) / 2) + 1) :=
          max_le (by omega) (by omega)
        omega

/-- The modeled execution charges each upsweep node and each downsweep node,
    plus initialization of the indexed output. Sibling branches can run in parallel. -/
@[no_expose] def prefixMaxScanWithCost (n : Nat) (leaf : Nat → Nat) : Array Nat × Cost :=
  (prefixMaxScan n leaf, (Cost.step n 1).seq (ScanTree.build leaf 0 n).cost)

theorem prefixMaxScanWithCost_fst (n : Nat) (leaf : Nat → Nat) :
    (prefixMaxScanWithCost n leaf).1 = prefixMaxScan n leaf := by simp only [prefixMaxScanWithCost]

theorem prefixMaxScan_work_span (n : Nat) (leaf : Nat → Nat) :
    let c := (prefixMaxScanWithCost n leaf).2
    c.work ≤ 5 * n ∧ c.span ≤ 2 * (Nat.clog 2 n + 1) + 1 := by
  obtain ⟨hw, hs⟩ := build_cost leaf 0 n
  simp only [prefixMaxScanWithCost, Cost.seq_work, Cost.step_work, Cost.seq_span, Cost.step_span]
  omega

end CrvBlock4
