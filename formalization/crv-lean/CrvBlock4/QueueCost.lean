module

public import CrvBase
public import CrvBlock2

@[expose] public section

namespace CrvBlock4

/-! Generic potential accounting for FIFO-style queues.  `size` is the
potential, while `push` counts newly inserted entries.  A transition is
charged for the insertion and for every entry which disappears from the
potential. -/

def queueStepCost (size : σ → Nat) (push : α → Nat)
    (step : σ → α → σ) (s : σ) (a : α) : Nat :=
  push a + (size s + push a - size (step s a))

def runQueueCost (size : σ → Nat) (push : α → Nat)
    (step : σ → α → σ) (s : σ) : List α → Nat × σ
  | [] => (0, s)
  | a :: xs =>
      let r := runQueueCost size push step (step s a) xs
      (queueStepCost size push step s a + r.1, r.2)

theorem queueStepCost_potential
    (size : σ → Nat) (push : α → Nat) (step : σ → α → σ)
    (s : σ) (a : α)
    (hstep : size (step s a) ≤ size s + push a) :
    queueStepCost size push step s a + size (step s a) =
      size s + 2 * push a := by
  unfold queueStepCost
  omega

theorem runQueueCost_potential
    (size : σ → Nat) (push : α → Nat) (step : σ → α → σ)
    (s : σ) (xs : List α)
    (hstep : ∀ s a, size (step s a) ≤ size s + push a) :
    let r := runQueueCost size push step s xs
    r.1 + size r.2 = size s + 2 * (xs.map push).sum := by
  induction xs generalizing s with
  | nil => simp [runQueueCost]
  | cons a xs ih =>
      simp only [runQueueCost]
      let r := runQueueCost size push step (step s a) xs
      have hs := queueStepCost_potential size push step s a (hstep s a)
      have hr := ih (step s a)
      dsimp [r] at hr ⊢
      simp only [List.map_cons, List.sum_cons]
      omega

theorem runQueueCost_total_le
    (size : σ → Nat) (push : α → Nat) (step : σ → α → σ)
    (s : σ) (xs : List α)
    (hstep : ∀ s a, size (step s a) ≤ size s + push a)
    (hpush : ∀ a, push a ≤ 1) :
    (runQueueCost size push step s xs).1 +
        size (runQueueCost size push step s xs).2 ≤
      size s + 2 * xs.length := by
  have hp : (xs.map push).sum ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hpush a
        omega
  have hpot := runQueueCost_potential size push step s xs hstep
  omega

theorem runQueueCost_total_le_two_mul
    (size : σ → Nat) (push : α → Nat) (step : σ → α → σ)
    (empty : σ) (xs : List α) (hempty : size empty = 0)
    (hstep : ∀ s a, size (step s a) ≤ size s + push a)
    (hpush : ∀ a, push a ≤ 1) :
    (runQueueCost size push step empty xs).1 ≤ 2 * xs.length := by
  have h := runQueueCost_total_le size push step empty xs hstep hpush
  have hp := Nat.zero_le (size (runQueueCost size push step empty xs).2)
  simpa [hempty] using (le_trans (Nat.le_add_right _ _) h)

end CrvBlock4
