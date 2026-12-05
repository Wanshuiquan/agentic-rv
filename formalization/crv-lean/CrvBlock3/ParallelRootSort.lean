module

public import CrvBase
public import CrvBlock1
public import CrvBlock2

@[expose] public section

namespace CRV

/-! Indexed binary search used by the rank merge.  `firstTrue` is written with
an explicit half-open interval, so every probe shrinks the search interval. -/

def firstTrue (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : hi = 0 then lo
  else
    let m := hi / 2
    if p (lo + m) then firstTrue p lo m
    else firstTrue p (lo + m + 1) (hi - m - 1)
termination_by hi
decreasing_by
  · have hm : hi / 2 < hi := by omega
    exact hm
  ·
    have hp : 0 < hi := Nat.pos_of_ne_zero h
    have hm : hi / 2 < hi := by omega
    have hsub : 0 < hi - hi / 2 := Nat.sub_pos_of_lt hm
    have hx := Nat.sub_lt hsub (show 0 < (1 : Nat) by decide)
    calc
      hi - hi / 2 - 1 < hi - hi / 2 := hx
      _ ≤ hi := Nat.sub_le _ _

theorem firstTrue_bounds (p : Nat → Bool) (start n : Nat) :
    start ≤ firstTrue p start n ∧ firstTrue p start n ≤ start + n := by
  induction n using Nat.strong_induction_on generalizing start with
  | ind n ih =>
      rw [firstTrue]
      split
      · omega
      · let m := n / 2
        dsimp
        split
        · have hm : m < n := by
            dsimp [m]
            omega
          obtain ⟨hl, hu⟩ := ih m hm start
          dsimp [m] at hl hu ⊢
          omega
        · have hm : n - m - 1 < n := by
            dsimp [m]
            omega
          obtain ⟨hl, hu⟩ := ih (n - m - 1) hm (start + m + 1)
          dsimp [m] at hl hu ⊢
          omega

theorem firstTrue_spec (p : Nat → Bool) (start n : Nat)
    (hmono : ∀ ⦃i j : Nat⦄, i ≤ j → p i = true → p j = true) :
    (firstTrue p start n < start + n → p (firstTrue p start n) = true) ∧
      (∀ i, start ≤ i → i < firstTrue p start n → p i = false) := by
  induction n using Nat.strong_induction_on generalizing start with
  | ind n ih =>
      rw [firstTrue]
      split
      · constructor
        · omega
        · intro i hsi hir
          omega
      · let m := n / 2
        dsimp
        split
        · obtain ⟨hh, hf⟩ := ih m (by dsimp [m]; omega) start
          dsimp [m] at hh hf ⊢
          constructor
          · intro hz
            by_cases hz' : firstTrue p start m < start + m
            · exact hh hz'
            · have he : firstTrue p start m = start + m := by
                have hb := firstTrue_bounds p start m
                omega
              simpa [he, m] using ‹p (start + m) = true›
          · intro i hsi hir
            exact hf i hsi hir
        · obtain ⟨hh, hf⟩ := ih (n - m - 1) (by dsimp [m]; omega)
              (start + m + 1)
          dsimp [m] at hh hf ⊢
          constructor
          · intro hz
            apply hh
            omega
          · intro i hsi hir
            by_cases him : i ≤ start + m
            · by_cases hi : p i = true
              · have hm : p (start + m) = true := hmono (by omega) hi
                simp_all [m]
              · cases h : p i <;> simp_all
            · exact hf i (by omega) (by omega)

def firstTrueWithProbes (p : Nat → Bool) (start n : Nat) : Nat × Nat :=
  if h : n = 0 then (start, 0)
  else
    let m := n / 2
    if p (start + m) then
      let r := firstTrueWithProbes p start m
      (r.1, r.2 + 1)
    else
      let r := firstTrueWithProbes p (start + m + 1) (n - m - 1)
      (r.1, r.2 + 1)
termination_by n
decreasing_by
  · have : 0 < n := Nat.pos_of_ne_zero h
    omega
  · have : 0 < n := Nat.pos_of_ne_zero h
    have hm : n / 2 < n := by omega
    omega

theorem firstTrueWithProbes_fst (p : Nat → Bool) (start n : Nat) :
    (firstTrueWithProbes p start n).1 = firstTrue p start n := by
  induction n using Nat.strong_induction_on generalizing start with
  | ind n ih =>
      rw [firstTrueWithProbes, firstTrue]
      split
      · rfl
      · let m := n / 2
        dsimp
        split
        · rw [ih m (by dsimp [m]; omega) start]
        · rw [ih (n - m - 1) (by dsimp [m]; omega) (start + m + 1)]

theorem firstTrueWithProbes_snd (p : Nat → Bool) (start n : Nat) :
    (firstTrueWithProbes p start n).2 ≤ Nat.clog 2 (n + 1) := by
  induction n using Nat.strong_induction_on generalizing start with
  | ind n ih =>
      rw [firstTrueWithProbes]
      split
      · simp
      · let m := n / 2
        dsimp
        split
        · have hm : m < n := by dsimp [m]; omega
          have hc := ih m hm start
          dsimp [m] at hc
          rw [Nat.clog_of_one_lt (b := 2) (by decide) (by omega : 1 < n + 1)]
          have hsize : m + 1 ≤ (n + 2) / 2 := by dsimp [m]; omega
          dsimp [m] at hsize
          have hclog := Nat.clog_mono_right 2 hsize
          have hclog' := Nat.clog_mono_right 2 (show (n + 2) / 2 ≤
              (n + 1 + 2 - 1) / 2 by omega)
          omega
        · have hm : n - m - 1 < n := by dsimp [m]; omega
          have hc := ih (n - m - 1) hm (start + m + 1)
          dsimp [m] at hc
          rw [Nat.clog_of_one_lt (b := 2) (by decide) (by omega : 1 < n + 1)]
          have hsize : (n - m - 1) + 1 ≤ (n + 2) / 2 := by dsimp [m]; omega
          dsimp [m] at hsize
          have hclog := Nat.clog_mono_right 2 hsize
          have hclog' := Nat.clog_mono_right 2 (show (n + 2) / 2 ≤
              (n + 1 + 2 - 1) / 2 by omega)
          omega

end CRV
