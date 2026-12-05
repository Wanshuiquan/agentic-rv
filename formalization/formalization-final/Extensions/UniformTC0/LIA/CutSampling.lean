module

public import Extensions.UniformTC0.LIA.SamplingBoundary

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA


lemma emod_le_self_of_nonneg {a m : Int} (hm : 0 < m) (ha : 0 ≤ a) :
    a % m ≤ a := by
  have hq : 0 ≤ a / m := Int.ediv_nonneg ha (le_of_lt hm)
  have hp : 0 ≤ m * (a / m) := mul_nonneg (le_of_lt hm) hq
  have h := Int.emod_add_mul_ediv a m
  linarith

lemma dvd_emod_sub_self (a m : Int) : m ∣ a % m - a := by
  refine ⟨-(a / m), ?_⟩
  calc
    a % m - a = -(m * (a / m)) := by
      linarith [Int.emod_add_mul_ediv a m]
    _ = m * (-(a / m)) := by ring

lemma dvd_sub_emod_self (a m : Int) : m ∣ a - a % m := by
  refine ⟨a / m, ?_⟩
  linarith [Int.emod_add_mul_ediv a m]

lemma emod_eq_emod_of_dvd_sub {a b m : Int} (h : m ∣ a - b) :
    a % m = b % m := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact (Int.dvd_iff_emod_eq_zero).mp h

theorem sampleAbove_spec (a x m : Int) (hm : 0 < m) (hax : a < x) :
    let y := a + 1 + (x - a - 1) % m;
    a < y ∧ y ≤ x ∧ y ≤ a + m ∧ y % m = x % m := by
  dsimp only
  have hd0 : 0 ≤ x - a - 1 := by omega
  have hr0 : 0 ≤ (x - a - 1) % m := Int.emod_nonneg _ (ne_of_gt hm)
  have hrm : (x - a - 1) % m < m := Int.emod_lt_of_pos _ hm
  have hrle : (x - a - 1) % m ≤ x - a - 1 :=
    emod_le_self_of_nonneg hm hd0
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply emod_eq_emod_of_dvd_sub
  rw [show a + 1 + (x - a - 1) % m - x =
      (x - a - 1) % m - (x - a - 1) by ring]
  exact dvd_emod_sub_self (x - a - 1) m

theorem sampleBelow_spec (b x m : Int) (hm : 0 < m) (hxb : x < b) :
    let y := b - 1 - (b - 1 - x) % m;
    y < b ∧ x ≤ y ∧ b - m ≤ y ∧ y % m = x % m := by
  dsimp only
  have hd0 : 0 ≤ b - 1 - x := by omega
  have hr0 : 0 ≤ (b - 1 - x) % m := Int.emod_nonneg _ (ne_of_gt hm)
  have hrm : (b - 1 - x) % m < m := Int.emod_lt_of_pos _ hm
  have hrle : (b - 1 - x) % m ≤ b - 1 - x :=
    emod_le_self_of_nonneg hm hd0
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply emod_eq_emod_of_dvd_sub
  rw [show b - 1 - (b - 1 - x) % m - x =
      (b - 1 - x) - (b - 1 - x) % m by ring]
  exact dvd_sub_emod_self (b - 1 - x) m
/-- Two integers have the same strict-order and equality type over all cuts. -/
def SameCutOrder (cuts : Finset Int) (x y : Int) : Prop :=
  ∀ k ∈ cuts, (x < k ↔ y < k) ∧ (x = k ↔ y = k)

/-- A finite set containing a full residue interval and a radius-`m`
neighborhood of every cut. -/
def cutSamples (cuts : Finset Int) (m : Int) : Finset Int :=
  Finset.Ico 0 m ∪ cuts.biUnion (fun a => Finset.Icc (a - m) (a + m))

/-- If `a` is the greatest cut below `x`, the canonical congruent point just
above `a` belongs to `cutSamples` and has the same cut-order type as `x`. -/
theorem exists_sample_of_greatest_lower_cut
    (cuts : Finset Int) {m a x : Int} (hm : 0 < m)
    (ha : a ∈ cuts) (hax : a < x)
    (hgap : ∀ k ∈ cuts, a < k → x < k) :
    ∃ y ∈ cutSamples cuts m,
      y % m = x % m ∧ SameCutOrder cuts x y := by
  let y : Int := a + 1 + (x - a - 1) % m
  have hs := sampleAbove_spec a x m hm hax
  change a < y ∧ y ≤ x ∧ y ≤ a + m ∧ y % m = x % m at hs
  rcases hs with ⟨hay, hyx, hyam, hmod⟩
  have hymem : y ∈ cutSamples cuts m := by
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨a, ha, ?_⟩
    rw [Finset.mem_Icc]
    constructor <;> omega
  refine ⟨y, hymem, hmod, ?_⟩
  intro k hk
  have hk_not_x : x ≠ k := by
    intro hxk
    have hak : a < k := by omega
    have := hgap k hk hak
    omega
  have hk_not_y : y ≠ k := by
    intro hyk
    have hak : a < k := by omega
    have := hgap k hk hak
    omega
  constructor
  · constructor
    · intro hxk
      omega
    · intro hyk
      by_contra hnot
      have hak : a < k := by omega
      have := hgap k hk hak
      omega
  · constructor
    · intro hxk
      exact (hk_not_x hxk).elim
    · intro hyk
      exact (hk_not_y hyk).elim


/-- Symmetric upper-cut case: move a witness to the last congruent integer
below its least upper cut. -/
theorem exists_sample_of_least_upper_cut
    (cuts : Finset Int) {m b x : Int} (hm : 0 < m)
    (hb : b ∈ cuts) (hxb : x < b)
    (hgap : ∀ k ∈ cuts, k < b → k < x) :
    ∃ y ∈ cutSamples cuts m,
      y % m = x % m ∧ SameCutOrder cuts x y := by
  let y : Int := b - 1 - (b - 1 - x) % m
  have hs := sampleBelow_spec b x m hm hxb
  change y < b ∧ x ≤ y ∧ b - m ≤ y ∧ y % m = x % m at hs
  rcases hs with ⟨hyb, hxy, hbmy, hmod⟩
  have hymem : y ∈ cutSamples cuts m := by
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨b, hb, ?_⟩
    rw [Finset.mem_Icc]
    constructor <;> omega
  refine ⟨y, hymem, hmod, ?_⟩
  intro k hk
  have hk_not_x : x ≠ k := by
    intro hxk
    have hkb : k < b := by omega
    have := hgap k hk hkb
    omega
  have hk_not_y : y ≠ k := by
    intro hyk
    have hkb : k < b := by omega
    have := hgap k hk hkb
    omega
  constructor
  · constructor
    · intro hxk
      by_contra hnot
      have hkb : k < b := by omega
      have := hgap k hk hkb
      omega
    · intro hyk
      omega
  · constructor
    · intro hxk
      exact (hk_not_x hxk).elim
    · intro hyk
      exact (hk_not_y hyk).elim

/-- With no cuts, the canonical remainder itself is a sample. -/
theorem exists_sample_of_no_cuts
    {m x : Int} (hm : 0 < m) :
    ∃ y ∈ cutSamples ∅ m,
      y % m = x % m ∧ SameCutOrder ∅ x y := by
  refine ⟨x % m, ?_, Int.emod_emod x m, ?_⟩
  · apply Finset.mem_union_left
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg x (ne_of_gt hm), Int.emod_lt_of_pos x hm⟩
  · intro k hk
    simp at hk


/-- Every integer has a congruent representative in the explicit finite
sample set with exactly the same order/equality type over all cuts. -/
theorem exists_cutSample (cuts : Finset Int) {m x : Int} (hm : 0 < m) :
    ∃ y ∈ cutSamples cuts m,
      y % m = x % m ∧ SameCutOrder cuts x y := by
  by_cases hcuts : cuts.Nonempty
  · by_cases hx : x ∈ cuts
    · refine ⟨x, ?_, rfl, ?_⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨x, hx, ?_⟩
        rw [Finset.mem_Icc]
        constructor <;> omega
      · intro k hk
        simp
    · let lower := cuts.filter (fun k => k < x)
      by_cases hlower : lower.Nonempty
      · let a := lower.max' hlower
        have hamemLower : a ∈ lower := Finset.max'_mem lower hlower
        have hamem : a ∈ cuts := (Finset.mem_filter.mp hamemLower).1
        have hax : a < x := (Finset.mem_filter.mp hamemLower).2
        apply exists_sample_of_greatest_lower_cut cuts hm hamem hax
        intro k hk hak
        by_contra hnot
        have hkx : k ≤ x := by omega
        have hkltx : k < x := lt_of_le_of_ne hkx (Ne.symm (by
          intro hkxEq
          apply hx
          simpa [hkxEq] using hk))
        have hkmemLower : k ∈ lower := Finset.mem_filter.mpr ⟨hk, hkltx⟩
        have hka : k ≤ a := Finset.le_max' lower k hkmemLower
        omega
      · let b := cuts.min' hcuts
        have hbmem : b ∈ cuts := Finset.min'_mem cuts hcuts
        have hxb : x < b := by
          have hnLower : ∀ k ∈ cuts, ¬ k < x := by
            intro k hk hkx
            exact hlower ⟨k, Finset.mem_filter.mpr ⟨hk, hkx⟩⟩
          have hnlt := hnLower b hbmem
          have hbnex : b ≠ x := by
            intro hbx
            apply hx
            simpa [hbx] using hbmem
          omega
        apply exists_sample_of_least_upper_cut cuts hm hbmem hxb
        intro k hk hkb
        have hbk : b ≤ k := Finset.min'_le cuts k hk
        omega
  · have hzero : cuts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcuts
    subst cuts
    exact exists_sample_of_no_cuts hm

end RV.Extensions.UniformTC0.LIA
