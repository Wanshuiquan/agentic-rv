module

public import CrvBase
public import CrvBlock2
public import CrvBlock5.LiaHelly

@[expose] public section

namespace CRV

/-! # Online Incremental 1D LIA + Congruence Deque (`Q-SPLIT` / §2)

Formalizes the online sliding-window decision procedure for 1D integer constraints with
modular congruences and finite exclusion points:
- `lia_helly_euclid_min_witness`: Euclidean minimum witness `k* = L + (r - L) % m` on `[L, U]`;
- `lia_congr_count_pigeonhole`: O(1) pigeonhole skip when `|E.eraseDups| < 1 + ⌊(U - k*) / m⌋`;
- `CrtState` & `crtMerge`: associative/commutative CRT monoid with Bezout witnessing;
- `SwagQueue`: two-stack Sliding-Window Aggregator over `CrtState`;
- `LiaHellyDeque`: unified online deque supporting both static and dynamic SWAG congruence modes.
-/

/-! ## Euclidean Minimum Congruence Witness & Pigeonhole Pruning -/

theorem lia_helly_euclid_min_witness {m : ℤ} (hm : 0 < m) (L U r : ℤ) :
    let kStar := L + (r - L) % m
    L ≤ kStar ∧
    kStar % m = r % m ∧
    (∀ k : ℤ, L ≤ k → k % m = r % m → kStar ≤ k) ∧
    ((∃ k : ℤ, L ≤ k ∧ k ≤ U ∧ k % m = r % m) ↔ kStar ≤ U) := by
  intro kStar
  have hrem_nonneg : 0 ≤ (r - L) % m := Int.emod_nonneg (r - L) hm.ne'
  have hrem_lt : (r - L) % m < m := Int.emod_lt_of_pos (r - L) hm
  have hk_ge : L ≤ kStar := by dsimp [kStar]; omega
  have hk_mod : kStar % m = r % m := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.dvd_iff_emod_eq_zero.mp
    refine ⟨-((r - L) / m), ?_⟩
    have hdiv := Int.emod_add_mul_ediv (r - L) m
    dsimp [kStar]
    linarith
  have hk_min : ∀ k : ℤ, L ≤ k → k % m = r % m → kStar ≤ k := by
    intro k hkL hkmod
    have hdvd : m ∣ k - kStar := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rw [hkmod, hk_mod]
    rcases hdvd with ⟨q, hq⟩
    by_contra hlt
    have hneg : k - kStar < 0 := by omega
    have hq_neg : q < 0 := by nlinarith
    have hq_le : q ≤ -1 := by omega
    have hmul : m * q ≤ -m := by nlinarith
    have hltL : k < L := by dsimp [kStar] at hq hlt ⊢; omega
    omega
  refine ⟨hk_ge, hk_mod, hk_min, ?_⟩
  constructor
  · rintro ⟨k, hkL, hkU, hkmod⟩
    exact (hk_min k hkL hkmod).trans hkU
  · intro hkU
    exact ⟨kStar, hk_ge, hkU, hk_mod⟩

private theorem eraseDups_nodup_int (l : List ℤ) : l.eraseDups.Nodup := by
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

theorem lia_congr_count_pigeonhole {m : ℤ} (hm : 0 < m) (L U r : ℤ) (E : List ℤ)
    (hkU : L + (r - L) % m ≤ U)
    (hcard : E.eraseDups.length < 1 + ((U - (L + (r - L) % m)) / m).toNat) :
    ∃ k : ℤ, L ≤ k ∧ k ≤ U ∧ k % m = r % m ∧ k ∉ E := by
  let kStar := L + (r - L) % m
  let C : ℕ := 1 + ((U - kStar) / m).toNat
  have hmin := lia_helly_euclid_min_witness hm L U r
  change L ≤ kStar ∧ kStar % m = r % m ∧ _ at hmin
  let cands : List ℤ := (List.range C).map (fun t : ℕ => kStar + (t : ℤ) * m)
  have hnodup : cands.Nodup := by
    apply List.Nodup.map
    · intro a b hab
      have hmul : (a : ℤ) * m = (b : ℤ) * m := by linarith
      have hcast : (a : ℤ) = (b : ℤ) := Int.eq_of_mul_eq_mul_right hm.ne' hmul
      omega
    · exact List.nodup_range
  have hlen : cands.length = C := by simp [cands]
  have hnot_sub : ¬ (cands ⊆ E.eraseDups) := by
    intro hsub
    have hle := hnodup.length_le_of_subset hsub
    rw [hlen] at hle
    dsimp [C, kStar] at hle hcard
    omega
  have hex : ∃ k ∈ cands, k ∉ E.eraseDups := by
    by_contra hno
    apply hnot_sub
    intro k hk
    by_contra hne
    exact hno ⟨k, hk, hne⟩
  obtain ⟨k, hkc, hknot⟩ := hex
  have hknotE : k ∉ E := fun h => hknot (List.mem_eraseDups.mpr h)
  simp only [cands, List.mem_map, List.mem_range] at hkc
  rcases hkc with ⟨t, ht, rfl⟩
  have hq_nonneg : 0 ≤ (U - kStar) / m := Int.ediv_nonneg (by dsimp [kStar]; omega) hm.le
  have htoNat : (((U - kStar) / m).toNat : ℤ) = (U - kStar) / m := Int.toNat_of_nonneg hq_nonneg
  have ht_le : (t : ℤ) ≤ (U - kStar) / m := by
    have ht' : t ≤ ((U - kStar) / m).toNat := by dsimp [C] at ht; omega
    omega
  have hmul_le : (t : ℤ) * m ≤ U - kStar := by
    have h1 : (t : ℤ) * m ≤ ((U - kStar) / m) * m := Int.mul_le_mul_of_nonneg_right ht_le hm.le
    have hdiv := Int.emod_add_mul_ediv (U - kStar) m
    have hrem : 0 ≤ (U - kStar) % m := Int.emod_nonneg _ hm.ne'
    linarith
  refine ⟨kStar + (t : ℤ) * m, ?_, by dsimp [kStar] at *; omega, ?_, hknotE⟩
  · have hnn : 0 ≤ (t : ℤ) * m := mul_nonneg (Int.natCast_nonneg t) hm.le
    dsimp [kStar]
    omega
  · rw [Int.add_mul_emod_self_right, hmin.2.1]

/-! ## CRT Congruence Monoid (`CrtState`, `crtMerge`) -/

inductive CrtState where
  | any
  | mod (m : ℕ) (hm : 0 < m) (r : ℤ)
  | inconsistent
  deriving DecidableEq

namespace CrtState

def holds : CrtState → ℤ → Prop
  | .any, _ => True
  | .mod m _ r, k => k % (m : ℤ) = r % (m : ℤ)
  | .inconsistent, _ => False

end CrtState

def crtMerge (a b : CrtState) : CrtState :=
  match a, b with
  | .any, x => x
  | x, .any => x
  | .inconsistent, _ => .inconsistent
  | _, .inconsistent => .inconsistent
  | .mod m₁ hm₁ r₁, .mod m₂ hm₂ r₂ =>
      let g : ℕ := Nat.gcd m₁ m₂
      if r₁ % (g : ℤ) == r₂ % (g : ℤ) then
        let l : ℕ := Nat.lcm m₁ m₂
        let q : ℤ := (r₂ - r₁) / (g : ℤ)
        let r' : ℤ := (r₁ + (m₁ : ℤ) * (Nat.gcdA m₁ m₂ * q)) % (l : ℤ)
        .mod l (Nat.lcm_pos hm₁ hm₂) r'
      else
        .inconsistent

private theorem dvd_of_emod_eq_of_dvd {g m : ℤ} (hgm : g ∣ m) {x y : ℤ}
    (hxy : x % m = y % m) : x % g = y % g := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.dvd_iff_emod_eq_zero.mp
  exact dvd_trans hgm (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hxy))

theorem crtMerge_holds_iff (a b : CrtState) (k : ℤ) :
    (crtMerge a b).holds k ↔ a.holds k ∧ b.holds k := by
  cases a with
  | any => simp [crtMerge, CrtState.holds]
  | inconsistent => cases b <;> simp [crtMerge, CrtState.holds]
  | mod m₁ hm₁ r₁ =>
    cases b with
    | any => simp [crtMerge, CrtState.holds]
    | inconsistent => simp [crtMerge, CrtState.holds]
    | mod m₂ hm₂ r₂ =>
      let g : ℕ := Nat.gcd m₁ m₂
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂ hm₁
      have hgm1 : (g : ℤ) ∣ (m₁ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m₁ m₂)
      have hgm2 : (g : ℤ) ∣ (m₂ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m₁ m₂)
      dsimp only [crtMerge]
      split
      · rename_i hbeq
        have hcompat : r₁ % (g : ℤ) = r₂ % (g : ℤ) := eq_of_beq hbeq
        dsimp only [CrtState.holds]
        let l : ℕ := Nat.lcm m₁ m₂
        let q : ℤ := (r₂ - r₁) / (g : ℤ)
        let r₀ : ℤ := r₁ + (m₁ : ℤ) * (Nat.gcdA m₁ m₂ * q)
        let r' : ℤ := r₀ % (l : ℤ)
        have hdvd_g : (g : ℤ) ∣ r₂ - r₁ :=
          Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcompat.symm)
        have hgq : (g : ℤ) * q = r₂ - r₁ := Int.mul_ediv_cancel' hdvd_g
        have hbez : (g : ℤ) = (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ :=
          Nat.gcd_eq_gcd_ab m₁ m₂
        have hm1_r₀ : (m₁ : ℤ) ∣ r₀ - r₁ := ⟨Nat.gcdA m₁ m₂ * q, by dsimp [r₀]; ring⟩
        have hm2_r₀ : (m₂ : ℤ) ∣ r₀ - r₂ := by
          refine ⟨-(Nat.gcdB m₁ m₂ * q), ?_⟩
          have hr12 : r₁ - r₂ = -(g : ℤ) * q := by linarith
          calc r₀ - r₂ = (r₁ - r₂) + (m₁ : ℤ) * (Nat.gcdA m₁ m₂ * q) := by dsimp [r₀]; ring
            _ = -((m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂) * q +
                  (m₁ : ℤ) * (Nat.gcdA m₁ m₂ * q) := by rw [hr12, hbez]
            _ = (m₂ : ℤ) * -(Nat.gcdB m₁ m₂ * q) := by ring
        have hm1_l : (m₁ : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left m₁ m₂)
        have hm2_l : (m₂ : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right m₁ m₂)
        have hl_r : (l : ℤ) ∣ r₀ - r' := by
          refine ⟨r₀ / (l : ℤ), ?_⟩
          have h := Int.emod_add_mul_ediv r₀ (l : ℤ)
          dsimp [r'] at h ⊢
          linarith
        have hm1_r' : (m₁ : ℤ) ∣ r' - r₁ := by
          have h1 : (m₁ : ℤ) ∣ r₀ - r' := dvd_trans hm1_l hl_r
          have hsub : r' - r₁ = (r₀ - r₁) - (r₀ - r') := by ring
          rw [hsub]
          exact dvd_sub hm1_r₀ h1
        have hm2_r' : (m₂ : ℤ) ∣ r' - r₂ := by
          have h2 : (m₂ : ℤ) ∣ r₀ - r' := dvd_trans hm2_l hl_r
          have hsub : r' - r₂ = (r₀ - r₂) - (r₀ - r') := by ring
          rw [hsub]
          exact dvd_sub hm2_r₀ h2
        have hl_lcm : (l : ℤ) = (Int.lcm (m₁ : ℤ) (m₂ : ℤ) : ℤ) := by
          simp [l, Int.lcm_def]
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
            Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
            ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
        change (l : ℤ) ∣ k - r' ↔ (m₁ : ℤ) ∣ k - r₁ ∧ (m₂ : ℤ) ∣ k - r₂
        rw [hl_lcm, Int.coe_lcm_dvd_iff]
        constructor
        · rintro ⟨hk1, hk2⟩
          have ha : k - r₁ = (k - r') + (r' - r₁) := by ring
          have hb : k - r₂ = (k - r') + (r' - r₂) := by ring
          exact ⟨ha ▸ dvd_add hk1 hm1_r', hb ▸ dvd_add hk2 hm2_r'⟩
        · rintro ⟨hk1, hk2⟩
          have ha : k - r' = (k - r₁) - (r' - r₁) := by ring
          have hb : k - r' = (k - r₂) - (r' - r₂) := by ring
          exact ⟨ha ▸ dvd_sub hk1 hm1_r', hb ▸ dvd_sub hk2 hm2_r'⟩
      · rename_i hbeq
        have hcompat : r₁ % (g : ℤ) ≠ r₂ % (g : ℤ) := ne_of_beq_false (Bool.eq_false_iff.mpr hbeq)
        simp only [CrtState.holds, false_iff, not_and]
        intro hk1 hk2
        have hg1 := dvd_of_emod_eq_of_dvd hgm1 hk1
        have hg2 := dvd_of_emod_eq_of_dvd hgm2 hk2
        exact hcompat (hg1.symm.trans hg2)

/-! ## Two-Stack Sliding-Window Aggregator (`SwagQueue`) -/

/-- Two-stack SWAG queue maintaining timestamped `CrtState` entries with O(1) amortized
    `push`, `popFront`, and `expire`. -/
structure SwagQueue where
  front : List ((ℚ × CrtState) × CrtState)
  back : List (ℚ × CrtState)
  backAgg : CrtState

namespace SwagQueue

def empty : SwagQueue := ⟨[], [], .any⟩

def toList (q : SwagQueue) : List (ℚ × CrtState) :=
  (q.front.map Prod.fst) ++ q.back.reverse

def push (q : SwagQueue) (p : ℚ × CrtState) : SwagQueue :=
  ⟨q.front, p :: q.back, crtMerge p.2 q.backAgg⟩

def buildFrontAux (back : List (ℚ × CrtState))
    (acc : List ((ℚ × CrtState) × CrtState)) (agg : CrtState) :
    List ((ℚ × CrtState) × CrtState) :=
  match back with
  | [] => acc
  | p :: rest =>
      let agg' := crtMerge p.2 agg
      buildFrontAux rest ((p, agg') :: acc) agg'

def buildFront (back : List (ℚ × CrtState)) : List ((ℚ × CrtState) × CrtState) :=
  buildFrontAux back [] .any

def current (q : SwagQueue) : CrtState :=
  match q.front with
  | [] => q.backAgg
  | (_, frontAgg) :: _ => crtMerge frontAgg q.backAgg

def popFront (q : SwagQueue) : SwagQueue :=
  match q.front with
  | _ :: rest => ⟨rest, q.back, q.backAgg⟩
  | [] =>
      match buildFront q.back with
      | [] => empty
      | _ :: rest => ⟨rest, [], .any⟩

def expire (W now : ℚ) (q : SwagQueue) : SwagQueue :=
  let front' := q.front.dropWhile (fun e => decide (e.1.1 < now - W))
  if front'.isEmpty then
    let rebalanced := buildFront q.back
    let front'' := rebalanced.dropWhile (fun e => decide (e.1.1 < now - W))
    ⟨front'', [], .any⟩
  else
    ⟨front', q.back, q.backAgg⟩

def FrontInv : List ((ℚ × CrtState) × CrtState) → Prop
  | [] => True
  | (p, agg) :: rest =>
      (∀ k : ℤ, agg.holds k ↔ p.2.holds k ∧ ∀ q ∈ rest, q.1.2.holds k) ∧
      FrontInv rest

def BackInv (back : List (ℚ × CrtState)) (backAgg : CrtState) : Prop :=
  ∀ k : ℤ, backAgg.holds k ↔ ∀ p ∈ back, p.2.holds k

def Valid (q : SwagQueue) : Prop :=
  FrontInv q.front ∧ BackInv q.back q.backAgg

@[simp] theorem empty_valid : Valid empty := by
  simp [Valid, FrontInv, BackInv, empty, CrtState.holds]

@[simp] theorem empty_toList : toList empty = [] := rfl

theorem push_toList (q : SwagQueue) (p : ℚ × CrtState) :
    (q.push p).toList = q.toList ++ [p] := by
  simp [toList, push, List.append_assoc]

theorem push_valid (q : SwagQueue) (p : ℚ × CrtState) (hq : q.Valid) :
    (q.push p).Valid := by
  refine ⟨hq.1, fun k => ?_⟩
  simp only [push, crtMerge_holds_iff, hq.2 k, List.forall_mem_cons]

private theorem buildFrontAux_map (back : List (ℚ × CrtState))
    (acc : List ((ℚ × CrtState) × CrtState)) (agg : CrtState) :
    (buildFrontAux back acc agg).map Prod.fst = back.reverse ++ acc.map Prod.fst := by
  induction back generalizing acc agg with
  | nil => simp [buildFrontAux]
  | cons p rest ih =>
    simp [buildFrontAux, ih, List.append_assoc]

private theorem buildFront_map (back : List (ℚ × CrtState)) :
    (buildFront back).map Prod.fst = back.reverse := by
  unfold buildFront
  simpa using buildFrontAux_map back [] .any

private theorem buildFrontAux_inv (back : List (ℚ × CrtState))
    (acc : List ((ℚ × CrtState) × CrtState)) (agg : CrtState)
    (hacc : FrontInv acc) (hagg : ∀ k : ℤ, agg.holds k ↔ ∀ q ∈ acc, q.1.2.holds k) :
    FrontInv (buildFrontAux back acc agg) := by
  induction back generalizing acc agg with
  | nil => exact hacc
  | cons p rest ih =>
    apply ih
    · refine ⟨fun k => ?_, hacc⟩
      simp only [crtMerge_holds_iff, hagg k]
    · intro k
      simp only [List.forall_mem_cons, crtMerge_holds_iff, hagg k]

private theorem buildFront_inv (back : List (ℚ × CrtState)) : FrontInv (buildFront back) := by
  apply buildFrontAux_inv back [] .any trivial
  intro k
  simp [CrtState.holds]

private theorem frontInv_dropWhile (pred : ((ℚ × CrtState) × CrtState) → Bool)
    (xs : List ((ℚ × CrtState) × CrtState)) (h : FrontInv xs) :
    FrontInv (xs.dropWhile pred) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih h.2
    · exact h

theorem popFront_valid (q : SwagQueue) (hq : q.Valid) : (q.popFront).Valid := by
  unfold popFront
  cases hf : q.front with
  | cons _ rest =>
    exact ⟨hf ▸ hq.1 |>.2, hq.2⟩
  | nil =>
    cases hb : buildFront q.back with
    | nil => exact empty_valid
    | cons _ rest =>
      have hbi : FrontInv (buildFront q.back) := buildFront_inv q.back
      rw [hb] at hbi
      exact ⟨hbi.2, fun k => by simp [CrtState.holds]⟩

theorem popFront_toList (q : SwagQueue) :
    (q.popFront).toList = q.toList.tail := by
  unfold popFront toList
  cases hf : q.front with
  | cons x rest => simp
  | nil =>
    have hmap := buildFront_map q.back
    cases hb : buildFront q.back with
    | nil =>
      rw [hb] at hmap
      have hemp : q.back.reverse = [] := hmap.symm
      simp [empty, hemp]
    | cons x rest =>
      rw [hb] at hmap
      simp [← hmap]

theorem expire_valid (W now : ℚ) (q : SwagQueue) (hq : q.Valid) :
    (q.expire W now).Valid := by
  unfold expire
  dsimp only
  split
  · refine ⟨frontInv_dropWhile _ _ (buildFront_inv q.back), fun k => by simp [CrtState.holds]⟩
  · exact ⟨frontInv_dropWhile _ _ hq.1, hq.2⟩

theorem expire_toList (W now : ℚ) (q : SwagQueue) :
    (q.expire W now).toList = q.toList.dropWhile (fun p => decide (p.1 < now - W)) := by
  let predF : ((ℚ × CrtState) × CrtState) → Bool := fun e => decide (e.1.1 < now - W)
  let pred : (ℚ × CrtState) → Bool := fun p => decide (p.1 < now - W)
  have hmapDrop : ∀ xs : List ((ℚ × CrtState) × CrtState),
      (xs.dropWhile predF).map Prod.fst = (xs.map Prod.fst).dropWhile pred := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.dropWhile_cons, List.map_cons, predF, pred]
      split
      · exact ih
      · rfl
  unfold expire toList
  dsimp only
  rw [List.dropWhile_append]
  have hfrontDrop := hmapDrop q.front
  have hisEmpty : (q.front.dropWhile predF).isEmpty =
      ((q.front.map Prod.fst).dropWhile pred).isEmpty := by
    rw [← hfrontDrop]
    cases q.front.dropWhile predF <;> rfl
  dsimp only [pred, predF] at hmapDrop hfrontDrop hisEmpty
  split
  · rename_i he
    have he_map : ((q.front.map Prod.fst).dropWhile (fun p => decide (p.1 < now - W))).isEmpty = true := by
      rw [← hisEmpty]; exact he
    simp [he_map, hmapDrop, buildFront_map]
  · rename_i hne_b
    have hne_map : ((q.front.map Prod.fst).dropWhile (fun p => decide (p.1 < now - W))).isEmpty = false := by
      rw [← hisEmpty]; exact Bool.eq_false_iff.mpr hne_b
    simp [hne_map, hfrontDrop]

theorem swag_current_iff_all (q : SwagQueue) (hq : q.Valid) (k : ℤ) :
    q.current.holds k ↔ ∀ p ∈ q.toList, p.2.holds k := by
  rcases hq with ⟨hf, hb⟩
  unfold current toList
  cases h : q.front with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.mem_reverse, hb k]
  | cons x rest =>
    rw [h] at hf
    rcases x with ⟨p, frontAgg⟩
    simp only [crtMerge_holds_iff, hf.1 k, hb k, List.map_cons, List.cons_append,
      List.forall_mem_cons, List.forall_mem_append, List.mem_map, List.mem_reverse]
    constructor
    · rintro ⟨⟨hp, hrest⟩, hback⟩
      refine ⟨hp, fun q hq => ?_, hback⟩
      rcases hq with ⟨y, hy, rfl⟩
      exact hrest y hy
    · rintro ⟨hp, hrest, hback⟩
      refine ⟨⟨hp, fun y hy => hrest y.1 ⟨y, hy, rfl⟩⟩, hback⟩

end SwagQueue

/-! ## Incremental LIA Helly Deque (`LiaHellyDeque`) -/

structure LiaHellyContribution where
  ts : ℚ
  guardOk : Bool
  optLower : Option ℤ
  optUpper : Option ℤ
  optCongr : Option CrtState
  optExcl : Option ℤ
  deriving DecidableEq

abbrev IntExclCounts := List (ℤ × Nat)

def intLookup (x : ℤ) : IntExclCounts → Nat
  | [] => 0
  | (y, n) :: xs => if x = y then n else intLookup x xs

def intAdjust (f : Nat → Nat) (x : ℤ) : IntExclCounts → IntExclCounts
  | [] =>
      let n := f 0
      if n = 0 then [] else [(x, n)]
  | (y, n) :: xs =>
      if x = y then
        let n' := f n
        if n' = 0 then xs else (y, n') :: xs
      else (y, n) :: intAdjust f x xs

def IntUnique : IntExclCounts → Prop
  | [] => True
  | (x, _) :: xs => x ∉ xs.map Prod.fst ∧ IntUnique xs

def IntPositive : IntExclCounts → Prop
  | [] => True
  | (_, n) :: xs => 0 < n ∧ IntPositive xs

private theorem mem_intAdjust_keys {x z : ℤ} (f : Nat → Nat) (table : IntExclCounts)
    (h : z ∈ (intAdjust f x table).map Prod.fst) :
    z = x ∨ z ∈ table.map Prod.fst := by
  induction table with
  | nil =>
    by_cases hz : f 0 = 0
    · simp [intAdjust, hz] at h
    · exact Or.inl (by simpa [intAdjust, hz] using h)
  | cons p table ih =>
    obtain ⟨y, n⟩ := p
    by_cases hxy : x = y
    · subst y
      by_cases hz : f n = 0
      · have ht : z ∈ table.map Prod.fst := by simpa [intAdjust, hz] using h
        exact Or.inr (List.mem_cons_of_mem _ ht)
      · simpa [intAdjust, hz] using Or.inr (a := z = x) h
    · simp only [intAdjust, hxy, ite_false, List.map_cons, List.mem_cons] at h ⊢
      rcases h with hz | hz
      · exact Or.inr (Or.inl hz)
      · exact (ih hz).imp id Or.inr

private theorem intAdjust_unique (f : Nat → Nat) (x : ℤ) (table : IntExclCounts)
    (hu : IntUnique table) : IntUnique (intAdjust f x table) := by
  induction table with
  | nil => by_cases h : f 0 = 0 <;> simp [IntUnique, intAdjust, h]
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    rcases hu with ⟨hy, ht⟩
    by_cases hxy : x = y
    · subst x
      by_cases hz : f n = 0 <;> simp [IntUnique, intAdjust, hz, hy, ht]
    · simp only [intAdjust, hxy, ↓reduceIte, IntUnique]
      refine ⟨fun hm => ?_, ih ht⟩
      rcases mem_intAdjust_keys f table hm with rfl | hm'
      · exact hxy rfl
      · exact hy hm'

private theorem intAdjust_positive (f : Nat → Nat) (x : ℤ) (table : IntExclCounts)
    (hp : IntPositive table) : IntPositive (intAdjust f x table) := by
  induction table with
  | nil => by_cases h : f 0 = 0 <;> simp [IntPositive, intAdjust, h, Nat.pos_of_ne_zero]
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    rcases hp with ⟨hn, ht⟩
    by_cases hxy : x = y
    · subst x
      by_cases hz : f n = 0 <;> simp [IntPositive, intAdjust, hz, ht, Nat.pos_of_ne_zero]
    · simp only [intAdjust, hxy, ite_false, IntPositive]
      exact ⟨hn, ih ht⟩

private theorem intUnique_keys_nodup (table : IntExclCounts) (hu : IntUnique table) :
    (table.map Prod.fst).Nodup := by
  induction table with
  | nil => simp
  | cons p table ih =>
    rcases p with ⟨x, n⟩
    rcases hu with ⟨hx, ht⟩
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨hx, ih ht⟩

private theorem intLookup_eq_zero_of_not_mem {x : ℤ} :
    ∀ table : IntExclCounts, x ∉ table.map Prod.fst → intLookup x table = 0 := by
  intro table
  induction table with
  | nil => simp [intLookup]
  | cons p table ih =>
    rcases p with ⟨z, n⟩
    intro h
    have hzx : x ≠ z := fun e => h (by simp [e])
    simp [intLookup, hzx, ih (fun hx => h (by simp [hx]))]

private theorem intLookup_adjust (f : Nat → Nat) (x y : ℤ) (table : IntExclCounts)
    (hu : IntUnique table) :
    intLookup y (intAdjust f x table) =
      if y = x then f (intLookup y table) else intLookup y table := by
  induction table with
  | nil =>
    by_cases h : y = x <;> by_cases hz : f 0 = 0 <;> simp [intLookup, intAdjust, h, hz]
  | cons p table ih =>
    rcases p with ⟨z, n⟩
    rcases hu with ⟨huniq, hut⟩
    by_cases hxy : x = z
    · subst z
      by_cases hy : y = x
      · subst y
        have hx0 := intLookup_eq_zero_of_not_mem table huniq
        by_cases hz : f n = 0 <;> simp [intLookup, intAdjust, hz, hx0]
      · by_cases hz : f n = 0 <;> simp [intLookup, intAdjust, hy, hz]
    · by_cases hyz : y = z
      · subst y
        have hzx : z ≠ x := fun h => hxy h.symm
        simp [intLookup, intAdjust, hxy, hzx]
      · simp [intLookup, intAdjust, hxy, hyz, ih hut]

private theorem intPositive_entry {table : IntExclCounts} {x : ℤ} {n : Nat}
    (hp : IntPositive table) (hm : (x, n) ∈ table) : 0 < n := by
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

private theorem intLookup_entry {x : ℤ} {n : Nat} (table : IntExclCounts)
    (hu : IntUnique table) (hm : (x, n) ∈ table) : intLookup x table = n := by
  induction table with
  | nil => simp at hm
  | cons p table ih =>
    rcases p with ⟨y, m⟩
    rcases hu with ⟨hy, ht⟩
    by_cases hxy : x = y
    · subst y
      rcases List.mem_cons.mp hm with h | hm
      · have hnm : m = n := (congrArg Prod.snd h).symm
        rw [hnm]
        simp [intLookup]
      · exact (hy (List.mem_map.mpr ⟨(x, n), hm, rfl⟩)).elim
    · have hm' : (x, n) ∈ table := by simpa [hxy] using hm
      simp [intLookup, hxy, ih ht hm']

private theorem mem_intKeys_iff_pos (table : IntExclCounts) (hu : IntUnique table)
    (hp : IntPositive table) (x : ℤ) :
    x ∈ table.map Prod.fst ↔ 0 < intLookup x table := by
  constructor
  · intro hx
    rcases List.mem_map.1 hx with ⟨⟨y, n⟩, hm, rfl⟩
    rw [intLookup_entry table hu hm]
    exact intPositive_entry hp hm
  · intro hpos
    by_contra hnot
    rw [intLookup_eq_zero_of_not_mem table hnot] at hpos
    omega

/-! ### Monotone Chain Helpers for Integer Bounds -/

def intChain {β : Type} [LinearOrder β] : List (ℚ × β) → List (ℚ × β) :=
  List.foldl (fun acc x => acc.filter (fun q => decide (x.2 < q.2)) ++ [x]) []

private theorem intChain_append {β : Type} [LinearOrder β]
    (xs : List (ℚ × β)) (p : ℚ × β) :
    intChain (xs ++ [p]) =
      (intChain xs).filter (fun q => decide (p.2 < q.2)) ++ [p] := by
  simp [intChain, List.foldl_append]

private theorem intChain_sublist {β : Type} [LinearOrder β]
    (xs : List (ℚ × β)) : (intChain xs).Sublist xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [intChain]
  | append_singleton xs p ih =>
    rw [intChain_append]
    apply List.Sublist.append
    · exact (List.Sublist.filter _ ih).trans List.filter_sublist
    · exact List.Sublist.refl _

private theorem intChain_decreasing {β : Type} [LinearOrder β]
    (xs : List (ℚ × β)) :
    (intChain xs).Pairwise (fun a b => b.2 < a.2) := by
  induction xs using List.reverseRecOn with
  | nil => simp [intChain]
  | append_singleton xs p ih =>
    rw [intChain_append]
    apply List.pairwise_append.2
    refine ⟨List.Pairwise.filter _ ih, by simp, ?_⟩
    intro q hq b hb
    simp only [List.mem_singleton] at hb
    subst b
    simp only [List.mem_filter] at hq
    exact of_decide_eq_true hq.2

private theorem intChain_filter_time {β : Type} [LinearOrder β] (cut : ℚ)
    (xs : List (ℚ × β)) (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (intChain xs).filter (fun a => decide (cut ≤ a.1)) =
      intChain (xs.filter (fun a => decide (cut ≤ a.1))) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    let ok := fun a : ℚ × β => decide (cut ≤ a.1)
    let stronger := fun a : ℚ × β => decide (p.2 < a.2)
    have hb := List.pairwise_append.1 hm
    change (intChain (xs ++ [p])).filter ok = intChain ((xs ++ [p]).filter ok)
    have hmove : ((intChain xs).filter stronger).filter ok =
        ((intChain xs).filter ok).filter stronger := by
      simp only [List.filter_filter, Bool.and_comm]
    rw [intChain_append, List.filter_append, List.filter_append, hmove, ih hb.1]
    by_cases h : cut ≤ p.1
    · have hp : [p].filter ok = [p] := by simp [ok, h]
      rw [hp, intChain_append]
    · have hp : [p].filter ok = [] := by simp [ok, h]
      have hx : xs.filter ok = [] := List.filter_eq_nil_iff.2 fun a ha ho =>
        h ((of_decide_eq_true ho).trans (hb.2.2 a ha p (List.mem_singleton_self _)))
      rw [hp, hx]
      rfl

private theorem intChain_covers {β : Type} [LinearOrder β] (xs : List (ℚ × β))
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) (a : ℚ × β) (ha : a ∈ xs) :
    ∃ b ∈ intChain xs, a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton xs p ih =>
    rw [intChain_append]
    have hb := List.pairwise_append.1 hm
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨b, hb', htime, hbound⟩ := ih hb.1 ha
      by_cases h : p.2 < b.2
      · exact ⟨b, List.mem_append_left _ (List.mem_filter.2 ⟨hb', decide_eq_true h⟩), htime, hbound⟩
      · exact ⟨p, List.mem_append_right _ (List.mem_singleton_self _),
          hb.2.2 a ha p (List.mem_singleton_self _), hbound.trans (le_of_not_gt h)⟩
    · exact ⟨a, List.mem_append_right _ (List.mem_singleton_self _), le_rfl, le_rfl⟩

private theorem intChain_head_maxOption {xs : List (ℚ × ℤ)}
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (intChain xs).head?.map Prod.snd = maxOptionInt (xs.map Prod.snd) := by
  cases h : intChain xs with
  | nil =>
    have hx : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro a ha
      obtain ⟨b, hb, _⟩ := intChain_covers xs hm a ha
      rw [h] at hb
      exact List.not_mem_nil hb
    simp [hx, maxOptionInt]
  | cons top more =>
    simp only [List.head?_cons, Option.map_some]
    have ht : top ∈ xs := (intChain_sublist xs).subset (by rw [h]; simp)
    have hc := intChain_decreasing xs
    rw [h, List.pairwise_cons] at hc
    have hall : ∀ x ∈ xs.map Prod.snd, x ≤ top.2 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, _, hd⟩ := intChain_covers xs hm a ha
      rw [h, List.mem_cons] at hb
      exact hd.trans (hb.elim (fun he => by rw [he]) (fun he => (hc.1 _ he).le))
    have hne : xs.map Prod.snd ≠ [] := by
      intro hemp
      rw [List.map_eq_nil_iff] at hemp
      subst hemp
      simp at ht
    cases hmax : maxOptionInt (xs.map Prod.snd) with
    | none =>
      rw [maxOptionInt_eq_none_iff] at hmax
      exact (hne hmax).elim
    | some m =>
      obtain ⟨hm_mem, hm_all⟩ := maxOptionInt_eq_some hmax
      have h1 : m ≤ top.2 := hall m hm_mem
      have h2 : top.2 ≤ m := hm_all top.2 (List.mem_map.mpr ⟨top, ht, rfl⟩)
      exact congrArg some (le_antisymm h2 h1)

def intUpperChain : List (ℚ × ℤ) → List (ℚ × ℤ) :=
  intChain (β := ℤᵒᵈ)

private theorem intUpperChain_head_minOption {xs : List (ℚ × ℤ)}
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (intUpperChain xs).head?.map Prod.snd = minOptionInt (xs.map Prod.snd) := by
  cases h : intChain (β := ℤᵒᵈ) xs with
  | nil =>
    have hx : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro a ha
      obtain ⟨b, hb, _⟩ := intChain_covers (β := ℤᵒᵈ) xs hm a ha
      rw [h] at hb
      exact List.not_mem_nil hb
    have hnil : intUpperChain xs = [] := h
    rw [hnil]
    simp [hx, minOptionInt]
  | cons top more =>
    let top' : ℚ × ℤ := top
    let more' : List (ℚ × ℤ) := more
    have hcons : intUpperChain xs = top' :: more' := h
    rw [hcons]
    simp only [List.head?_cons, Option.map_some]
    have ht_od : (top : ℚ × ℤᵒᵈ) ∈ xs := (intChain_sublist (β := ℤᵒᵈ) xs).subset (by rw [h]; simp)
    have ht : top' ∈ xs := ht_od
    have hc := intChain_decreasing (β := ℤᵒᵈ) xs
    rw [h, List.pairwise_cons] at hc
    have hall : ∀ x ∈ xs.map Prod.snd, top'.2 ≤ x := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, _, hd⟩ := intChain_covers (β := ℤᵒᵈ) xs hm a ha
      rw [h, List.mem_cons] at hb
      have hle : (top'.2 : ℤ) ≤ b.2 := hb.elim (fun he => by rw [he]) (fun he => (hc.1 _ he).le)
      exact hle.trans hd
    have hne : xs.map Prod.snd ≠ [] := by
      intro hemp
      rw [List.map_eq_nil_iff] at hemp
      subst hemp
      simp at ht
    cases hmin : minOptionInt (xs.map Prod.snd) with
    | none =>
      rw [minOptionInt_eq_none_iff] at hmin
      exact (hne hmin).elim
    | some m =>
      obtain ⟨hm_mem, hm_all⟩ := minOptionInt_eq_some hmin
      have h1 : top'.2 ≤ m := hall m hm_mem
      have h2 : m ≤ top'.2 := hm_all top'.2 (List.mem_map.mpr ⟨top', ht, rfl⟩)
      exact congrArg some (le_antisymm h1 h2)

/-- Online sliding-window 1D LIA + congruence + exclusion deque supporting both
    static congruences (`staticCongr`) and dynamic window-local congruences (`congrSwag`). -/
structure LiaHellyDeque where
  staticCongr : CrtState := .any
  falseGuards : List ℚ := []
  dequeL : List (ℚ × ℤ) := []
  dequeU : List (ℚ × ℤ) := []
  congrSwag : SwagQueue := SwagQueue.empty
  exclQueue : List (ℚ × ℤ) := []
  exclCounts : IntExclCounts := []

namespace LiaHellyDeque

def empty (staticCongr : CrtState := .any) : LiaHellyDeque :=
  { staticCongr := staticCongr }

def activeAt (W now : ℚ) (hist : List LiaHellyContribution) : List LiaHellyContribution :=
  hist.filter (fun c => decide (now - W ≤ c.ts ∧ c.ts ≤ now))

def guardEntry (c : LiaHellyContribution) : Option ℚ :=
  if c.guardOk then none else some c.ts

def lowerEntry (c : LiaHellyContribution) : Option (ℚ × ℤ) :=
  c.optLower.map (fun b => (c.ts, b))

def upperEntry (c : LiaHellyContribution) : Option (ℚ × ℤ) :=
  c.optUpper.map (fun b => (c.ts, b))

def congrEntry (c : LiaHellyContribution) : Option (ℚ × CrtState) :=
  c.optCongr.map (fun cs => (c.ts, cs))

def exclEntry (c : LiaHellyContribution) : Option (ℚ × ℤ) :=
  c.optExcl.map (fun x => (c.ts, x))

def expired (W now : ℚ) (t : ℚ) : Bool := decide (t < now - W)

def expire {α : Type} (time : α → ℚ) (W now : ℚ) (xs : List α) : List α :=
  xs.dropWhile (fun x => expired W now (time x))

def backDrop {α : Type} (p : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile p).reverse

def pushLower (xs : List (ℚ × ℤ)) (p : ℚ × ℤ) : List (ℚ × ℤ) :=
  backDrop (fun b => decide (b.2 ≤ p.2)) xs ++ [p]

def pushUpper (xs : List (ℚ × ℤ)) (p : ℚ × ℤ) : List (ℚ × ℤ) :=
  backDrop (fun b => decide (p.2 ≤ b.2)) xs ++ [p]

def decrement (counts : IntExclCounts) (p : ℚ × ℤ) : IntExclCounts :=
  intAdjust (fun n => n - 1) p.2 counts

def addOptional (counts : IntExclCounts) (p : Option (ℚ × ℤ)) : IntExclCounts :=
  match p with
  | none => counts
  | some (_, x) => intAdjust (· + 1) x counts

def update (W : ℚ) (st : LiaHellyDeque) (c : LiaHellyContribution) : LiaHellyDeque :=
  let guards := expire id W c.ts st.falseGuards
  let lower := expire Prod.fst W c.ts st.dequeL
  let upper := expire Prod.fst W c.ts st.dequeU
  let congrExp := st.congrSwag.expire W c.ts
  let congrNext := match congrEntry c with
    | none => congrExp
    | some p => congrExp.push p
  let old := st.exclQueue.takeWhile (fun p => expired W c.ts p.1)
  let counts := old.foldl decrement st.exclCounts
  let x := exclEntry c
  { staticCongr := st.staticCongr
    falseGuards := guards ++ (guardEntry c).toList
    dequeL := (lowerEntry c).elim lower (pushLower lower)
    dequeU := (upperEntry c).elim upper (pushUpper upper)
    congrSwag := congrNext
    exclQueue := expire Prod.fst W c.ts st.exclQueue ++ x.toList
    exclCounts := addOptional counts x }

/-- Core modular interval + exclusion decision with O(1) pigeonhole skip.
    Returns `(verdict, probedExcl)`. -/
def decideCongrInterval (m : ℕ) (_hm : 0 < m) (r : ℤ)
    (optL optU : Option ℤ) (exclCount : ℕ) (isExcluded : ℤ → Bool) : Bool × Bool :=
  match optL, optU with
  | none, _ => (true, false)
  | _, none => (true, false)
  | some l, some u =>
      let kStar := l + (r - l) % (m : ℤ)
      if u < kStar then
        (false, false)
      else
        let C := 1 + ((u - kStar) / (m : ℤ)).toNat
        if exclCount < C then
          (true, false)
        else
          ((List.range C).any (fun t : ℕ => !isExcluded (kStar + (t : ℤ) * (m : ℤ))), true)

def decideStateWithProbe (st : LiaHellyDeque) : Bool × Bool :=
  if !st.falseGuards.isEmpty then
    (false, false)
  else
    let optL := st.dequeL.head?.map Prod.snd
    let optU := st.dequeU.head?.map Prod.snd
    match crtMerge st.staticCongr st.congrSwag.current with
    | .inconsistent => (false, false)
    | .any =>
        decideCongrInterval 1 Nat.zero_lt_one 0 optL optU st.exclCounts.length
          (fun z => 0 < intLookup z st.exclCounts)
    | .mod m hm r =>
        decideCongrInterval m hm r optL optU st.exclCounts.length
          (fun z => 0 < intLookup z st.exclCounts)

def decideState (st : LiaHellyDeque) : Bool :=
  (decideStateWithProbe st).1

def step (W : ℚ) (st : LiaHellyDeque) (c : LiaHellyContribution) : Bool × LiaHellyDeque :=
  let next := update W st c
  (decideState next, next)

/-- Reference window decision over active contributions (independent of queue representation). -/
def decideLiaWindow (staticCongr : CrtState) (win : List LiaHellyContribution) : Bool :=
  if !win.all LiaHellyContribution.guardOk then
    false
  else
    let optL := maxOptionInt ((win.filterMap lowerEntry).map Prod.snd)
    let optU := minOptionInt ((win.filterMap upperEntry).map Prod.snd)
    let congr := ((win.filterMap congrEntry).map Prod.snd).foldl crtMerge staticCongr
    let excl := ((win.filterMap exclEntry).map Prod.snd).eraseDups
    match congr with
    | .inconsistent => false
    | .any =>
        (decideCongrInterval 1 Nat.zero_lt_one 0 optL optU excl.length (fun z => excl.contains z)).1
    | .mod m hm r =>
        (decideCongrInterval m hm r optL optU excl.length (fun z => excl.contains z)).1

def LiaContributionHolds (c : LiaHellyContribution) (k : ℤ) : Prop :=
  c.guardOk = true ∧
  (∀ l, c.optLower = some l → l ≤ k) ∧
  (∀ u, c.optUpper = some u → k ≤ u) ∧
  (∀ cs, c.optCongr = some cs → cs.holds k) ∧
  (∀ x, c.optExcl = some x → k ≠ x)

def ExclInv (counts : IntExclCounts) (queue : List (ℚ × ℤ)) : Prop :=
  IntUnique counts ∧ ∀ x, intLookup x counts = (queue.map Prod.snd).count x

def Invariant (staticCongr : CrtState) (W now : ℚ) (hist : List LiaHellyContribution)
    (st : LiaHellyDeque) : Prop :=
  let win := activeAt W now hist
  st.staticCongr = staticCongr ∧
  st.falseGuards = win.filterMap guardEntry ∧
  st.dequeL = intChain (win.filterMap lowerEntry) ∧
  st.dequeU = intUpperChain (win.filterMap upperEntry) ∧
  st.congrSwag.Valid ∧
  st.congrSwag.toList = win.filterMap congrEntry ∧
  st.exclQueue = win.filterMap exclEntry ∧
  ExclInv st.exclCounts st.exclQueue ∧
  IntPositive st.exclCounts

@[simp] theorem empty_inv (staticCongr : CrtState) (W now : ℚ) :
    Invariant staticCongr W now [] (empty staticCongr) := by
  simp [Invariant, activeAt, empty, intChain, intUpperChain, ExclInv, IntUnique, IntPositive,
    intLookup]
  rfl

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
      rw [List.filter_cons_of_pos (a := a) (decide_eq_true ha), hx]
      simp only [expire, expired, List.dropWhile_cons, h, decide_false, Bool.false_eq_true,
        ite_false]

private theorem dropWhile_expired_eq_filter {α : Type} (time : α → ℚ) (W now : ℚ) (xs : List α)
    (hs : xs.Pairwise (fun a b => time a ≤ time b)) :
    xs.dropWhile (fun x => decide (time x < now - W)) =
      xs.filter (fun a => decide (now - W ≤ time a)) :=
  expire_filter time W now xs hs

private theorem filterMap_expire {α : Type} (time : α → ℚ) (entry : LiaHellyContribution → Option α)
    (ht : ∀ c a, entry c = some a → time a = c.ts) (W now : ℚ)
    (hist : List LiaHellyContribution) :
    (hist.filterMap entry).filter (fun a => decide (now - W ≤ time a)) =
      (hist.filter (fun c => decide (now - W ≤ c.ts))).filterMap entry := by
  induction hist with
  | nil => rfl
  | cons c hist ih =>
    cases he : entry c with
    | none =>
      by_cases hw : now - W ≤ c.ts
      · rw [List.filter_cons_of_pos (a := c) (decide_eq_true hw)]
        simpa only [List.filterMap_cons, he] using ih
      · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using hw)]
        simpa only [List.filterMap_cons, he] using ih
    | some a =>
      simp only [List.filterMap_cons, he, List.filter_cons, ht c a he, ih]
      split <;> simp only [List.filterMap_cons, he]

private theorem entry_order {α : Type} (time : α → ℚ) (entry : LiaHellyContribution → Option α)
    (ht : ∀ c a, entry c = some a → time a = c.ts) (hist : List LiaHellyContribution)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) :
    (hist.filterMap entry).Pairwise (fun a b => time a ≤ time b) := by
  apply List.Pairwise.filterMap _ _ hm
  intro a b hab a' ha b' hb
  rw [ht a a' ha, ht b b' hb]
  exact hab

private theorem guard_time (c : LiaHellyContribution) (a : ℚ) (h : guardEntry c = some a) :
    a = c.ts := by cases hg : c.guardOk <;> simp [guardEntry, hg] at h; exact h.symm

private theorem lower_time (c : LiaHellyContribution) (a : ℚ × ℤ) (h : lowerEntry c = some a) :
    a.1 = c.ts := by cases hh : c.optLower <;> simp [lowerEntry, hh] at h; rw [← h]

private theorem upper_time (c : LiaHellyContribution) (a : ℚ × ℤ) (h : upperEntry c = some a) :
    a.1 = c.ts := by cases hh : c.optUpper <;> simp [upperEntry, hh] at h; rw [← h]

private theorem congr_time (c : LiaHellyContribution) (a : ℚ × CrtState)
    (h : congrEntry c = some a) : a.1 = c.ts := by
  cases hh : c.optCongr <;> simp [congrEntry, hh] at h; rw [← h]

private theorem excl_time (c : LiaHellyContribution) (a : ℚ × ℤ) (h : exclEntry c = some a) :
    a.1 = c.ts := by cases hh : c.optExcl <;> simp [exclEntry, hh] at h; rw [← h]

private theorem filterMap_singleton {α β : Type} (f : α → Option β) (a : α) :
    [a].filterMap f = (f a).toList := by cases h : f a <;> simp [h]

private theorem active_advance (W prev : ℚ) (hist : List LiaHellyContribution)
    (c : LiaHellyContribution) (hW : 0 ≤ W) (hnow : prev ≤ c.ts)
    (hhist : ∀ e ∈ hist, e.ts ≤ prev) :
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

private theorem fold_decrement_inv (old rest : List (ℚ × ℤ)) (counts : IntExclCounts)
    (h : ExclInv counts (old ++ rest)) (hp : IntPositive counts) :
    ExclInv (old.foldl decrement counts) rest ∧ IntPositive (old.foldl decrement counts) := by
  induction old generalizing counts with
  | nil => exact ⟨h, hp⟩
  | cons p old ih =>
    have hx : ExclInv (decrement counts p) (old ++ rest) := by
      refine ⟨intAdjust_unique _ _ _ h.1, ?_⟩
      intro x
      rw [decrement, intLookup_adjust _ _ _ _ h.1, h.2 x]
      simp only [List.cons_append, List.map_cons, List.count_cons]
      by_cases he : x = p.2
      · simp [he]
      · simp [he, Ne.symm he]
    exact ih _ hx (intAdjust_positive _ _ _ hp)

private theorem addOptional_inv (counts : IntExclCounts) (xs : List (ℚ × ℤ))
    (p : Option (ℚ × ℤ)) (h : ExclInv counts xs) (hp : IntPositive counts) :
    ExclInv (addOptional counts p) (xs ++ p.toList) ∧ IntPositive (addOptional counts p) := by
  cases p with
  | none => simpa [addOptional] using And.intro h hp
  | some p =>
    obtain ⟨t, x⟩ := p
    refine ⟨⟨intAdjust_unique _ _ _ h.1, ?_⟩, intAdjust_positive _ _ _ hp⟩
    intro y
    rw [addOptional, intLookup_adjust _ _ _ _ h.1, h.2 y]
    by_cases he : y = x
    · simp [he]
    · simp [he, Ne.symm he]

private theorem update_excl_inv (W : ℚ) (st : LiaHellyDeque) (c : LiaHellyContribution)
    (hi : ExclInv st.exclCounts st.exclQueue) (hp : IntPositive st.exclCounts) :
    ExclInv (update W st c).exclCounts (update W st c).exclQueue ∧
      IntPositive (update W st c).exclCounts := by
  let p := fun a : ℚ × ℤ => expired W c.ts a.1
  let old := st.exclQueue.takeWhile p
  let rest := st.exclQueue.dropWhile p
  have hsplit : old ++ rest = st.exclQueue := List.takeWhile_append_dropWhile
  have hx : ExclInv st.exclCounts (old ++ rest) := by rwa [hsplit]
  obtain ⟨hn, hpn⟩ := fold_decrement_inv old rest st.exclCounts hx hp
  change ExclInv (addOptional (old.foldl decrement st.exclCounts) (exclEntry c))
      (expire Prod.fst W c.ts st.exclQueue ++ (exclEntry c).toList) ∧
    IntPositive (addOptional (old.foldl decrement st.exclCounts) (exclEntry c))
  have hrest : expire Prod.fst W c.ts st.exclQueue = rest := rfl
  rw [hrest]
  exact addOptional_inv (old.foldl decrement st.exclCounts) rest (exclEntry c) hn hpn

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
    backDrop (fun b => decide (b.2 ≤ p.2)) (intChain xs) ++ [p] = intChain (xs ++ [p]) := by
  let ok := fun b : ℚ × β => decide (p.2 < b.2)
  have he : (fun b : ℚ × β => decide (b.2 ≤ p.2)) = (fun b => !ok b) := by
    funext b
    by_cases h : b.2 ≤ p.2 <;> simp [h, ok, lt_of_not_ge, not_lt_of_ge]
  have h := (intChain_decreasing xs).reverse
  have hpair : (intChain xs).reverse.Pairwise (fun a b => ok a = true → ok b = true) := by
    apply h.imp
    intro a b hab ha
    exact decide_eq_true (lt_trans (of_decide_eq_true ha) hab)
  rw [backDrop, he, keep_suffix ok _ hpair, List.filter_reverse, List.reverse_reverse,
    intChain_append]

private theorem advance_entries {α : Type} (time : α → ℚ) (entry : LiaHellyContribution → Option α)
    (ht : ∀ c a, entry c = some a → time a = c.ts) (W now : ℚ)
    (win : List LiaHellyContribution) (hm : win.Pairwise (fun a b => a.ts ≤ b.ts)) :
    expire time W now (win.filterMap entry) =
      (win.filter (fun c => decide (now - W ≤ c.ts))).filterMap entry := by
  rw [expire_filter time W now _ (entry_order time entry ht win hm), filterMap_expire time entry ht]

private theorem advance_chain {β : Type} [LinearOrder β]
    (entry : LiaHellyContribution → Option (ℚ × β))
    (ht : ∀ c a, entry c = some a → a.1 = c.ts) (W now : ℚ)
    (win : List LiaHellyContribution) (hm : win.Pairwise (fun a b => a.ts ≤ b.ts)) :
    expire Prod.fst W now (intChain (win.filterMap entry)) =
      intChain ((win.filter (fun c => decide (now - W ≤ c.ts))).filterMap entry) := by
  have ho := entry_order Prod.fst entry ht win hm
  rw [expire_filter Prod.fst W now _ (ho.sublist (intChain_sublist _)),
    intChain_filter_time _ _ ho, filterMap_expire Prod.fst entry ht]

theorem liaHellyDeque_inv_preserved (staticCongr : CrtState) (W prev : ℚ)
    (hist : List LiaHellyContribution) (st : LiaHellyDeque) (c : LiaHellyContribution)
    (hW : 0 ≤ W) (hnow : prev ≤ c.ts)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (hhist : ∀ e ∈ hist, e.ts ≤ prev)
    (h : Invariant staticCongr W prev hist st) :
    Invariant staticCongr W c.ts (hist ++ [c]) (step W st c).2 := by
  let win := activeAt W prev hist
  let rest := win.filter fun e => decide (c.ts - W ≤ e.ts)
  obtain ⟨hst, hg, hl, hu, hcv, hcl, hx, hc, hp⟩ := h
  have hwin : win.Pairwise (fun a b => a.ts ≤ b.ts) := hm.filter _
  have hall := active_advance W prev hist c hW hnow hhist
  have ⟨hcnt, hpos⟩ := update_excl_inv W st c hc hp
  change Invariant staticCongr W c.ts (hist ++ [c]) (update W st c)
  unfold Invariant
  rw [hall]
  simp only [List.filterMap_append, filterMap_singleton]
  refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, hcnt, hpos⟩
  · change expire id W c.ts st.falseGuards ++ (guardEntry c).toList = _
    rw [hg, advance_entries id guardEntry guard_time W c.ts win hwin]
  · change (lowerEntry c).elim (expire Prod.fst W c.ts st.dequeL)
        (pushLower (expire Prod.fst W c.ts st.dequeL)) = _
    rw [hl, advance_chain lowerEntry lower_time W c.ts win hwin]
    cases he : lowerEntry c with
    | none => simp only [Option.elim_none, Option.toList_none, List.append_nil]; rfl
    | some p => exact pushChain (rest.filterMap lowerEntry) p
  · change (upperEntry c).elim (expire Prod.fst W c.ts st.dequeU)
        (pushUpper (expire Prod.fst W c.ts st.dequeU)) = _
    rw [hu]
    have he := advance_chain (β := ℤᵒᵈ) upperEntry upper_time W c.ts win hwin
    change expire Prod.fst W c.ts (intUpperChain (win.filterMap upperEntry)) =
      intUpperChain (rest.filterMap upperEntry) at he
    rw [he]
    cases hv : upperEntry c with
    | none => simp only [Option.elim_none, Option.toList_none, List.append_nil]; rfl
    | some p =>
      exact pushChain (β := ℤᵒᵈ) (rest.filterMap upperEntry) p
  · dsimp only [update]
    have hexp := SwagQueue.expire_valid W c.ts st.congrSwag hcv
    cases congrEntry c with
    | none => exact hexp
    | some p => exact SwagQueue.push_valid _ p hexp
  · dsimp only [update]
    have hcongrOrd : (win.filterMap congrEntry).Pairwise (fun a b => a.1 ≤ b.1) :=
      entry_order Prod.fst congrEntry congr_time win hwin
    have hexpList : (st.congrSwag.expire W c.ts).toList =
        (win.filter fun e => decide (c.ts - W ≤ e.ts)).filterMap congrEntry := by
      rw [SwagQueue.expire_toList, hcl, dropWhile_expired_eq_filter Prod.fst W c.ts _ hcongrOrd,
        filterMap_expire Prod.fst congrEntry congr_time]
    cases hc' : congrEntry c with
    | none => simpa [Option.toList_none, List.append_nil] using hexpList
    | some p =>
      rw [SwagQueue.push_toList, hexpList]
      rfl
  · change expire Prod.fst W c.ts st.exclQueue ++ (exclEntry c).toList = _
    rw [hx, advance_entries Prod.fst exclEntry excl_time W c.ts win hwin]

/-! ### Correctness of Modular Helly + Pigeonhole Decision -/

private theorem congr_unbounded_above {m : ℕ} (hm : 0 < m) (r L : ℤ) (E : List ℤ) :
    ∃ k : ℤ, L ≤ k ∧ k % (m : ℤ) = r % (m : ℤ) ∧ k ∉ E := by
  let M : ℤ := E.foldl max L + 1
  have hge : ∀ (xs : List ℤ) (acc : ℤ), acc ≤ xs.foldl max acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact le_rfl
    | cons a xs ih => intro acc; exact (le_max_left acc a).trans (ih (max acc a))
  have hM : L < M := by have := hge E L; omega
  have hE : ∀ e ∈ E, e < M := by
    have hmem : ∀ (xs : List ℤ) (acc : ℤ), ∀ e ∈ xs, e ≤ xs.foldl max acc := by
      intro xs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        intro acc e he
        rcases List.mem_cons.mp he with rfl | he
        · exact (le_max_right acc e).trans (hge xs (max acc e))
        · exact ih (max acc a) e he
    intro e he
    have := hmem E L e he
    omega
  let kStar := M + (r - M) % (m : ℤ)
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmin := lia_helly_euclid_min_witness hm' M M r
  change M ≤ kStar ∧ kStar % (m : ℤ) = r % (m : ℤ) ∧ _ at hmin
  refine ⟨kStar, by omega, hmin.2.1, fun hkE => ?_⟩
  have := hE kStar hkE
  omega

private theorem congr_unbounded_below {m : ℕ} (hm : 0 < m) (r U : ℤ) (E : List ℤ) :
    ∃ k : ℤ, k ≤ U ∧ k % (m : ℤ) = r % (m : ℤ) ∧ k ∉ E := by
  let M : ℤ := E.foldl min U - 1
  have hle : ∀ (xs : List ℤ) (acc : ℤ), xs.foldl min acc ≤ acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact le_rfl
    | cons a xs ih => intro acc; exact (ih (min acc a)).trans (min_le_left acc a)
  have hM : M < U := by have := hle E U; omega
  have hE : ∀ e ∈ E, M < e := by
    have hmem : ∀ (xs : List ℤ) (acc : ℤ), ∀ e ∈ xs, xs.foldl min acc ≤ e := by
      intro xs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        intro acc e he
        rcases List.mem_cons.mp he with rfl | he
        · exact (hle xs (min acc e)).trans (min_le_right acc e)
        · exact ih (min acc a) e he
    intro e he
    have := hmem E U e he
    omega
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let kTop := M - (M - r) % (m : ℤ)
  have hrem_nn : 0 ≤ (M - r) % (m : ℤ) := Int.emod_nonneg _ hm'.ne'
  have hk_le : kTop ≤ M := by dsimp [kTop]; omega
  have hk_mod : kTop % (m : ℤ) = r % (m : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.dvd_iff_emod_eq_zero.mp
    refine ⟨(M - r) / (m : ℤ), ?_⟩
    have hdiv := Int.emod_add_mul_ediv (M - r) (m : ℤ)
    dsimp [kTop]
    linarith
  refine ⟨kTop, by omega, hk_mod, fun hkE => ?_⟩
  have := hE kTop hkE
  omega

private theorem decideCongrInterval_iff (m : ℕ) (hm : 0 < m) (r : ℤ)
    (optL optU : Option ℤ) (E : List ℤ) (exclCount : ℕ) (isExcluded : ℤ → Bool)
    (hcnt : exclCount = E.eraseDups.length)
    (hisExcl : ∀ z : ℤ, isExcluded z = true ↔ z ∈ E) :
    (decideCongrInterval m hm r optL optU exclCount isExcluded).1 = true ↔
      ∃ k : ℤ, (match optL with | none => True | some l => l ≤ k) ∧
        (match optU with | none => True | some u => k ≤ u) ∧
        k % (m : ℤ) = r % (m : ℤ) ∧ k ∉ E := by
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  cases optL with
  | none =>
    cases optU with
    | none =>
      simp only [decideCongrInterval, true_iff]
      obtain ⟨k, _, hkmod, hkE⟩ := congr_unbounded_above hm r 0 E
      exact ⟨k, trivial, trivial, hkmod, hkE⟩
    | some u =>
      simp only [decideCongrInterval, true_iff]
      obtain ⟨k, hku, hkmod, hkE⟩ := congr_unbounded_below hm r u E
      exact ⟨k, trivial, hku, hkmod, hkE⟩
  | some l =>
    cases optU with
    | none =>
      simp only [decideCongrInterval, true_iff]
      obtain ⟨k, hlk, hkmod, hkE⟩ := congr_unbounded_above hm r l E
      exact ⟨k, hlk, trivial, hkmod, hkE⟩
    | some u =>
      let kStar := l + (r - l) % (m : ℤ)
      have hmin := lia_helly_euclid_min_witness hm' l u r
      change l ≤ kStar ∧ kStar % (m : ℤ) = r % (m : ℤ) ∧
        (∀ k : ℤ, l ≤ k → k % (m : ℤ) = r % (m : ℤ) → kStar ≤ k) ∧ _ at hmin
      unfold decideCongrInterval
      dsimp only
      split_ifs with huk hpig
      · simp only [false_iff, not_exists, not_and]
        intro k hlk hku hkmod _
        have := hmin.2.2.1 k hlk hkmod
        omega
      · simp only [true_iff]
        have hku : kStar ≤ u := le_of_not_gt huk
        rw [hcnt] at hpig
        exact lia_congr_count_pigeonhole hm' l u r E hku hpig
      · simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true']
        have hku : kStar ≤ u := le_of_not_gt huk
        let C : ℕ := 1 + ((u - kStar) / (m : ℤ)).toNat
        constructor
        · rintro ⟨t, ht, hnot⟩
          have hq_nn : 0 ≤ (u - kStar) / (m : ℤ) := Int.ediv_nonneg (by dsimp [kStar]; omega) hm'.le
          have htoNat : (((u - kStar) / (m : ℤ)).toNat : ℤ) = (u - kStar) / (m : ℤ) :=
            Int.toNat_of_nonneg hq_nn
          have ht_le : (t : ℤ) ≤ (u - kStar) / (m : ℤ) := by
            have ht' : t < C := ht
            dsimp [C] at ht'
            omega
          have hmul_le : (t : ℤ) * (m : ℤ) ≤ u - kStar := by
            have h1 : (t : ℤ) * (m : ℤ) ≤ ((u - kStar) / (m : ℤ)) * (m : ℤ) :=
              Int.mul_le_mul_of_nonneg_right ht_le hm'.le
            have hdiv := Int.emod_add_mul_ediv (u - kStar) (m : ℤ)
            have hrem : 0 ≤ (u - kStar) % (m : ℤ) := Int.emod_nonneg _ hm'.ne'
            linarith
          refine ⟨kStar + (t : ℤ) * (m : ℤ), ?_, by dsimp [kStar] at *; omega, ?_, ?_⟩
          · have hnn : 0 ≤ (t : ℤ) * (m : ℤ) := mul_nonneg (Int.natCast_nonneg t) hm'.le
            dsimp [kStar]
            omega
          · rw [Int.add_mul_emod_self_right, hmin.2.1]
          · intro hmem
            have htrue := (hisExcl _).mpr hmem
            rw [hnot] at htrue
            cases htrue
        · rintro ⟨k, hlk, hku', hkmod, hkE⟩
          have hks : kStar ≤ k := hmin.2.2.1 k hlk hkmod
          have hdvd : (m : ℤ) ∣ k - kStar := by
            rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hkmod, hmin.2.1]
          rcases hdvd with ⟨q, hq⟩
          have hq_nn : 0 ≤ q := by nlinarith
          have hq_le : q ≤ (u - kStar) / (m : ℤ) := by
            apply Int.le_ediv_of_mul_le hm'
            nlinarith
          let t : ℕ := q.toNat
          have ht_eq : (t : ℤ) = q := Int.toNat_of_nonneg hq_nn
          have hk_eq : kStar + (t : ℤ) * (m : ℤ) = k := by rw [ht_eq]; linarith
          have hq_toNat : (((u - kStar) / (m : ℤ)).toNat : ℤ) = (u - kStar) / (m : ℤ) :=
            Int.toNat_of_nonneg (Int.ediv_nonneg (by dsimp [kStar]; omega) hm'.le)
          refine ⟨t, ?_, ?_⟩
          · change t < 1 + ((u - kStar) / (m : ℤ)).toNat
            omega
          · rw [hk_eq]
            by_contra hcon
            have htrue : isExcluded k = true := by
              cases hc : isExcluded k <;> simp_all
            exact hkE ((hisExcl k).mp htrue)

private theorem all_guards (xs : List LiaHellyContribution) :
    (xs.filterMap guardEntry).isEmpty = xs.all LiaHellyContribution.guardOk := by
  induction xs with
  | nil => rfl
  | cons c xs ih => cases h : c.guardOk <;> simp [guardEntry, h, ih]

private theorem lower_option_iff (xs : List ℤ) (k : ℤ) :
    (∀ l ∈ xs, l ≤ k) ↔
      (match maxOptionInt xs with | none => True | some l => l ≤ k) := by
  cases h : maxOptionInt xs with
  | none =>
    rw [maxOptionInt_eq_none_iff] at h
    subst xs
    simp
  | some l =>
    obtain ⟨hl, hall⟩ := maxOptionInt_eq_some h
    exact ⟨fun f => f l hl, fun hlk x hx => (hall x hx).trans hlk⟩

private theorem upper_option_iff (xs : List ℤ) (k : ℤ) :
    (∀ u ∈ xs, k ≤ u) ↔
      (match minOptionInt xs with | none => True | some u => k ≤ u) := by
  cases h : minOptionInt xs with
  | none =>
    rw [minOptionInt_eq_none_iff] at h
    subst xs
    simp
  | some u =>
    obtain ⟨hu, hall⟩ := minOptionInt_eq_some h
    exact ⟨fun f => f u hu, fun hku x hx => hku.trans (hall x hx)⟩

private theorem foldl_crtMerge_holds (xs : List CrtState) (init : CrtState) (k : ℤ) :
    (xs.foldl crtMerge init).holds k ↔ init.holds k ∧ ∀ c ∈ xs, c.holds k := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, crtMerge_holds_iff, List.forall_mem_cons, and_assoc]

private theorem all_filterMap_map {α β γ : Type} (hist : List α) (f : α → Option β)
    (g : β → γ) (p : γ → Prop) :
    (∀ y ∈ (hist.filterMap f).map g, p y) ↔ ∀ e ∈ hist, ∀ v, f e = some v → p (g v) := by
  simp only [List.mem_map, List.mem_filterMap]
  constructor
  · intro h e he v hv
    exact h (g v) ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro h y ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact h e he v hv

private theorem decideState_iff_exists_real (staticCongr : CrtState) (W now : ℚ)
    (hist : List LiaHellyContribution) (st : LiaHellyDeque)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts))
    (hi : Invariant staticCongr W now hist st) :
    decideState st = true ↔
      ∃ k : ℤ, staticCongr.holds k ∧ ∀ e ∈ activeAt W now hist, LiaContributionHolds e k := by
  let win := activeAt W now hist
  have hw : win.Pairwise (fun a b => a.ts ≤ b.ts) := hm.filter _
  obtain ⟨hst, hg, hl, hu, hcv, hcl, hx, hexcl, hpos⟩ := hi
  have hnodup1 : (st.exclCounts.map Prod.fst).Nodup := intUnique_keys_nodup st.exclCounts hexcl.1
  have hnodup2 : (st.exclQueue.map Prod.snd).eraseDups.Nodup := eraseDups_nodup_int _
  have hmem : ∀ x, x ∈ st.exclCounts.map Prod.fst ↔
      x ∈ (st.exclQueue.map Prod.snd).eraseDups := by
    intro x
    rw [mem_intKeys_iff_pos st.exclCounts hexcl.1 hpos x, hexcl.2 x, List.count_pos_iff]
    exact (List.mem_eraseDups).symm
  have hperm : (st.exclCounts.map Prod.fst).Perm (st.exclQueue.map Prod.snd).eraseDups :=
    (List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr hmem
  have hcntLen : st.exclCounts.length = (st.exclQueue.map Prod.snd).eraseDups.length := by
    rw [← List.length_map (f := Prod.fst), hperm.length_eq]
  have hisExcl : ∀ z : ℤ, (0 < intLookup z st.exclCounts) ↔ z ∈ st.exclQueue.map Prod.snd := by
    intro z
    rw [hexcl.2 z, List.count_pos_iff]
  have hlo : st.dequeL.head?.map Prod.snd = maxOptionInt ((win.filterMap lowerEntry).map Prod.snd) := by
    rw [hl]
    exact intChain_head_maxOption (entry_order Prod.fst lowerEntry lower_time win hw)
  have hup : st.dequeU.head?.map Prod.snd = minOptionInt ((win.filterMap upperEntry).map Prod.snd) := by
    rw [hu]
    exact intUpperChain_head_minOption (entry_order Prod.fst upperEntry upper_time win hw)
  have hcongr : ∀ k : ℤ, (crtMerge st.staticCongr st.congrSwag.current).holds k ↔
      staticCongr.holds k ∧ ∀ e ∈ win, ∀ cs, e.optCongr = some cs → cs.holds k := by
    intro k
    rw [crtMerge_holds_iff, hst, SwagQueue.swag_current_iff_all st.congrSwag hcv k, hcl]
    simp only [List.mem_filterMap, congrEntry, Option.map_eq_some_iff]
    constructor
    · rintro ⟨hs, hc⟩
      refine ⟨hs, fun e he cs hcs => ?_⟩
      exact hc (e.ts, cs) ⟨e, he, cs, hcs, rfl⟩
    · rintro ⟨hs, hc⟩
      refine ⟨hs, ?_⟩
      rintro p ⟨e, he, cs, hcs, rfl⟩
      exact hc e he cs hcs
  have hbounds : ∀ k : ℤ,
      ((∀ e ∈ win, ∀ l, e.optLower = some l → l ≤ k) ∧
       (∀ e ∈ win, ∀ u, e.optUpper = some u → k ≤ u) ∧
       (∀ e ∈ win, ∀ x, e.optExcl = some x → k ≠ x)) ↔
      ((match st.dequeL.head?.map Prod.snd with | none => True | some l => l ≤ k) ∧
       (match st.dequeU.head?.map Prod.snd with | none => True | some u => k ≤ u) ∧
       k ∉ st.exclQueue.map Prod.snd) := by
    intro k
    rw [hlo, hup, ← lower_option_iff, ← upper_option_iff,
      all_filterMap_map win lowerEntry, all_filterMap_map win upperEntry, hx]
    constructor
    · rintro ⟨hlw, huw, hexw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro e he p hp
        simp only [lowerEntry, Option.map_eq_some_iff] at hp
        rcases hp with ⟨l, hle, rfl⟩
        exact hlw e he l hle
      · intro e he p hp
        simp only [upperEntry, Option.map_eq_some_iff] at hp
        rcases hp with ⟨u, hue, rfl⟩
        exact huw e he u hue
      · intro hmem_x
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem_x
        obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hp
        simp only [exclEntry, Option.map_eq_some_iff] at heq
        rcases heq with ⟨x, hx', rfl⟩
        exact hexw e he x hx' rfl
    · rintro ⟨hlw, huw, hexw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro e he l hle
        exact hlw e he (e.ts, l) (by simp [lowerEntry, hle])
      · intro e he u hue
        exact huw e he (e.ts, u) (by simp [upperEntry, hue])
      · intro e he x hxe hkx
        apply hexw
        exact List.mem_map.mpr ⟨(e.ts, x), List.mem_filterMap.mpr ⟨e, he, by simp [exclEntry, hxe]⟩,
          hkx.symm⟩
  -- Compare with decideStateWithProbe
  unfold decideState decideStateWithProbe
  by_cases hfg : st.falseGuards.isEmpty = true
  · have hg_all : win.all LiaHellyContribution.guardOk = true := by
      rw [← all_guards, ← hg, hfg]
    simp only [hfg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hc : crtMerge st.staticCongr st.congrSwag.current with
    | inconsistent =>
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro k ⟨hs, hk⟩
      have hff := (hcongr k).mpr ⟨hs, fun e he => (hk e he).2.2.2.1⟩
      rw [hc] at hff
      exact hff
    | any =>
      have hcongr_true : ∀ k : ℤ, staticCongr.holds k ∧
          (∀ e ∈ win, ∀ cs, e.optCongr = some cs → cs.holds k) ↔ True := by
        intro k
        rw [← hcongr k, hc]
        rfl
      have hres := decideCongrInterval_iff 1 Nat.zero_lt_one 0
        (st.dequeL.head?.map Prod.snd) (st.dequeU.head?.map Prod.snd)
        (st.exclQueue.map Prod.snd) st.exclCounts.length
        (fun z => decide (0 < intLookup z st.exclCounts)) hcntLen (fun z => by simp [hisExcl])
      simp only [Nat.cast_one, Int.emod_one] at hres
      rw [hres]
      constructor
      · rintro ⟨k, hlk, hku, _, hkx⟩
        have hb := (hbounds k).mpr ⟨hlk, hku, hkx⟩
        have hcs := (hcongr_true k).mpr trivial
        refine ⟨k, hcs.1, fun e he => ?_⟩
        exact ⟨List.all_eq_true.mp hg_all e he, hb.1 e he, hb.2.1 e he, hcs.2 e he, hb.2.2 e he⟩
      · rintro ⟨k, hs, hk⟩
        have hb := (hbounds k).mp ⟨fun e he => (hk e he).2.1,
          fun e he => (hk e he).2.2.1, fun e he => (hk e he).2.2.2.2⟩
        exact ⟨k, hb.1, hb.2.1, trivial, hb.2.2⟩
    | mod m hm r =>
      have hcongr_mod : ∀ k : ℤ, staticCongr.holds k ∧
          (∀ e ∈ win, ∀ cs, e.optCongr = some cs → cs.holds k) ↔
          k % (m : ℤ) = r % (m : ℤ) := by
        intro k
        rw [← hcongr k, hc]
        rfl
      have hres := decideCongrInterval_iff m hm r
        (st.dequeL.head?.map Prod.snd) (st.dequeU.head?.map Prod.snd)
        (st.exclQueue.map Prod.snd) st.exclCounts.length
        (fun z => decide (0 < intLookup z st.exclCounts)) hcntLen (fun z => by simp [hisExcl])
      rw [hres]
      constructor
      · rintro ⟨k, hlk, hku, hkmod, hkx⟩
        have hb := (hbounds k).mpr ⟨hlk, hku, hkx⟩
        have hcs := (hcongr_mod k).mpr hkmod
        refine ⟨k, hcs.1, fun e he => ?_⟩
        exact ⟨List.all_eq_true.mp hg_all e he, hb.1 e he, hb.2.1 e he, hcs.2 e he, hb.2.2 e he⟩
      · rintro ⟨k, hs, hk⟩
        have hb := (hbounds k).mp ⟨fun e he => (hk e he).2.1,
          fun e he => (hk e he).2.2.1, fun e he => (hk e he).2.2.2.2⟩
        have hmod := (hcongr_mod k).mp ⟨hs, fun e he => (hk e he).2.2.2.1⟩
        exact ⟨k, hb.1, hb.2.1, hmod, hb.2.2⟩
  · have hfg_false : st.falseGuards.isEmpty = false := Bool.eq_false_iff.mpr hfg
    simp only [hfg_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
    intro k ⟨_, hk⟩
    have hnot : win.all LiaHellyContribution.guardOk = false := by
      rw [← all_guards, ← hg, hfg_false]
    have hall : win.all LiaHellyContribution.guardOk = true :=
      List.all_eq_true.mpr (fun e he => (hk e he).1)
    rw [hall] at hnot
    cases hnot

theorem decideLiaWindow_iff_exists_real (staticCongr : CrtState) (win : List LiaHellyContribution) :
    decideLiaWindow staticCongr win = true ↔
      ∃ k : ℤ, staticCongr.holds k ∧ ∀ e ∈ win, LiaContributionHolds e k := by
  unfold decideLiaWindow
  by_cases hg : win.all LiaHellyContribution.guardOk = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let optL := maxOptionInt ((win.filterMap lowerEntry).map Prod.snd)
    let optU := minOptionInt ((win.filterMap upperEntry).map Prod.snd)
    let congr := ((win.filterMap congrEntry).map Prod.snd).foldl crtMerge staticCongr
    let excl := ((win.filterMap exclEntry).map Prod.snd).eraseDups
    have hcongr : ∀ k : ℤ, congr.holds k ↔
        staticCongr.holds k ∧ ∀ e ∈ win, ∀ cs, e.optCongr = some cs → cs.holds k := by
      intro k
      dsimp only [congr]
      rw [foldl_crtMerge_holds, all_filterMap_map win congrEntry]
      constructor
      · rintro ⟨hs, hc⟩
        exact ⟨hs, fun e he cs hcs => hc e he (e.ts, cs) (by simp [congrEntry, hcs])⟩
      · rintro ⟨hs, hc⟩
        refine ⟨hs, fun e he p hp => ?_⟩
        simp only [congrEntry, Option.map_eq_some_iff] at hp
        rcases hp with ⟨cs, hcs, rfl⟩
        exact hc e he cs hcs
    have hbounds : ∀ k : ℤ,
        ((∀ e ∈ win, ∀ l, e.optLower = some l → l ≤ k) ∧
         (∀ e ∈ win, ∀ u, e.optUpper = some u → k ≤ u) ∧
         (∀ e ∈ win, ∀ x, e.optExcl = some x → k ≠ x)) ↔
        ((match optL with | none => True | some l => l ≤ k) ∧
         (match optU with | none => True | some u => k ≤ u) ∧
         k ∉ excl) := by
      intro k
      dsimp only [optL, optU, excl]
      rw [← lower_option_iff, ← upper_option_iff,
        all_filterMap_map win lowerEntry, all_filterMap_map win upperEntry, List.mem_eraseDups]
      constructor
      · rintro ⟨hlw, huw, hexw⟩
        refine ⟨fun e he p hp => ?_, fun e he p hp => ?_, fun hmem => ?_⟩
        · simp only [lowerEntry, Option.map_eq_some_iff] at hp
          rcases hp with ⟨l, hl, rfl⟩
          exact hlw e he l hl
        · simp only [upperEntry, Option.map_eq_some_iff] at hp
          rcases hp with ⟨u, hu, rfl⟩
          exact huw e he u hu
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hp
          simp only [exclEntry, Option.map_eq_some_iff] at heq
          rcases heq with ⟨x, hx, rfl⟩
          exact hexw e he x hx rfl
      · rintro ⟨hlw, huw, hexw⟩
        refine ⟨fun e he l hl => hlw e he (e.ts, l) (by simp [lowerEntry, hl]),
          fun e he u hu => huw e he (e.ts, u) (by simp [upperEntry, hu]),
          fun e he x hx hkx => ?_⟩
        apply hexw
        exact List.mem_map.mpr ⟨(e.ts, x), List.mem_filterMap.mpr ⟨e, he, by simp [exclEntry, hx]⟩,
          hkx.symm⟩
    have hexcl_id : excl.eraseDups.length = excl.length := by
      have hnd := eraseDups_nodup_int ((win.filterMap exclEntry).map Prod.snd)
      have hperm := (List.perm_ext_iff_of_nodup (eraseDups_nodup_int excl) hnd).mpr
        (fun x => List.mem_eraseDups)
      exact hperm.length_eq
    cases hcg : ((win.filterMap congrEntry).map Prod.snd).foldl crtMerge staticCongr with
    | inconsistent =>
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro k ⟨hs, hk⟩
      have hf := (hcongr k).mpr ⟨hs, fun e he => (hk e he).2.2.2.1⟩
      change ((((win.filterMap congrEntry).map Prod.snd).foldl crtMerge staticCongr).holds k) at hf
      rw [hcg] at hf
      exact hf
    | any =>
      have hres := decideCongrInterval_iff 1 Nat.zero_lt_one 0 optL optU excl excl.length
        (fun z => excl.contains z) hexcl_id.symm (fun z => List.contains_iff_mem)
      simp only [Nat.cast_one, Int.emod_one] at hres
      change (decideCongrInterval 1 Nat.zero_lt_one 0 optL optU excl.length
          (fun z => excl.contains z)).1 = true ↔ _
      rw [hres]
      constructor
      · rintro ⟨k, hlk, hku, _, hkE⟩
        have hb := (hbounds k).mpr ⟨hlk, hku, hkE⟩
        have hc := (hcongr k).mp (by change ((((win.filterMap congrEntry).map Prod.snd).foldl crtMerge staticCongr).holds k); rw [hcg]; trivial)
        exact ⟨k, hc.1, fun e he => ⟨List.all_eq_true.mp hg e he, hb.1 e he, hb.2.1 e he,
          hc.2 e he, hb.2.2 e he⟩⟩
      · rintro ⟨k, hs, hk⟩
        have hb := (hbounds k).mp ⟨fun e he => (hk e he).2.1, fun e he => (hk e he).2.2.1,
          fun e he => (hk e he).2.2.2.2⟩
        exact ⟨k, hb.1, hb.2.1, trivial, hb.2.2⟩
    | mod m hm r =>
      have hres := decideCongrInterval_iff m hm r optL optU excl excl.length
        (fun z => excl.contains z) hexcl_id.symm (fun z => List.contains_iff_mem)
      change (decideCongrInterval m hm r optL optU excl.length
          (fun z => excl.contains z)).1 = true ↔ _
      rw [hres]
      constructor
      · rintro ⟨k, hlk, hku, hkmod, hkE⟩
        have hb := (hbounds k).mpr ⟨hlk, hku, hkE⟩
        have hc := (hcongr k).mp (by change ((((win.filterMap congrEntry).map Prod.snd).foldl crtMerge staticCongr).holds k); rw [hcg]; exact hkmod)
        exact ⟨k, hc.1, fun e he => ⟨List.all_eq_true.mp hg e he, hb.1 e he, hb.2.1 e he,
          hc.2 e he, hb.2.2 e he⟩⟩
      · rintro ⟨k, hs, hk⟩
        have hb := (hbounds k).mp ⟨fun e he => (hk e he).2.1, fun e he => (hk e he).2.2.1,
          fun e he => (hk e he).2.2.2.2⟩
        have hkmod : k % (m : ℤ) = r % (m : ℤ) := by
          have := (hcongr k).mpr ⟨hs, fun e he => (hk e he).2.2.2.1⟩
          change ((((win.filterMap congrEntry).map Prod.snd).foldl crtMerge staticCongr).holds k) at this
          rw [hcg] at this
          exact this
        exact ⟨k, hb.1, hb.2.1, hkmod, hb.2.2⟩
  · have hgf : win.all LiaHellyContribution.guardOk = false := by
      cases hh : win.all LiaHellyContribution.guardOk <;> simp_all
    simp only [hgf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
    intro k ⟨_, hk⟩
    have hall : win.all LiaHellyContribution.guardOk = true :=
      List.all_eq_true.mpr (fun e he => (hk e he).1)
    rw [hall] at hgf
    cases hgf

theorem liaHellyDeque_step_correct (staticCongr : CrtState) (W prev : ℚ)
    (hist : List LiaHellyContribution) (st : LiaHellyDeque) (c : LiaHellyContribution)
    (hW : 0 ≤ W) (hnow : prev ≤ c.ts)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (hhist : ∀ e ∈ hist, e.ts ≤ prev)
    (h : Invariant staticCongr W prev hist st) :
    let res := step W st c
    res.1 = decideLiaWindow staticCongr (activeAt W c.ts (hist ++ [c])) ∧
      (res.1 = true ↔
        ∃ k : ℤ, staticCongr.holds k ∧
          ∀ e ∈ activeAt W c.ts (hist ++ [c]), LiaContributionHolds e k) := by
  intro res
  have hm' : (hist ++ [c]).Pairwise (fun a b => a.ts ≤ b.ts) := List.pairwise_append.2
    ⟨hm, by simp, fun a ha b hb => (List.mem_singleton.1 hb).symm ▸ (hhist a ha).trans hnow⟩
  have hinv' := liaHellyDeque_inv_preserved staticCongr W prev hist st c hW hnow hm hhist h
  have hiff1 := decideState_iff_exists_real staticCongr W c.ts (hist ++ [c]) res.2 hm' hinv'
  have hiff2 := decideLiaWindow_iff_exists_real staticCongr (activeAt W c.ts (hist ++ [c]))
  have hbool : res.1 = decideLiaWindow staticCongr (activeAt W c.ts (hist ++ [c])) := by
    rw [Bool.eq_iff_iff]
    exact hiff1.trans hiff2.symm
  exact ⟨hbool, hiff1⟩

theorem liaHellyDeque_pigeonhole_skips_excl (st : LiaHellyDeque)
    (h : match st.dequeL.head?.map Prod.snd, st.dequeU.head?.map Prod.snd,
             crtMerge st.staticCongr st.congrSwag.current with
         | _, _, .inconsistent => True
         | none, _, _ => True
         | _, none, _ => True
         | some _, some _, .any =>
             let l := (st.dequeL.head?.map Prod.snd).getD 0
             let u := (st.dequeU.head?.map Prod.snd).getD 0
             u < l ∨ st.exclCounts.length < 1 + (u - l).toNat
         | some _, some _, .mod m _ r =>
             let l := (st.dequeL.head?.map Prod.snd).getD 0
             let u := (st.dequeU.head?.map Prod.snd).getD 0
             let kStar := l + (r - l) % (m : ℤ)
             u < kStar ∨ st.exclCounts.length < 1 + ((u - kStar) / (m : ℤ)).toNat) :
    (decideStateWithProbe st).2 = false := by
  unfold decideStateWithProbe
  by_cases hfg : st.falseGuards.isEmpty
  · simp only [hfg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hl : st.dequeL.head?.map Prod.snd with
    | none =>
      cases hu : st.dequeU.head?.map Prod.snd <;>
        cases hc : crtMerge st.staticCongr st.congrSwag.current <;>
        simp [decideCongrInterval]
    | some l =>
      cases hu : st.dequeU.head?.map Prod.snd with
      | none =>
        cases hc : crtMerge st.staticCongr st.congrSwag.current <;>
          simp [decideCongrInterval]
      | some u =>
        cases hc : crtMerge st.staticCongr st.congrSwag.current with
        | inconsistent => simp
        | any =>
          simp only [hl, hu, hc, Option.getD_some] at h
          dsimp only [decideCongrInterval]
          simp only [Nat.cast_one, Int.emod_one, add_zero, Int.ediv_one]
          rcases h with hlt | hwide
          · simp [hlt]
          · by_cases hlt : u < l
            · simp [hlt]
            · simp [hlt, hwide]
        | mod m hm r =>
          simp only [hl, hu, hc, Option.getD_some] at h
          dsimp only [decideCongrInterval]
          rcases h with hlt | hwide
          · simp [hlt]
          · by_cases hlt : u < l + (r - l) % (m : ℤ)
            · simp [hlt]
            · simp [hlt, hwide]
  · simp [hfg]

end LiaHellyDeque

end CRV
