module

public import CrvBlock5.LiaHelly
public import CrvBlock3.SortedCells

@[expose] public section

namespace CRV

/-! # Efficient LIA Cut-and-Period Sampling (`philly.pdf` §1.6.6)

Implements 1D Presburger evaluation with:
- Zero inequality-coefficient LCM blowup via `liaSignSplit` (`floor`/`ceil` cuts);
- Exact reduced period `lcm_k (m_k / gcd(|a_k|, m_k))` across congruence atoms;
- One-pass tight `buildLiaSamples` (`O(|cuts| * (M + 1))`, strictly increasing, zero pairwise midpoints);
- 3-tier `tieredLiaDecide1` integrating discrete Helly `O(1)` wide-interval skip + tight cut sampling.
-/

def intExtend {V : Type} (ν : V → Int) (a : Int) : Option V → Int
  | none => a
  | some v => ν v

def SameIntCutOrder (cuts : List Int) (x y : Int) : Prop :=
  ∀ c ∈ cuts, (x < c ↔ y < c) ∧ (x = c ↔ y = c)

theorem le_iff_of_lt_eq_congr {x y c : Int} (h : (x < c ↔ y < c) ∧ (x = c ↔ y = c)) :
    (x ≤ c ↔ y ≤ c) ∧ (c ≤ x ↔ c ≤ y) := by
  constructor
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h.1, h.2]
  · rw [← not_lt, ← not_lt]
    exact not_congr h.1

theorem liaSignSplit_cut_invariant (A B : Int) (op : CmpOp) {cuts : List Int} {x y : Int}
    (hcut : ∀ c, (liaSignSplit A B op).cutOf = some c → c ∈ cuts)
    (h : SameIntCutOrder cuts x y) :
    op.eval (A * x) B ↔ op.eval (A * y) B := by
  rw [← liaSignSplit_sound A B op x, ← liaSignSplit_sound A B op y]
  cases hb : liaSignSplit A B op with
  | guard b => rfl
  | lower l =>
      have hc := h l (hcut l (by simp [hb, LiaSplitBound.cutOf]))
      exact (le_iff_of_lt_eq_congr hc).2
  | upper u =>
      have hc := h u (hcut u (by simp [hb, LiaSplitBound.cutOf]))
      exact (le_iff_of_lt_eq_congr hc).1
  | exact c => exact (h c (hcut c (by simp [hb, LiaSplitBound.cutOf]))).2
  | neq c => exact not_congr (h c (hcut c (by simp [hb, LiaSplitBound.cutOf]))).2

structure LinearIntAtom1D where
  A : Int
  B : Int
  op : CmpOp
  deriving DecidableEq, Repr

namespace LinearIntAtom1D

def eval (a : LinearIntAtom1D) (z : Int) : Prop := a.op.eval (a.A * z) a.B

def evalBool (a : LinearIntAtom1D) (z : Int) : Bool := decide (a.op.eval (a.A * z) a.B)

def cutOf (a : LinearIntAtom1D) : Option Int := (liaSignSplit a.A a.B a.op).cutOf

end LinearIntAtom1D

structure CongrIntAtom1D where
  A : Int
  B : Int
  modulus : Nat
  modulus_pos : 0 < modulus
  rem : Int
  deriving DecidableEq

namespace CongrIntAtom1D

def eval (c : CongrIntAtom1D) (z : Int) : Prop :=
  (c.A * z + c.B) % (c.modulus : Int) = c.rem % (c.modulus : Int)

def evalBool (c : CongrIntAtom1D) (z : Int) : Bool :=
  decide ((c.A * z + c.B) % (c.modulus : Int) = c.rem % (c.modulus : Int))

def reducedPeriod (c : CongrIntAtom1D) : Nat :=
  if c.A = 0 then 1 else c.modulus / Nat.gcd c.A.natAbs c.modulus

theorem reducedPeriod_pos (c : CongrIntAtom1D) : 0 < c.reducedPeriod := by
  unfold reducedPeriod
  split_ifs with h0
  · exact Nat.zero_lt_one
  · exact Nat.div_pos (Nat.gcd_le_right _ c.modulus_pos)
      (Nat.gcd_pos_of_pos_right _ c.modulus_pos)

theorem modulus_dvd_mul_reducedPeriod (c : CongrIntAtom1D) :
    (c.modulus : Int) ∣ c.A * (c.reducedPeriod : Int) := by
  unfold reducedPeriod
  by_cases h0 : c.A = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    let g := Nat.gcd c.A.natAbs c.modulus
    have hgA : g ∣ c.A.natAbs := Nat.gcd_dvd_left _ _
    have hgm : g ∣ c.modulus := Nat.gcd_dvd_right _ _
    have hnat : c.modulus ∣ c.A.natAbs * (c.modulus / g) := by
      refine ⟨c.A.natAbs / g, ?_⟩
      calc
        c.A.natAbs * (c.modulus / g) = (c.A.natAbs / g * g) * (c.modulus / g) := by
          rw [Nat.div_mul_cancel hgA]
        _ = (g * (c.modulus / g)) * (c.A.natAbs / g) := by ring
        _ = c.modulus * (c.A.natAbs / g) := by rw [Nat.mul_div_cancel' hgm]
    have hint : (c.modulus : Int) ∣ (c.A.natAbs : Int) * ((c.modulus / g : Nat) : Int) := by
      exact_mod_cast hnat
    rcases Int.natAbs_eq c.A with hpos | hneg
    · rw [hpos]
      exact hint
    · have hsub : (c.A.natAbs : Int) = -c.A := by omega
      rw [hsub, neg_mul] at hint
      exact dvd_neg.mp hint

theorem eval_congr_of_period (c : CongrIntAtom1D) {M : Nat} (_hM : 0 < M)
    (hdvd : (c.modulus : Int) ∣ c.A * (M : Int)) {x y : Int}
    (hmod : y % (M : Int) = x % (M : Int)) :
    c.eval x ↔ c.eval y := by
  have hMsub : (M : Int) ∣ y - x := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact hmod
  have hA : c.A * (M : Int) ∣ c.A * (y - x) := mul_dvd_mul_left c.A hMsub
  have hm : (c.modulus : Int) ∣ (c.A * y + c.B) - (c.A * x + c.B) := by
    have heq : (c.A * y + c.B) - (c.A * x + c.B) = c.A * (y - x) := by ring
    rw [heq]
    exact dvd_trans hdvd hA
  have heqmod : (c.A * y + c.B) % (c.modulus : Int) = (c.A * x + c.B) % (c.modulus : Int) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr ((Int.dvd_iff_emod_eq_zero).mp hm)
  simp [eval, heqmod]

end CongrIntAtom1D

inductive BoolLIA where
  | cmp (a : LinearIntAtom1D)
  | congr (c : CongrIntAtom1D)
  | guard (b : Bool)
  | neg (p : BoolLIA)
  | conj (p q : BoolLIA)
  | disj (p q : BoolLIA)

namespace BoolLIA

def eval (z : Int) : BoolLIA → Prop
  | .cmp a => a.eval z
  | .congr c => c.eval z
  | .guard b => b = true
  | .neg p => ¬ eval z p
  | .conj p q => eval z p ∧ eval z q
  | .disj p q => eval z p ∨ eval z q

def evalBool (z : Int) : BoolLIA → Bool
  | .cmp a => a.evalBool z
  | .congr c => c.evalBool z
  | .guard b => b
  | .neg p => !evalBool z p
  | .conj p q => evalBool z p && evalBool z q
  | .disj p q => evalBool z p || evalBool z q

theorem evalBool_iff (z : Int) (p : BoolLIA) : p.evalBool z = true ↔ p.eval z := by
  induction p with
  | cmp a => simp [evalBool, eval, LinearIntAtom1D.evalBool, LinearIntAtom1D.eval]
  | congr c => simp [evalBool, eval, CongrIntAtom1D.evalBool, CongrIntAtom1D.eval]
  | guard b => simp [evalBool, eval]
  | neg p ih => cases h : p.evalBool z <;> simp [evalBool, eval, ← ih, h]
  | conj p q ihp ihq => simp [evalBool, eval, ihp, ihq]
  | disj p q ihp ihq => simp [evalBool, eval, ihp, ihq]

def cutsOf : BoolLIA → List Int
  | .cmp a => a.cutOf.toList
  | .congr _ => []
  | .guard _ => []
  | .neg p => cutsOf p
  | .conj p q => cutsOf p ++ cutsOf q
  | .disj p q => cutsOf p ++ cutsOf q

def periodOf : BoolLIA → Nat
  | .cmp _ => 1
  | .congr c => c.reducedPeriod
  | .guard _ => 1
  | .neg p => periodOf p
  | .conj p q => Nat.lcm (periodOf p) (periodOf q)
  | .disj p q => Nat.lcm (periodOf p) (periodOf q)

theorem periodOf_pos (p : BoolLIA) : 0 < p.periodOf := by
  induction p with
  | cmp _ | guard _ => exact Nat.zero_lt_one
  | congr c => exact c.reducedPeriod_pos
  | neg p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq => exact Nat.lcm_pos ihp ihq

private theorem eval_congr_of_period_multiple (p : BoolLIA) {M : Nat} (hM : 0 < M)
    (hpM : p.periodOf ∣ M) {x y : Int}
    (hcut : SameIntCutOrder p.cutsOf x y) (hmod : y % (M : Int) = x % (M : Int)) :
    p.eval x ↔ p.eval y := by
  induction p with
  | guard b => rfl
  | cmp a =>
      refine liaSignSplit_cut_invariant a.A a.B a.op ?_ hcut
      intro c hc
      simpa [cutsOf, LinearIntAtom1D.cutOf] using hc
  | congr c =>
      have hdiv : c.reducedPeriod ∣ M := hpM
      have hdivInt : (c.reducedPeriod : Int) ∣ (M : Int) := by exact_mod_cast hdiv
      have hdvd : (c.modulus : Int) ∣ c.A * (M : Int) :=
        dvd_trans c.modulus_dvd_mul_reducedPeriod (mul_dvd_mul_left c.A hdivInt)
      exact c.eval_congr_of_period hM hdvd hmod
  | neg p ih =>
      exact not_congr (ih hpM hcut)
  | conj p q ihp ihq =>
      have hcutP : SameIntCutOrder p.cutsOf x y := fun c hc => hcut c (by simp [cutsOf, hc])
      have hcutQ : SameIntCutOrder q.cutsOf x y := fun c hc => hcut c (by simp [cutsOf, hc])
      have hp : p.periodOf ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) hpM
      have hq : q.periodOf ∣ M := dvd_trans (Nat.dvd_lcm_right _ _) hpM
      exact and_congr (ihp hp hcutP) (ihq hq hcutQ)
  | disj p q ihp ihq =>
      have hcutP : SameIntCutOrder p.cutsOf x y := fun c hc => hcut c (by simp [cutsOf, hc])
      have hcutQ : SameIntCutOrder q.cutsOf x y := fun c hc => hcut c (by simp [cutsOf, hc])
      have hp : p.periodOf ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) hpM
      have hq : q.periodOf ∣ M := dvd_trans (Nat.dvd_lcm_right _ _) hpM
      exact or_congr (ihp hp hcutP) (ihq hq hcutQ)

theorem eval_congr_cell_period (p : BoolLIA) {x y : Int}
    (hcut : SameIntCutOrder p.cutsOf x y)
    (hmod : y % (p.periodOf : Int) = x % (p.periodOf : Int)) :
    p.eval x ↔ p.eval y :=
  eval_congr_of_period_multiple p p.periodOf_pos dvd_rfl hcut hmod

end BoolLIA

/-! ## One-pass tight `buildLiaSamples` (`philly.pdf` §1.6.6) -/

def liaBlocks (M : Nat) (cur : Int) : List Int → List Int
  | [] => (List.range (M + 1)).map (fun k : Nat => cur + (k : Int))
  | nxt :: tl =>
      let cnt := min (M + 1) (nxt - cur).toNat
      ((List.range cnt).map (fun k : Nat => cur + (k : Int))) ++ liaBlocks M nxt tl

def buildLiaSamples (cuts : List Int) (M : Nat) : List Int :=
  match sortDedup cuts with
  | [] => (List.range M).map Int.ofNat
  | b₀ :: rest =>
      let leftTail := (List.range M).map (fun k : Nat => b₀ - (M : Int) + (k : Int))
      leftTail ++ liaBlocks M b₀ rest

theorem buildLiaSamples_nonempty {cuts : List Int} {M : Nat} (hM : 0 < M) :
    buildLiaSamples cuts M ≠ [] := by
  unfold buildLiaSamples
  cases sortDedup cuts with
  | nil => simp [hM.ne']
  | cons b₀ rest =>
      intro h
      have hnil := (List.append_eq_nil_iff.mp h).1
      simp [hM.ne'] at hnil

private theorem liaBlocks_length_le (M : Nat) (cur : Int) (rest : List Int) :
    (liaBlocks M cur rest).length ≤ rest.length * (M + 1) + (M + 1) := by
  induction rest generalizing cur with
  | nil => simp [liaBlocks]
  | cons nxt tl ih =>
      simp only [liaBlocks, List.length_append, List.length_map, List.length_range, List.length_cons]
      have hcnt : min (M + 1) (nxt - cur).toNat ≤ M + 1 := min_le_left _ _
      have htail := ih nxt
      nlinarith

theorem buildLiaSamples_length_le (cuts : List Int) (M : Nat) :
    (buildLiaSamples cuts M).length ≤ cuts.length * (M + 1) + M := by
  unfold buildLiaSamples
  have hlen := sortDedup_length_le cuts
  cases hsort : sortDedup cuts with
  | nil => simp
  | cons b₀ rest =>
      rw [hsort] at hlen
      simp only [List.length_append, List.length_map, List.length_range]
      have hb := liaBlocks_length_le M b₀ rest
      simp only [List.length_cons] at hlen
      nlinarith

theorem buildLiaSamples_length_le_unit (cuts : List Int) :
    (buildLiaSamples cuts 1).length ≤ 2 * cuts.length + 1 := by
  have h := buildLiaSamples_length_le cuts 1
  omega

private theorem mem_liaBlocks_head (M : Nat) (hM : 0 < M) (cur : Int) (rest : List Int)
    (hs : (cur :: rest).Pairwise (· < ·)) :
    cur ∈ liaBlocks M cur rest := by
  cases rest with
  | nil =>
      simp only [liaBlocks, List.mem_map, List.mem_range]
      exact ⟨0, by omega, by omega⟩
  | cons nxt tl =>
      have hcn : cur < nxt := (List.pairwise_cons.mp hs).1 nxt (by simp)
      simp only [liaBlocks, List.mem_append, List.mem_map, List.mem_range]
      refine Or.inl ⟨0, ?_, by omega⟩
      omega

private theorem mem_liaBlocks_of_mem {M : Nat} (hM : 0 < M) (cur : Int) {x : Int}
    {rest : List Int} (hs : (cur :: rest).Pairwise (· < ·)) (hx : x ∈ rest) :
    x ∈ liaBlocks M cur rest := by
  induction rest generalizing cur with
  | nil => simp at hx
  | cons nxt tl ih =>
      have ht := (List.pairwise_cons.mp hs).2
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_right _ (mem_liaBlocks_head M hM x tl ht)
      · exact List.mem_append_right _ (ih nxt ht hx)

theorem mem_buildLiaSamples_of_mem {x : Int} {cuts : List Int} {M : Nat} (hM : 0 < M)
    (hx : x ∈ cuts) :
    x ∈ buildLiaSamples cuts M := by
  have hmem : x ∈ sortDedup cuts := mem_sortDedup.mpr hx
  unfold buildLiaSamples
  have hpair := sortDedup_pairwise cuts
  cases hsort : sortDedup cuts with
  | nil => simp [hsort] at hmem
  | cons b₀ rest =>
      rw [hsort] at hmem hpair
      apply List.mem_append_right
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact mem_liaBlocks_head M hM x rest hpair
      · exact mem_liaBlocks_of_mem hM b₀ hpair hrest

private theorem pairwise_map_add (base : Int) (n : Nat) :
    ((List.range n).map (fun k : Nat => base + (k : Int))).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_map, List.mem_range, List.mem_singleton] at ha hb
      rcases ha with ⟨k, hk, rfl⟩
      subst b
      omega

private theorem liaBlocks_ge_cur (M : Nat) (cur : Int) (rest : List Int)
    (hs : (cur :: rest).Pairwise (· < ·)) :
    ∀ y ∈ liaBlocks M cur rest, cur ≤ y := by
  induction rest generalizing cur with
  | nil =>
      intro y hy
      simp only [liaBlocks, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨k, _, rfl⟩
      omega
  | cons nxt tl ih =>
      intro y hy
      have hcn : cur < nxt := (List.pairwise_cons.mp hs).1 nxt (by simp)
      have ht := (List.pairwise_cons.mp hs).2
      simp only [liaBlocks, List.mem_append, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨k, _, rfl⟩ | hy
      · omega
      · exact hcn.le.trans (ih nxt ht y hy)

private theorem liaBlocks_pairwise (M : Nat) (cur : Int) (rest : List Int)
    (hs : (cur :: rest).Pairwise (· < ·)) :
    (liaBlocks M cur rest).Pairwise (· < ·) := by
  induction rest generalizing cur with
  | nil => exact pairwise_map_add cur (M + 1)
  | cons nxt tl ih =>
      have hcn : cur < nxt := (List.pairwise_cons.mp hs).1 nxt (by simp)
      have ht := (List.pairwise_cons.mp hs).2
      rw [liaBlocks, List.pairwise_append]
      refine ⟨pairwise_map_add cur _, ih nxt ht, ?_⟩
      intro a ha b hb
      simp only [List.mem_map, List.mem_range] at ha
      rcases ha with ⟨k, hk, rfl⟩
      have hnxt_le : nxt ≤ b := liaBlocks_ge_cur M nxt tl ht b hb
      omega

theorem buildLiaSamples_strictMono (cuts : List Int) {M : Nat} (_hM : 0 < M) :
    (buildLiaSamples cuts M).Pairwise (· < ·) := by
  unfold buildLiaSamples
  have hpair := sortDedup_pairwise cuts
  cases hsort : sortDedup cuts with
  | nil =>
      have heq : List.map Int.ofNat (List.range M) =
          List.map (fun k : Nat => (0 : Int) + (k : Int)) (List.range M) := by
        apply List.map_congr_left
        intro k _
        simp [Int.ofNat_eq_natCast]
      rw [heq]
      exact pairwise_map_add 0 M
  | cons b₀ rest =>
      rw [hsort] at hpair
      rw [List.pairwise_append]
      refine ⟨pairwise_map_add (b₀ - (M : Int)) M, liaBlocks_pairwise M b₀ rest hpair, ?_⟩
      intro a ha b hb
      simp only [List.mem_map, List.mem_range] at ha
      rcases ha with ⟨k, hk, rfl⟩
      have hb0_le : b₀ ≤ b := liaBlocks_ge_cur M b₀ rest hpair b hb
      omega

private theorem lia_emod_le_self_of_nonneg {a m : Int} (hm : 0 < m) (ha : 0 ≤ a) :
    a % m ≤ a := by
  have hq : 0 ≤ a / m := Int.ediv_nonneg ha (le_of_lt hm)
  have hp : 0 ≤ m * (a / m) := mul_nonneg (le_of_lt hm) hq
  have h := Int.emod_add_mul_ediv a m
  linarith

private theorem lia_sampleAbove_spec (a x m : Int) (hm : 0 < m) (hax : a < x) :
    let y := a + 1 + (x - a - 1) % m;
    a < y ∧ y ≤ x ∧ y ≤ a + m ∧ y % m = x % m := by
  dsimp only
  have hd0 : 0 ≤ x - a - 1 := by omega
  have hr0 : 0 ≤ (x - a - 1) % m := Int.emod_nonneg _ (ne_of_gt hm)
  have hrm : (x - a - 1) % m < m := Int.emod_lt_of_pos _ hm
  have hrle : (x - a - 1) % m ≤ x - a - 1 := lia_emod_le_self_of_nonneg hm hd0
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply (Int.dvd_iff_emod_eq_zero).mp
  refine ⟨-( (x - a - 1) / m ), ?_⟩
  linarith [Int.emod_add_mul_ediv (x - a - 1) m]

private theorem lia_sampleBelow_spec (b x m : Int) (hm : 0 < m) (hxb : x < b) :
    let y := b - 1 - (b - 1 - x) % m;
    y < b ∧ x ≤ y ∧ b - m ≤ y ∧ y % m = x % m := by
  dsimp only
  have hd0 : 0 ≤ b - 1 - x := by omega
  have hr0 : 0 ≤ (b - 1 - x) % m := Int.emod_nonneg _ (ne_of_gt hm)
  have hrm : (b - 1 - x) % m < m := Int.emod_lt_of_pos _ hm
  have hrle : (b - 1 - x) % m ≤ b - 1 - x := lia_emod_le_self_of_nonneg hm hd0
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply (Int.dvd_iff_emod_eq_zero).mp
  refine ⟨(b - 1 - x) / m, ?_⟩
  linarith [Int.emod_add_mul_ediv (b - 1 - x) m]

private theorem liaBlocks_cover (M : Nat) (hM : 0 < M) (cur : Int) (rest : List Int)
    (hs : (cur :: rest).Pairwise (· < ·)) {x : Int} (hcx : cur < x) (hnot : x ∉ rest) :
    ∃ y ∈ liaBlocks M cur rest,
      cur < y ∧ y % (M : Int) = x % (M : Int) ∧ SameIntCutOrder rest x y := by
  induction rest generalizing cur with
  | nil =>
      let y := cur + 1 + (x - cur - 1) % (M : Int)
      have hspec := lia_sampleAbove_spec cur x M (by omega) hcx
      change cur < y ∧ y ≤ x ∧ y ≤ cur + (M : Int) ∧ y % (M : Int) = x % (M : Int) at hspec
      rcases hspec with ⟨hcy, _, hyM, hmod⟩
      refine ⟨y, ?_, hcy, hmod, by simp [SameIntCutOrder]⟩
      simp only [liaBlocks, List.mem_map, List.mem_range]
      refine ⟨(y - cur).toNat, by omega, by omega⟩
  | cons nxt tl ih =>
      have hcn : cur < nxt := (List.pairwise_cons.mp hs).1 nxt (by simp)
      have ht := (List.pairwise_cons.mp hs).2
      have hne_nxt : x ≠ nxt := fun he => hnot (by simp [he])
      have hnot_tl : x ∉ tl := fun hm => hnot (by simp [hm])
      rcases lt_trichotomy x nxt with hxn | hxeq | hnx
      · let y := cur + 1 + (x - cur - 1) % (M : Int)
        have hspec := lia_sampleAbove_spec cur x M (by omega) hcx
        change cur < y ∧ y ≤ x ∧ y ≤ cur + (M : Int) ∧ y % (M : Int) = x % (M : Int) at hspec
        rcases hspec with ⟨hcy, hyx, hyM, hmod⟩
        have hyn : y < nxt := lt_of_le_of_lt hyx hxn
        refine ⟨y, ?_, hcy, hmod, ?_⟩
        · simp only [liaBlocks, List.mem_append, List.mem_map, List.mem_range]
          refine Or.inl ⟨(y - cur).toNat, ?_, by omega⟩
          omega
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · constructor <;> [exact iff_of_true hxn hyn; exact iff_of_false hxn.ne hyn.ne]
          · have hnc : nxt < c := (List.pairwise_cons.mp ht).1 c hc
            have hxc : x < c := hxn.trans hnc
            have hyc : y < c := hyn.trans hnc
            constructor <;> [exact iff_of_true hxc hyc; exact iff_of_false hxc.ne hyc.ne]
      · exact (hne_nxt hxeq).elim
      · obtain ⟨y, hy, hny, hmod, hsame⟩ := ih nxt ht hnx hnot_tl
        refine ⟨y, List.mem_append_right _ hy, hcn.trans hny, hmod, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · constructor <;> [exact iff_of_false (not_lt_of_gt hnx) (not_lt_of_gt hny);
            exact iff_of_false (ne_of_gt hnx) (ne_of_gt hny)]
        · exact hsame c hc

theorem exists_buildLiaSamples_witness (cuts : List Int) {M : Nat} (hM : 0 < M) (x : Int) :
    ∃ y ∈ buildLiaSamples cuts M,
      y % (M : Int) = x % (M : Int) ∧ SameIntCutOrder cuts x y := by
  have hcut_iff : ∀ y : Int, SameIntCutOrder cuts x y ↔ SameIntCutOrder (sortDedup cuts) x y := by
    intro y
    simp only [SameIntCutOrder, mem_sortDedup]
  unfold buildLiaSamples
  have hpair := sortDedup_pairwise cuts
  cases hsort : sortDedup cuts with
  | nil =>
      let y := x % (M : Int)
      have hy0 : 0 ≤ y := Int.emod_nonneg x (by omega)
      have hyM : y < (M : Int) := Int.emod_lt_of_pos x (by omega)
      have hy_eq : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
      refine ⟨y, ?_, Int.emod_emod_of_dvd x dvd_rfl, ?_⟩
      · simp only [List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
        exact ⟨y.toNat, by omega, hy_eq⟩
      · rw [hcut_iff, hsort]
        simp [SameIntCutOrder]
  | cons b₀ rest =>
      rw [hsort] at hpair
      simp only [hcut_iff, hsort]
      by_cases hx_in : x ∈ b₀ :: rest
      · refine ⟨x, List.mem_append_right _ ?_, rfl, by simp [SameIntCutOrder]⟩
        rcases List.mem_cons.mp hx_in with rfl | hrest
        · exact mem_liaBlocks_head M hM x rest hpair
        · exact mem_liaBlocks_of_mem hM b₀ hpair hrest
      · have hx_ne_b0 : x ≠ b₀ := fun he => hx_in (by simp [he])
        have hx_not_rest : x ∉ rest := fun hm => hx_in (by simp [hm])
        rcases lt_trichotomy x b₀ with hxb | hxeq | hbx
        · let y := b₀ - 1 - (b₀ - 1 - x) % (M : Int)
          have hspec := lia_sampleBelow_spec b₀ x M (by omega) hxb
          change y < b₀ ∧ x ≤ y ∧ b₀ - (M : Int) ≤ y ∧ y % (M : Int) = x % (M : Int) at hspec
          rcases hspec with ⟨hyb, _, hyM, hmod⟩
          refine ⟨y, List.mem_append_left _ ?_, hmod, ?_⟩
          · simp only [List.mem_map, List.mem_range]
            refine ⟨(y - (b₀ - (M : Int))).toNat, by omega, by omega⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · constructor <;> [exact iff_of_true hxb hyb; exact iff_of_false hxb.ne hyb.ne]
            · have hbc : b₀ < c := (List.pairwise_cons.mp hpair).1 c hc
              have hxc : x < c := hxb.trans hbc
              have hyc : y < c := hyb.trans hbc
              constructor <;> [exact iff_of_true hxc hyc; exact iff_of_false hxc.ne hyc.ne]
        · exact (hx_ne_b0 hxeq).elim
        · obtain ⟨y, hy, hby, hmod, hsame⟩ := liaBlocks_cover M hM b₀ rest hpair hbx hx_not_rest
          refine ⟨y, List.mem_append_right _ hy, hmod, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · constructor <;> [exact iff_of_false (not_lt_of_gt hbx) (not_lt_of_gt hby);
              exact iff_of_false (ne_of_gt hbx) (ne_of_gt hby)]
          · exact hsame c hc

theorem lia_rqc_complete (p : BoolLIA) :
    ((buildLiaSamples p.cutsOf p.periodOf).any (fun z => p.evalBool z)) = true ↔
      ∃ z : Int, p.eval z := by
  simp only [List.any_eq_true, BoolLIA.evalBool_iff]
  constructor
  · rintro ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hmod, hcut⟩ := exists_buildLiaSamples_witness p.cutsOf p.periodOf_pos x
    exact ⟨y, hy, (p.eval_congr_cell_period hcut hmod).mp hx⟩

/-! ## Discrete 3-Tier Decision Procedure (`tieredLiaDecide1`) -/

structure LiaConjBounds where
  guards : Bool := true
  lowers : List Int := []
  uppers : List Int := []
  excluded : List Int := []

def LiaConjBounds.combine (x y : LiaConjBounds) : LiaConjBounds :=
  { guards := x.guards && y.guards
    lowers := x.lowers ++ y.lowers
    uppers := x.uppers ++ y.uppers
    excluded := x.excluded ++ y.excluded }

def LiaConjBounds.holds (b : LiaConjBounds) (z : Int) : Prop :=
  b.guards = true ∧ satisfiesLiaConj b.lowers b.uppers b.excluded z

def liaBoundOf : LiaSplitBound → LiaConjBounds
  | .guard g => { guards := g }
  | .lower l => { lowers := [l] }
  | .upper u => { uppers := [u] }
  | .exact c => { lowers := [c], uppers := [c] }
  | .neq c => { excluded := [c] }

theorem liaBoundOf_holds_iff (b : LiaSplitBound) (z : Int) :
    (liaBoundOf b).holds z ↔ b.holds z := by
  cases b <;> simp [liaBoundOf, LiaConjBounds.holds, satisfiesLiaConj, LiaSplitBound.holds]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

theorem LiaConjBounds.combine_holds (a b : LiaConjBounds) (z : Int) :
    (a.combine b).holds z ↔ a.holds z ∧ b.holds z := by
  simp only [LiaConjBounds.combine, LiaConjBounds.holds, satisfiesLiaConj, Bool.and_eq_true,
    List.mem_append, or_imp, forall_and]
  tauto

def flattenLiaConj : BoolLIA → Option LiaConjBounds
  | .guard b => some { guards := b }
  | .cmp a => some (liaBoundOf (liaSignSplit a.A a.B a.op))
  | .congr c =>
      if c.A = 0 then
        some { guards := decide (c.B % (c.modulus : Int) = c.rem % (c.modulus : Int)) }
      else
        none
  | .conj p q => do
      let bp ← flattenLiaConj p
      let bq ← flattenLiaConj q
      pure (bp.combine bq)
  | .neg _ | .disj _ _ => none

theorem flattenLiaConj_holds (p : BoolLIA) (z : Int) {b : LiaConjBounds}
    (h : flattenLiaConj p = some b) :
    b.holds z ↔ p.eval z := by
  induction p generalizing b with
  | guard g =>
      simp only [flattenLiaConj, Option.some.injEq] at h
      subst b
      simp [LiaConjBounds.holds, satisfiesLiaConj, BoolLIA.eval]
  | cmp a =>
      simp only [flattenLiaConj, Option.some.injEq] at h
      subst b
      exact (liaBoundOf_holds_iff _ z).trans (liaSignSplit_sound a.A a.B a.op z)
  | congr c =>
      by_cases h0 : c.A = 0
      · simp only [flattenLiaConj, h0, ↓reduceIte, Option.some.injEq] at h
        subst b
        simp [LiaConjBounds.holds, satisfiesLiaConj, BoolLIA.eval, CongrIntAtom1D.eval, h0]
      · simp [flattenLiaConj, h0] at h
  | neg _ => simp [flattenLiaConj] at h
  | disj _ _ => simp [flattenLiaConj] at h
  | conj p q ihp ihq =>
      simp only [flattenLiaConj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨bp, hp, bq, hq, rfl⟩ := h
      rw [LiaConjBounds.combine_holds, ihp hp, ihq hq]
      rfl

def tieredLiaDecide1 (p : BoolLIA) : Bool :=
  match flattenLiaConj p with
  | some b => liaHellyDecide b.guards b.lowers b.uppers b.excluded
  | none => (buildLiaSamples p.cutsOf p.periodOf).any (fun z => p.evalBool z)

theorem tieredLiaDecide1_sound (p : BoolLIA) :
    tieredLiaDecide1 p = true ↔ ∃ z : Int, p.eval z := by
  cases h : flattenLiaConj p with
  | none =>
      simpa only [tieredLiaDecide1, h] using lia_rqc_complete p
  | some b =>
      rw [tieredLiaDecide1, h, liaHellyDecide_iff_exists]
      simp only [← flattenLiaConj_holds p _ h, LiaConjBounds.holds, ← exists_and_left]

end CRV
