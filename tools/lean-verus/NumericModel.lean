import Mathlib

/-! Integer-pair rational models for the Verus ghost view used by `crv-core`.
A valid pair has a positive denominator. The model accepts non-reduced pairs
and uses equality of rational values where production code can normalize. -/

namespace LeanVerus.Numeric

abbrev Pair := Int × Int

def rat_wf (r : Pair) : Prop := r.2 > 0
def rat_eq (a b : Pair) : Prop := a.1 * b.2 = b.1 * a.2
def rat_lt (a b : Pair) : Prop := a.1 * b.2 < b.1 * a.2
def rat_le (a b : Pair) : Prop := a.1 * b.2 ≤ b.1 * a.2
instance (a : Pair) : Decidable (rat_wf a) := by unfold rat_wf; infer_instance
instance (a b : Pair) : Decidable (rat_eq a b) := by unfold rat_eq; infer_instance
instance (a b : Pair) : Decidable (rat_lt a b) := by unfold rat_lt; infer_instance
instance (a b : Pair) : Decidable (rat_le a b) := by unfold rat_le; infer_instance

def rat_add (a b : Pair) : Pair := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def rat_sub (a b : Pair) : Pair := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)
def rat_mul (a b : Pair) : Pair := (a.1 * b.1, a.2 * b.2)
def rat_neg (a : Pair) : Pair := (-a.1, a.2)
def rat_mid (a b : Pair) : Pair := (a.1 * b.2 + b.1 * a.2, 2 * a.2 * b.2)
def rat_zero : Pair := (0, 1)

/-- Interpret a pair in Lean's rational field. All representation theorems
below use a positive denominator, even though division is total in Lean. -/
def value (r : Pair) : ℚ := (r.1 : ℚ) / (r.2 : ℚ)

def ofRat (r : ℚ) : Pair := (r.num, r.den)

theorem wf_ofRat (r : ℚ) : rat_wf (ofRat r) := by
  change (0 : Int) < (r.den : Int)
  exact_mod_cast r.den_pos

theorem value_ofRat (r : ℚ) : value (ofRat r) = r := by
  simpa [value, ofRat] using r.num_div_den

private theorem cast_den_pos {r : Pair} (hr : rat_wf r) : 0 < (r.2 : ℚ) := by
  exact_mod_cast hr

theorem rat_eq_iff {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    rat_eq a b ↔ value a = value b := by
  unfold rat_eq value
  rw [div_eq_div_iff (cast_den_pos ha).ne' (cast_den_pos hb).ne']
  norm_cast

theorem rat_lt_iff {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    rat_lt a b ↔ value a < value b := by
  unfold rat_lt value
  rw [div_lt_div_iff₀ (cast_den_pos ha) (cast_den_pos hb)]
  norm_cast

theorem rat_le_iff {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    rat_le a b ↔ value a ≤ value b := by
  unfold rat_le value
  rw [div_le_div_iff₀ (cast_den_pos ha) (cast_den_pos hb)]
  norm_cast

theorem wf_add {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    rat_wf (rat_add a b) := mul_pos ha hb

theorem wf_sub {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    rat_wf (rat_sub a b) := mul_pos ha hb

theorem wf_mul {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    rat_wf (rat_mul a b) := mul_pos ha hb

theorem wf_neg {a : Pair} (ha : rat_wf a) :
    rat_wf (rat_neg a) := ha

theorem wf_mid {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    rat_wf (rat_mid a b) := mul_pos (mul_pos (by decide : (0 : Int) < 2) ha) hb

theorem wf_zero : rat_wf rat_zero := by norm_num [rat_wf, rat_zero]

theorem value_add {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    value (rat_add a b) = value a + value b := by
  simp only [value, rat_add, Int.cast_add, Int.cast_mul]
  field_simp [ne_of_gt (cast_den_pos ha), ne_of_gt (cast_den_pos hb)]

theorem value_sub {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    value (rat_sub a b) = value a - value b := by
  simp only [value, rat_sub, Int.cast_sub, Int.cast_mul]
  field_simp [ne_of_gt (cast_den_pos ha), ne_of_gt (cast_den_pos hb)]

theorem value_mul (a b : Pair) :
    value (rat_mul a b) = value a * value b := by
  simp only [value, rat_mul, Int.cast_mul, div_mul_div_comm]

theorem value_neg (a : Pair) :
    value (rat_neg a) = -value a := by
  simp only [value, rat_neg, Int.cast_neg, neg_div]

theorem value_mid {a b : Pair} (ha : rat_wf a) (hb : rat_wf b) :
    value (rat_mid a b) = (value a + value b) / 2 := by
  simp only [value, rat_mid, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  field_simp [ne_of_gt (cast_den_pos ha), ne_of_gt (cast_den_pos hb)]

theorem value_zero : value rat_zero = 0 := by norm_num [value, rat_zero]

theorem lemma_rat_order_total (a b : Pair) (ha : rat_wf a) (hb : rat_wf b) :
    (rat_lt a b ∨ rat_eq a b ∨ rat_lt b a) ∧ (rat_le a b ↔ (rat_lt a b ∨ rat_eq a b)) := by
  simp only [rat_lt_iff ha hb, rat_lt_iff hb ha, rat_eq_iff ha hb, rat_le_iff ha hb]
  exact ⟨lt_trichotomy _ _, le_iff_lt_or_eq⟩

theorem lemma_rat_eq_trans (a b c : Pair) (ha : rat_wf a) (hb : rat_wf b) (hc : rat_wf c)
    (hab : rat_eq a b) (hbc : rat_eq b c) : rat_eq a c := by
  exact (rat_eq_iff ha hc).mpr (((rat_eq_iff ha hb).mp hab).trans ((rat_eq_iff hb hc).mp hbc))

theorem lemma_rat_lt_trans (a b c : Pair) (ha : rat_wf a) (hb : rat_wf b) (hc : rat_wf c)
    (hab : rat_lt a b) (hbc : rat_lt b c) : rat_lt a c := by
  exact (rat_lt_iff ha hc).mpr (lt_trans ((rat_lt_iff ha hb).mp hab) ((rat_lt_iff hb hc).mp hbc))

theorem lemma_rat_lt_le_trans (a b c : Pair) (ha : rat_wf a) (hb : rat_wf b) (hc : rat_wf c)
    (hab : rat_lt a b) (hbc : rat_le b c) : rat_lt a c := by
  exact (rat_lt_iff ha hc).mpr (lt_of_lt_of_le ((rat_lt_iff ha hb).mp hab) ((rat_le_iff hb hc).mp hbc))

theorem lemma_rat_le_lt_trans (a b c : Pair) (ha : rat_wf a) (hb : rat_wf b) (hc : rat_wf c)
    (hab : rat_le a b) (hbc : rat_lt b c) : rat_lt a c := by
  exact (rat_lt_iff ha hc).mpr (lt_of_le_of_lt ((rat_le_iff ha hb).mp hab) ((rat_lt_iff hb hc).mp hbc))

theorem lemma_rat_le_trans (a b c : Pair) (ha : rat_wf a) (hb : rat_wf b) (hc : rat_wf c)
    (hab : rat_le a b) (hbc : rat_le b c) : rat_le a c := by
  exact (rat_le_iff ha hc).mpr (le_trans ((rat_le_iff ha hb).mp hab) ((rat_le_iff hb hc).mp hbc))

theorem lemma_rat_mul_congr (a1 a2 b1 b2 : Pair)
    (ha1 : rat_wf a1) (ha2 : rat_wf a2) (hb1 : rat_wf b1) (hb2 : rat_wf b2)
    (ea : rat_eq a1 a2) (eb : rat_eq b1 b2) : rat_eq (rat_mul a1 b1) (rat_mul a2 b2) := by
  rw [rat_eq_iff (wf_mul ha1 hb1) (wf_mul ha2 hb2), value_mul, value_mul,
      (rat_eq_iff ha1 ha2).mp ea, (rat_eq_iff hb1 hb2).mp eb]

theorem lemma_rat_add_congr (a1 a2 b1 b2 : Pair)
    (ha1 : rat_wf a1) (ha2 : rat_wf a2) (hb1 : rat_wf b1) (hb2 : rat_wf b2)
    (ea : rat_eq a1 a2) (eb : rat_eq b1 b2) : rat_eq (rat_add a1 b1) (rat_add a2 b2) := by
  rw [rat_eq_iff (wf_add ha1 hb1) (wf_add ha2 hb2), value_add ha1 hb1, value_add ha2 hb2,
      (rat_eq_iff ha1 ha2).mp ea, (rat_eq_iff hb1 hb2).mp eb]

theorem lemma_rat_mid_eq (a b : Pair) (ha : rat_wf a) (hb : rat_wf b) :
    rat_eq (rat_add a (rat_mul (rat_sub b a) (1, 2))) (rat_mid a b) := by
  have hh : rat_wf (1, 2) := by norm_num [rat_wf]
  rw [rat_eq_iff (wf_add ha (wf_mul (wf_sub hb ha) hh)) (wf_mid ha hb),
      value_add ha (wf_mul (wf_sub hb ha) hh), value_mul, value_sub hb ha, value_mid ha hb]
  norm_num [value]
  ring

theorem lemma_rat_sub_one_lt (r sub_val : Pair)
    (hr : rat_wf r) (hs : rat_wf sub_val) (he : rat_eq sub_val (rat_sub r (1, 1))) :
    rat_lt sub_val r := by
  have ho : rat_wf (1, 1) := by norm_num [rat_wf]
  rw [rat_lt_iff hs hr, (rat_eq_iff hs (wf_sub hr ho)).mp he, value_sub hr ho]
  norm_num [value]

theorem lemma_rat_lt_add_one (r add_val : Pair)
    (hr : rat_wf r) (ha : rat_wf add_val) (he : rat_eq add_val (rat_add r (1, 1))) :
    rat_lt r add_val := by
  have ho : rat_wf (1, 1) := by norm_num [rat_wf]
  rw [rat_lt_iff hr ha, (rat_eq_iff ha (wf_add hr ho)).mp he, value_add hr ho]
  norm_num [value]

theorem lemma_rat_mid_between (a b m : Pair)
    (ha : rat_wf a) (hb : rat_wf b) (hm : rat_wf m)
    (hab : rat_lt a b) (he : rat_eq m (rat_mid a b)) : rat_lt a m ∧ rat_lt m b := by
  have hab' := (rat_lt_iff ha hb).mp hab
  rw [rat_lt_iff ha hm, rat_lt_iff hm hb, (rat_eq_iff hm (wf_mid ha hb)).mp he, value_mid ha hb]
  constructor <;> linarith


def rat_is_zero (a : Pair) : Prop := rat_eq a rat_zero
def rat_is_positive (a : Pair) : Prop := rat_lt rat_zero a
def rat_one : Pair := (1, 1)
def rat_of_int (n : Int) : Pair := (n, 1)

theorem value_one : value rat_one = 1 := by norm_num [value, rat_one]
theorem value_of_int (n : Int) : value (rat_of_int n) = n := by simp [value, rat_of_int]

def int_zero : Int := 0
def int_one : Int := 1
def int_of_int (v : Int) : Int := v
def int_is_zero (a : Int) : Prop := a = 0
def int_is_positive (a : Int) : Prop := a > 0
def int_is_negative (a : Int) : Prop := a < 0
def int_neg (a : Int) : Int := -a
def int_abs (a : Int) : Int := if a ≥ 0 then a else -a
def int_add (a b : Int) : Int := a + b
def int_sub (a b : Int) : Int := a - b
def int_mul (a b : Int) : Int := a * b
def int_lt (a b : Int) : Prop := a < b
def int_le (a b : Int) : Prop := a ≤ b
def int_eq (a b : Int) : Prop := a = b

theorem int_abs_eq_natAbs (a : Int) : int_abs a = (a.natAbs : Int) := by
  by_cases ha : a ≥ 0
  · simp [int_abs, ha, Int.natAbs_of_nonneg ha]
  · have han : a ≤ 0 := le_of_lt (lt_of_not_ge ha)
    simp [int_abs, ha, Int.ofNat_natAbs_of_nonpos han]

def rat_div_exists (b : Pair) : Prop := ¬rat_eq b rat_zero
def rat_div_ok (a b q : Pair) : Prop :=
  q.1 * b.1 * a.2 = a.1 * b.2 * q.2

theorem rat_div_exists_iff {b : Pair} (hb : rat_wf b) :
    rat_div_exists b ↔ value b ≠ 0 := by
  simp only [rat_div_exists, rat_eq_iff hb wf_zero, value_zero, ne_eq]

theorem rat_div_ok_iff {a b q : Pair} (ha : rat_wf a) (hb : rat_wf b) (hq : rat_wf q)
    (hnz : rat_div_exists b) : rat_div_ok a b q ↔ value a / value b = value q := by
  rw [div_eq_iff ((rat_div_exists_iff hb).mp hnz)]
  have he := (rat_eq_iff ha (wf_mul hq hb) :
    rat_eq a (rat_mul q b) ↔ _)
  rw [value_mul] at he
  rw [← he]
  unfold rat_div_ok rat_eq rat_mul
  change q.1 * b.1 * a.2 = a.1 * b.2 * q.2 ↔ a.1 * (q.2 * b.2) = q.1 * b.1 * a.2
  rw [mul_comm q.2, ← mul_assoc, eq_comm]

def int_euclid_wf (d : Int) : Prop := d > 0
def int_euclid_ok (a d q r : Int) : Prop :=
  d * q + r = a ∧ (0 ≤ r ∧ r < d) ∧ q = a / d ∧ r = a % d

theorem int_euclid_ok_iff {a d q r : Int} (hd : int_euclid_wf d) :
    int_euclid_ok a d q r ↔ q = a / d ∧ r = a % d := by
  constructor
  · exact fun h => h.2.2
  · rintro ⟨rfl, rfl⟩
    exact ⟨Int.mul_ediv_add_emod a d,
      ⟨Int.emod_nonneg a (ne_of_gt hd), Int.emod_lt_of_pos a hd⟩, rfl, rfl⟩

def rat_new_nonzero (den : Int) : Prop := den ≠ 0
def rat_new_positive (den : Int) : Prop := den > 0
def rat_new_negative (den : Int) : Prop := den < 0
def rat_new_pos_ok (num den : Int) (r : Pair) : Prop := rat_eq r (num, den)
def rat_new_neg_ok (num den : Int) (r : Pair) : Prop := rat_eq r (-num, -den)

theorem rat_new_pos_iff {num den : Int} {r : Pair}
    (hd : rat_new_positive den) (hr : rat_wf r) : rat_new_pos_ok num den r ↔ value r = (num : ℚ) / den :=
  rat_eq_iff hr (show rat_wf (num, den) from hd)

theorem rat_new_neg_iff {num den : Int} {r : Pair}
    (hd : rat_new_negative den) (hr : rat_wf r) : rat_new_neg_ok num den r ↔ value r = (num : ℚ) / den := by
  have hn : rat_wf (-num, -den) := neg_pos.mpr hd
  rw [rat_new_neg_ok, rat_eq_iff hr hn]
  simp only [value, Int.cast_neg, neg_div_neg_eq]

def int_usize_accept (a n : Int) : Prop := a = n
def int_usize_reject (a max : Int) : Prop := a < 0 ∨ a > max

theorem int_usize_reject_iff (a max : Int) :
    int_usize_reject a max ↔ ¬ (∃ n : Nat, int_usize_accept a (n : Int) ∧ (n : Int) ≤ max) := by
  constructor
  · intro hn ⟨n, he, hc⟩
    unfold int_usize_accept at he
    rcases hn with h | h <;> omega
  · intro hn
    by_contra hc
    unfold int_usize_reject at hc
    push Not at hc
    obtain ⟨h0, hm⟩ := hc
    exact hn ⟨a.toNat, (Int.toNat_of_nonneg h0).symm, by rwa [Int.toNat_of_nonneg h0]⟩

end LeanVerus.Numeric
