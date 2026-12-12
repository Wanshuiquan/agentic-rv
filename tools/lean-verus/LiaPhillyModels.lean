module

public import CrvBlock5.RqcLIA
import all CrvBlock5.RqcLIA

@[expose] public section

/-! Integer lemmas for the affine normalization and periodic sampling model.
The two reconstruction lemmas specialize the mathematical scaling rules to the
unsigned magnitude and explicit sign selection used by the Rust interface. -/

namespace LeanVerus.LiaPhilly

open CRV

def scaled_cmp_flip_spec (coeff_neg : Bool) (op : CmpOp) : CmpOp :=
  if coeff_neg then op.rev else op

def positive_common_multiple (value a b : Int) : Prop :=
  value > 0 ∧ value % a = 0 ∧ value % b = 0

def period_within_budget (period cap : Int) : Prop :=
  0 < period ∧ period ≤ cap

def least_multiple (a b value : Int) : Prop :=
  a > 0 ∧ b > 0 ∧ positive_common_multiple value a b ∧
    ∀ k : Int, positive_common_multiple k a b → value ≤ k

def no_representable_multiple (a b cap : Int) : Prop :=
  a ≤ 0 ∨ b ≤ 0 ∨ ¬ ∃ k : Int, k ≤ cap ∧ positive_common_multiple k a b

theorem least_multiple_unique {a b x y : Int} (hx : least_multiple a b x)
    (hy : least_multiple a b y) : x = y :=
  le_antisymm (hx.2.2.2 y hy.2.2.1) (hy.2.2.2 x hx.2.2.1)

theorem no_representable_multiple_iff {a b cap : Int} (ha : a > 0) (hb : b > 0) :
    no_representable_multiple a b cap ↔ ¬ ∃ k : Int, k ≤ cap ∧ a ∣ k ∧ b ∣ k ∧ k > 0 := by
  simp only [no_representable_multiple, not_le_of_gt ha, not_le_of_gt hb, false_or,
    positive_common_multiple, Int.dvd_iff_emod_eq_zero]
  constructor
  · intro hn ⟨k, hk, h1, h2, h3⟩
    exact hn ⟨k, hk, h3, h1, h2⟩
  · intro hn ⟨k, hk, h1, h2, h3⟩
    exact hn ⟨k, hk, h2, h3, h1⟩

theorem lemma_scaled_cmp_pos (op : CmpOp) (q x : Int) (hq : q > 0) :
    op.eval (q * x) 0 ↔ op.eval x 0 :=
  lia_cmp_zero_scale_pos op hq

theorem lemma_scaled_cmp_neg (op : CmpOp) (q x : Int) (hq : q > 0) :
    (scaled_cmp_flip_spec true op).eval ((-q) * x) 0 ↔ op.eval x 0 := by
  simpa [scaled_cmp_flip_spec] using
    (lia_cmp_zero_scale_neg op (X := x) hq)

theorem lemma_scaled_cmp_unit_reconstruct (op : CmpOp) (c scale q z g : Int)
    (_hc : c ≠ 0) (hq : q > 0) (hs : scale = q * (if c < 0 then -c else c)) :
    (scaled_cmp_flip_spec (decide (c < 0)) op).eval
        (scale * z + (if c < 0 then -q else q) * g) 0 ↔
      op.eval (c * z + g) 0 := by
  by_cases hn : c < 0
  · have hscale : scale = q * (-c) := by simpa [hn] using hs
    have hexpr : scale * z + (-q) * g = (-q) * (c * z + g) := by rw [hscale]; ring
    simp only [hn, decide_true, reduceIte, hexpr]
    exact lemma_scaled_cmp_neg op q (c * z + g) hq
  · have hscale : scale = q * c := by simpa [hn] using hs
    have hexpr : scale * z + q * g = q * (c * z + g) := by rw [hscale]; ring
    simp only [hn, decide_false, reduceIte, hexpr, scaled_cmp_flip_spec, Bool.false_eq_true]
    exact lemma_scaled_cmp_pos op q (c * z + g) hq

theorem lemma_scaled_congr_unit_reconstruct (c scale q z g r modulus : Int)
    (_hc : c ≠ 0) (hq : q > 0) (_hm : modulus > 0)
    (hs : scale = q * (if c < 0 then -c else c)) :
    (scale * z + (if c < 0 then -q else q) * g) % (q * modulus) =
      ((if c < 0 then -q else q) * r) % (q * modulus) ↔
        (c * z + g) % modulus = r % modulus := by
  let factor := if c < 0 then -q else q
  have he : scale * z + factor * g - factor * r = factor * (c * z + g - r) := by
    by_cases hn : c < 0 <;> simp only [factor, hn, reduceIte] at hs ⊢ <;> rw [hs] <;> ring
  change (scale * z + factor * g) % (q * modulus) = (factor * r) % (q * modulus) ↔ _
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, he]
  by_cases hn : c < 0
  · simp only [factor, hn, reduceIte, neg_mul, dvd_neg]
    exact mul_dvd_mul_iff_left hq.ne'
  · simp only [factor, hn, reduceIte]
    exact mul_dvd_mul_iff_left hq.ne'

theorem lemma_period_multiple_mod_invariant (x y modulus period multiple : Int)
    (_hm : modulus > 0) (_hn : multiple > 0) (hp : period = modulus * multiple)
    (h : x % period = y % period) : x % modulus = y % modulus := by
  have hd : modulus ∣ period := ⟨multiple, hp⟩
  rw [← Int.emod_emod_of_dvd x hd, ← Int.emod_emod_of_dvd y hd, h]

theorem lemma_unit_cut_order_invariant (op : CmpOp) (x y g : Int)
    (hlt : (x < -g) ↔ (y < -g)) (heq : (x = -g) ↔ (y = -g)) :
    op.eval (x + g) 0 ↔ op.eval (y + g) 0 :=
  lia_cmp_cut_congr op ⟨hlt, heq⟩

end LeanVerus.LiaPhilly
