module

public import CrvBlock2.SignSplit

@[expose] public section

namespace CRV

/-! # Efficient Tier-1 Integer Sign-Split via Euclidean Floor/Ceiling Cuts

Normalizes any 1D integer linear comparison `A * z ⋈ B` with non-zero coefficient `A`
into a canonical unit constraint on `z` (`z = c`, `z ≠ c`, `z ≤ u`, `l ≤ z`, or constant `guard`)
using strictly positive divisors so `Int.ediv` and `Int.emod` never introduce fractional LCMs.
-/

def floorDivPos (b d : Int) : Int := b / d

def ceilDivPos (b d : Int) : Int := -((-b) / d)

theorem mul_le_iff_le_floorDivPos {d b z : Int} (hd : 0 < d) :
    d * z ≤ b ↔ z ≤ floorDivPos b d := by
  unfold floorDivPos
  rw [mul_comm d z]
  exact (Int.le_ediv_iff_mul_le hd).symm

theorem le_mul_iff_ceilDivPos_le {d b z : Int} (hd : 0 < d) :
    b ≤ d * z ↔ ceilDivPos b d ≤ z := by
  unfold ceilDivPos
  have h1 : b ≤ d * z ↔ d * (-z) ≤ -b := by
    constructor <;> intro h <;> nlinarith
  rw [h1, mul_le_iff_le_floorDivPos hd]
  unfold floorDivPos
  omega

theorem mul_lt_iff_le_floorDivPos_sub_one {d b z : Int} (hd : 0 < d) :
    d * z < b ↔ z ≤ floorDivPos (b - 1) d := by
  have h1 : d * z < b ↔ d * z ≤ b - 1 := by omega
  exact h1.trans (mul_le_iff_le_floorDivPos hd)

theorem lt_mul_iff_ceilDivPos_add_one_le {d b z : Int} (hd : 0 < d) :
    b < d * z ↔ ceilDivPos (b + 1) d ≤ z := by
  have h1 : b < d * z ↔ b + 1 ≤ d * z := by omega
  exact h1.trans (le_mul_iff_ceilDivPos_le hd)

theorem mul_eq_iff_divisible_pos {d s z : Int} (hd : 0 < d) :
    d * z = s ↔ s % d = 0 ∧ z = s / d := by
  constructor
  · intro h
    subst s
    refine ⟨Int.mul_emod_right d z, ?_⟩
    rw [Int.mul_ediv_cancel_left z hd.ne']
  · rintro ⟨hrem, rfl⟩
    have hdiv := Int.emod_add_mul_ediv s d
    rw [hrem, zero_add] at hdiv
    exact hdiv

theorem mul_ne_iff_divisible_pos {d s z : Int} (hd : 0 < d) :
    d * z ≠ s ↔ (if s % d == 0 then z ≠ s / d else True) := by
  by_cases h : s % d = 0
  · simp [h, mul_eq_iff_divisible_pos hd]
  · simp [h, mul_eq_iff_divisible_pos hd]

inductive LiaSplitBound where
  | guard (value : Bool)
  | lower (l : Int)
  | upper (u : Int)
  | exact (c : Int)
  | neq (c : Int)
  deriving DecidableEq, Repr

namespace LiaSplitBound

def holds : LiaSplitBound → Int → Prop
  | .guard b, _ => b = true
  | .lower l, z => l ≤ z
  | .upper u, z => z ≤ u
  | .exact c, z => z = c
  | .neq c, z => z ≠ c

def holdsBool : LiaSplitBound → Int → Bool
  | .guard b, _ => b
  | .lower l, z => decide (l ≤ z)
  | .upper u, z => decide (z ≤ u)
  | .exact c, z => decide (z = c)
  | .neq c, z => decide (z ≠ c)

theorem holdsBool_iff (b : LiaSplitBound) (z : Int) :
    b.holdsBool z = true ↔ b.holds z := by
  cases b <;> simp [holdsBool, holds]

def cutOf : LiaSplitBound → Option Int
  | .guard _ => none
  | .lower l => some l
  | .upper u => some u
  | .exact c => some c
  | .neq c => some c

end LiaSplitBound

def liaSignSplitPos (d s : Int) (op : CmpOp) : LiaSplitBound :=
  match op with
  | .eq => if s % d == 0 then .exact (s / d) else .guard false
  | .ne => if s % d == 0 then .neq (s / d) else .guard true
  | .le => .upper (floorDivPos s d)
  | .lt => .upper (floorDivPos (s - 1) d)
  | .ge => .lower (ceilDivPos s d)
  | .gt => .lower (ceilDivPos (s + 1) d)

theorem liaSignSplitPos_sound {d : Int} (hd : 0 < d) (s : Int) (op : CmpOp) (z : Int) :
    (liaSignSplitPos d s op).holds z ↔ op.eval (d * z) s := by
  cases op with
  | eq =>
      by_cases hrem : s % d = 0
      · simp [liaSignSplitPos, hrem, LiaSplitBound.holds, CmpOp.eval, mul_eq_iff_divisible_pos hd]
      · simp [liaSignSplitPos, hrem, LiaSplitBound.holds, CmpOp.eval, mul_eq_iff_divisible_pos hd]
  | ne =>
      by_cases hrem : s % d = 0
      · simp [liaSignSplitPos, hrem, LiaSplitBound.holds, CmpOp.eval, mul_eq_iff_divisible_pos hd]
      · simp [liaSignSplitPos, hrem, LiaSplitBound.holds, CmpOp.eval, mul_eq_iff_divisible_pos hd]
  | le =>
      simp only [liaSignSplitPos, LiaSplitBound.holds, CmpOp.eval]
      exact (mul_le_iff_le_floorDivPos hd).symm
  | lt =>
      simp only [liaSignSplitPos, LiaSplitBound.holds, CmpOp.eval]
      exact (mul_lt_iff_le_floorDivPos_sub_one hd).symm
  | ge =>
      simp only [liaSignSplitPos, LiaSplitBound.holds, CmpOp.eval]
      exact (le_mul_iff_ceilDivPos_le hd).symm
  | gt =>
      simp only [liaSignSplitPos, LiaSplitBound.holds, CmpOp.eval]
      exact (lt_mul_iff_ceilDivPos_add_one_le hd).symm

def liaSignSplit (A B : Int) (op : CmpOp) : LiaSplitBound :=
  if A = 0 then
    .guard (decide (op.eval (0 : Int) B))
  else if 0 < A then
    liaSignSplitPos A B op
  else
    liaSignSplitPos (-A) (-B) op.rev

private theorem cmp_neg_flip (A B z : Int) (op : CmpOp) :
    op.rev.eval ((-A) * z) (-B) ↔ op.eval (A * z) B := by
  cases op <;> simp [CmpOp.eval, CmpOp.rev]

theorem liaSignSplit_sound (A B : Int) (op : CmpOp) (z : Int) :
    (liaSignSplit A B op).holds z ↔ op.eval (A * z) B := by
  by_cases h0 : A = 0
  · subst A
    simp [liaSignSplit, LiaSplitBound.holds]
  · by_cases hp : 0 < A
    · simp only [liaSignSplit, h0, ↓reduceIte, hp]
      exact liaSignSplitPos_sound hp B op z
    · have hn : 0 < -A := by omega
      simp only [liaSignSplit, h0, ↓reduceIte, hp]
      exact (liaSignSplitPos_sound hn (-B) op.rev z).trans (cmp_neg_flip A B z op)

end CRV
