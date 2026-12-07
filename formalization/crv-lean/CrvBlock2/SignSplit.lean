module

public import CrvBase

@[expose] public section

namespace CRV

/-! Comparison operators used by linear atoms. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

namespace CmpOp

def eval {α : Type*} [LT α] [LE α]
    (op : CmpOp) (x y : α) : Prop :=
  match op with
  | .eq => x = y
  | .ne => x ≠ y
  | .lt => x < y
  | .le => x ≤ y
  | .gt => y < x
  | .ge => y ≤ x

def rev : CmpOp → CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

@[simp] theorem rev_rev (op : CmpOp) : op.rev.rev = op := by
  cases op <;> rfl

@[simp] theorem eval_rev {α : Type*} [LT α] [LE α]
    (op : CmpOp) (x y : α) :
    (op.rev).eval x y ↔ op.eval y x := by
  cases op
  · exact eq_comm
  · exact ne_comm
  all_goals rfl

def neg : CmpOp → CmpOp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

@[simp] theorem neg_neg (op : CmpOp) : op.neg.neg = op := by
  cases op <;> rfl

@[simp] theorem eval_neg {α : Type*} [LinearOrder α]
    (op : CmpOp) (x y : α) :
    (op.neg).eval x y ↔ ¬ op.eval x y := by
  cases op <;> simp [neg, eval, not_lt, not_le]

instance {α : Type*} [LT α] [LE α] [DecidableEq α]
    [DecidableRel (α := α) (· < ·)] [DecidableRel (α := α) (· ≤ ·)]
    (op : CmpOp) (x y : α) : Decidable (op.eval x y) := by
  cases op <;> unfold eval <;> infer_instance

end CmpOp

abbrev ParamLinearAtom (K : Type*) := K × K × CmpOp

/-- Normalize the comparison by dividing by the coefficient, reversing the
comparison in the negative case. A zero coefficient gives a constant guard. -/
def signSplitEval {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : K) (op : CmpOp) (z : K) : Prop :=
  if 0 < A then op.eval z (B / A)
  else if A = 0 then op.eval 0 B
  else (op.rev).eval z (B / A)

theorem signSplit_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : K) (op : CmpOp) (z : K) :
    signSplitEval A B op z ↔ op.eval (A * z) B := by
  by_cases hz : A = 0
  · simp [signSplitEval, hz]
  have he : z = B / A ↔ A * z = B := by rw [eq_div_iff hz, mul_comm z A]
  rcases lt_or_gt_of_ne hz with hn | hp
  · cases op <;> simp [signSplitEval, hn.not_gt, hz, CmpOp.eval, CmpOp.rev, he,
      div_lt_iff_of_neg' hn, div_le_iff_of_neg' hn, lt_div_iff_of_neg' hn, le_div_iff_of_neg' hn]
  · cases op <;> simp [signSplitEval, hp, CmpOp.eval, he,
      lt_div_iff₀' hp, le_div_iff₀' hp, div_lt_iff₀' hp, div_le_iff₀' hp]

/-! A computable result of solving a rational linear atom for `z`. -/
inductive SignSplitBound where
  | guard (value : Bool)
  | bound (op : CmpOp) (threshold : ℚ)
  deriving DecidableEq, Repr

def SignSplitBound.holds (r : SignSplitBound) (z : ℝ) : Prop :=
  match r with
  | .guard b => b = true
  | .bound op q => op.eval z (q : ℝ)

def signSplitBoundQ (A B : ℚ) (op : CmpOp) : SignSplitBound :=
  if A = 0 then
    .guard (decide (op.eval (0 : ℚ) B))
  else
    .bound (if 0 < A then op else op.rev) (B / A)

theorem signSplitBoundQ_sound (A B : ℚ) (op : CmpOp) (z : ℝ) :
    (signSplitBoundQ A B op).holds z ↔
      op.eval ((A : ℝ) * z) (B : ℝ) := by
  rw [← signSplit_sound]
  have hz : (A : ℝ) = 0 ↔ A = 0 := by norm_cast
  have hp : (0 : ℝ) < A ↔ 0 < A := by norm_cast
  by_cases h : A = 0
  · subst A
    have hb : (0 : ℝ) = (B : ℝ) ↔ (0 : ℚ) = B := by
      simpa only [Rat.cast_zero] using (Rat.cast_inj (α := ℝ) (p := 0) (q := B))
    cases op <;> simp [signSplitBoundQ, SignSplitBound.holds, signSplitEval, CmpOp.eval, hb]
  · by_cases hpos : 0 < A <;>
      simp [signSplitBoundQ, SignSplitBound.holds, signSplitEval, hz, hp, h, hpos, Rat.cast_div]

end CRV
