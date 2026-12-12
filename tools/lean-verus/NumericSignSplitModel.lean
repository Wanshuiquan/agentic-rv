import CrvBlock2.SignSplit
import NumericModel

/-! Interpretation of the emitted relational sign-split specification. The
Rust result stores an exact integer pair for a rational threshold. The pair can
be normalized or non-reduced as long as it represents the same rational. -/

namespace LeanVerus.Numeric

inductive PairSignSplit where
  | guard (flag : Bool)
  | bound (op : CRV.CmpOp) (threshold : Pair)

def PairSignSplit.toLean : PairSignSplit → CRV.SignSplitBound
  | .guard flag => .guard flag
  | .bound op q => .bound op (value q)

def PairSignSplit.wf : PairSignSplit → Prop
  | .guard _ => True
  | .bound _ q => rat_wf q

theorem signSplitBound_zero_test {a : Pair} (ha : rat_wf a) :
    rat_eq a rat_zero ↔ value a = 0 := by
  rw [rat_eq_iff ha wf_zero, value_zero]

theorem signSplitBound_positive_test {a : Pair} (ha : rat_wf a) :
    rat_lt rat_zero a ↔ 0 < value a := by
  rw [rat_lt_iff wf_zero ha, value_zero]

def quotientMatches (numerator denominator q : Pair) : Prop :=
  if rat_eq denominator rat_zero then rat_eq q rat_zero else rat_div_ok numerator denominator q

theorem quotientMatches_iff {a b q : Pair} (ha : rat_wf a) (hb : rat_wf b) (hq : rat_wf q) :
    quotientMatches a b q ↔ value q = value a / value b := by
  by_cases hn : value b = 0
  · have hz := (signSplitBound_zero_test hb).mpr hn
    rw [quotientMatches, ite_eq_left hz, rat_eq_iff hq wf_zero, value_zero, hn, div_zero]
  · have hb' := (rat_div_exists_iff hb).mpr hn
    rw [quotientMatches, ite_eq_right hb', rat_div_ok_iff ha hb hq hb', eq_comm]

/-- Boolean and enum structure mirror the output relation selected by Lean's
elaborated sign-split branches. `rat_eq` and `rat_lt` are integer cross-products. -/
def signSplitBoundMatches (a b : Pair) (op : CRV.CmpOp) (r : PairSignSplit) : Prop :=
  if rat_eq a rat_zero then
    match r with
    | .guard flag => flag = decide (op.eval 0 (value b))
    | .bound _ _ => False
  else
    match r with
    | .guard _ => False
    | .bound found q =>
        found = (if rat_lt rat_zero a then op else op.rev) ∧ quotientMatches b a q

theorem signSplitBoundMatches_iff {a b : Pair} (ha : rat_wf a) (hb : rat_wf b)
    (op : CRV.CmpOp) (r : PairSignSplit) (hr : r.wf) :
    signSplitBoundMatches a b op r ↔ r.toLean = CRV.signSplitBoundQ (value a) (value b) op := by
  cases r with
  | guard flag =>
      by_cases hz : value a = 0 <;>
        simp [signSplitBoundMatches, PairSignSplit.toLean, CRV.signSplitBoundQ, signSplitBound_zero_test ha, hz]
  | bound found q =>
      by_cases hz : value a = 0
      · simp [signSplitBoundMatches, PairSignSplit.toLean, CRV.signSplitBoundQ, signSplitBound_zero_test ha, hz]
      · simp [signSplitBoundMatches, PairSignSplit.toLean, CRV.signSplitBoundQ, signSplitBound_zero_test ha, signSplitBound_positive_test ha, hz,
          quotientMatches_iff hb ha hr]

theorem signSplitBoundMatches_sound {a b : Pair} (ha : rat_wf a) (hb : rat_wf b)
    (op : CRV.CmpOp) (r : PairSignSplit) (hr : r.wf)
    (hmatch : signSplitBoundMatches a b op r) (z : ℝ) :
    r.toLean.holds z ↔ op.eval ((value a : ℝ) * z) (value b : ℝ) := by
  rw [(signSplitBoundMatches_iff ha hb op r hr).mp hmatch]
  exact CRV.signSplitBoundQ_sound (value a) (value b) op z

end LeanVerus.Numeric
