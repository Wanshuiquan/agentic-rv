module

public import CrvBlock3.SortedCells

@[expose] public section

namespace LeanVerus.Frontend.Representation

/-- The denominator of the Rust rational ghost view is an integer. It may be
nonpositive before checking representation validity. -/
structure Rational where
  numerator : Int
  denominator : Int

def Rational.wf (x : Rational) : Prop := 0 < x.denominator
def Rational.ofLean (x : Rat) : Rational := ⟨x.num, x.den⟩

theorem Rational.wf_ofLean (x : Rat) : (Rational.ofLean x).wf := by
  change (0 : Int) < (x.den : Int)
  exact_mod_cast x.den_pos

inductive RightBound where
  | finite (value : Rational)
  | infinite

def RightBound.wf : RightBound → Prop
  | .finite u => u.wf
  | .infinite => True

def RightBound.ofLean : RV.Upper → RightBound
  | .finite u => .finite (.ofLean u)
  | .infinite => .infinite

theorem RightBound.wf_ofLean (b : RV.Upper) : (RightBound.ofLean b).wf := by
  cases b
  next v => exact Rational.wf_ofLean v
  next => trivial

structure Interval where
  left : Rational
  right : RightBound
  leftOpen : RV.Openness
  rightOpen : RV.Openness

def Interval.wf (interval : Interval) : Prop :=
  interval.left.wf ∧ interval.right.wf

def Interval.ofLean (interval : RV.Interval) : Interval :=
  ⟨.ofLean interval.left, .ofLean interval.right, interval.leftOpen, interval.rightOpen⟩

theorem Interval.wf_ofLean (interval : RV.Interval) : (Interval.ofLean interval).wf :=
  ⟨Rational.wf_ofLean interval.left, RightBound.wf_ofLean interval.right⟩

inductive LowerBound where
  | negInf
  | finite (value : Rational) (strict : Bool)

def LowerBound.wf : LowerBound → Prop
  | .negInf => True
  | .finite val _ => val.wf

def LowerBound.ofLean : CRV.LowerBound Rat → LowerBound
  | .negInf => .negInf
  | .finite val strict => .finite (.ofLean val) strict

theorem LowerBound.wf_ofLean (b : CRV.LowerBound Rat) : (LowerBound.ofLean b).wf := by
  cases b
  next => trivial
  next v _ => exact Rational.wf_ofLean v

inductive UpperBound where
  | posInf
  | finite (value : Rational) (strict : Bool)

def UpperBound.wf : UpperBound → Prop
  | .posInf => True
  | .finite val _ => val.wf

def UpperBound.ofLean : CRV.UpperBound Rat → UpperBound
  | .posInf => .posInf
  | .finite val strict => .finite (.ofLean val) strict

theorem UpperBound.wf_ofLean (b : CRV.UpperBound Rat) : (UpperBound.ofLean b).wf := by
  cases b
  next => trivial
  next v _ => exact Rational.wf_ofLean v

inductive SignSplitBound where
  | guard (flag : Bool)
  | bound (op : CRV.CmpOp) (threshold : Rational)

def SignSplitBound.wf : SignSplitBound → Prop
  | .guard _ => True
  | .bound _ threshold => threshold.wf

def SignSplitBound.ofLean : CRV.SignSplitBound → SignSplitBound
  | .guard flag => .guard flag
  | .bound op threshold => .bound op (.ofLean threshold)

theorem SignSplitBound.wf_ofLean (b : CRV.SignSplitBound) : (SignSplitBound.ofLean b).wf := by
  cases b
  next => trivial
  next _ q => exact Rational.wf_ofLean q

structure LinearAtom where
  a : Rational
  b : Rational
  op : CRV.CmpOp

def LinearAtom.wf (x : LinearAtom) : Prop := x.a.wf ∧ x.b.wf
def LinearAtom.ofLean (x : CRV.LinearAtom1D Rat) : LinearAtom := ⟨.ofLean x.A, .ofLean x.B, x.op⟩

theorem LinearAtom.wf_ofLean (x : CRV.LinearAtom1D Rat) : (LinearAtom.ofLean x).wf :=
  ⟨Rational.wf_ofLean x.A, Rational.wf_ofLean x.B⟩

def signSplitHoldsQ (r : CRV.SignSplitBound) (z : Rat) : Prop :=
  match r with
  | .guard flag => flag = true
  | .bound op q => op.eval z q

theorem signSplitHoldsQ_iff (r : CRV.SignSplitBound) (z : Rat) :
    signSplitHoldsQ r z ↔ r.holds (z : ℝ) := by
  cases r <;> simp only [signSplitHoldsQ, CRV.SignSplitBound.holds, CRV.CmpOp.ratCast_eval]

end LeanVerus.Frontend.Representation
