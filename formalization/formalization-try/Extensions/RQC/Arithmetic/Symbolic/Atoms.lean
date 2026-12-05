module

public import Extensions.RQC.Arithmetic.Symbolic.Homogenization

@[expose] public section

/-!
# Comparison atoms after denominator clearing

Positive denominators preserve every comparison.  Negative denominators
preserve comparisons in even degree and reverse them in odd degree.
-/

namespace RV.Extensions.RQC.Arithmetic.Symbolic

noncomputable section

/-- A comparison of one real value with zero. -/
inductive ZeroRelation where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

namespace ZeroRelation

def Holds : ZeroRelation → ℝ → Prop
  | .eq => (· = 0)
  | .ne => (· ≠ 0)
  | .lt => (· < 0)
  | .le => (· ≤ 0)
  | .gt => (0 < ·)
  | .ge => (0 ≤ ·)

def reverse : ZeroRelation → ZeroRelation
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

def atom {V : Type} (r : ZeroRelation) (p : Poly V) : ArithAtom V :=
  match r with
  | .eq => .eq p .zero
  | .ne => .ne p .zero
  | .lt => .lt p .zero
  | .le => .le p .zero
  | .gt => .gt p .zero
  | .ge => .ge p .zero

@[simp] theorem eval_atom {V : Type} (r : ZeroRelation)
    (p : Poly V) (ν : V → ℝ) :
    (r.atom p).eval ν ↔ r.Holds (p.eval ν) := by
  cases r <;> simp [atom, Holds, ArithAtom.eval, Poly.eval, Poly.zero]

theorem holds_mul_pos (r : ZeroRelation) {c x : ℝ} (hc : 0 < c) :
    r.Holds (c * x) ↔ r.Holds x := by
  cases r with
  | eq => simp [Holds, mul_eq_zero, hc.ne']
  | ne => simp [Holds, mul_eq_zero, hc.ne']
  | lt => simpa [Holds, smul_eq_mul] using
      (smul_neg_iff_of_pos_left (a := c) (b := x) hc)
  | le =>
      simpa only [Holds, not_lt, smul_eq_mul] using
        not_congr (smul_pos_iff_of_pos_left (a := c) (b := x) hc)
  | gt => simpa [Holds, smul_eq_mul] using
      (smul_pos_iff_of_pos_left (a := c) (b := x) hc)
  | ge =>
      simpa only [Holds, not_lt, smul_eq_mul] using
        not_congr (smul_neg_iff_of_pos_left (a := c) (b := x) hc)

theorem holds_reverse_mul_neg (r : ZeroRelation) {c x : ℝ} (hc : c < 0) :
    r.reverse.Holds (c * x) ↔ r.Holds x := by
  cases r with
  | eq => simp [reverse, Holds, mul_eq_zero, hc.ne]
  | ne => simp [reverse, Holds, mul_eq_zero, hc.ne]
  | lt => simpa [reverse, Holds, smul_eq_mul] using
      (smul_pos_iff_of_neg_left (a := c) (b := x) hc)
  | le =>
      simpa only [reverse, Holds, not_lt, smul_eq_mul] using
        not_congr (smul_neg_iff_of_neg_left (a := c) (b := x) hc)
  | gt => simpa [reverse, Holds, smul_eq_mul] using
      (smul_neg_iff_of_neg_left (a := c) (b := x) hc)
  | ge =>
      simpa only [reverse, Holds, not_lt, smul_eq_mul] using
        not_congr (smul_pos_iff_of_neg_left (a := c) (b := x) hc)

end ZeroRelation

/-- The relation represented by an arithmetic atom after taking its
left-minus-right difference. -/
def atomRelation {V : Type} : ArithAtom V → ZeroRelation
  | .eq _ _ => .eq
  | .ne _ _ => .ne
  | .lt _ _ => .lt
  | .le _ _ => .le
  | .gt _ _ => .gt
  | .ge _ _ => .ge

theorem eval_iff_relation_difference {V : Type} (atom : ArithAtom V)
    (ν : V → ℝ) :
    atom.eval ν ↔
      (atomRelation atom).Holds (atom.difference.eval ν) := by
  cases atom <;>
    simp [atomRelation, ZeroRelation.Holds, ArithAtom.eval,
      ArithAtom.difference, Poly.eval, sub_eq_zero,
      sub_neg, sub_pos, sub_nonneg]

/-- Division-free atom for a positive leading coefficient. -/
def clearAtomPositive {V : Type} (a b : Poly V)
    (atom : ArithAtom (Option V)) : ArithAtom V :=
  (atomRelation atom).atom (Poly.linearClear a b atom.difference)

/-- Division-free atom for a negative leading coefficient.  Odd total degree
reverses the comparison. -/
def clearAtomNegative {V : Type} (a b : Poly V)
    (atom : ArithAtom (Option V)) : ArithAtom V :=
  if Even atom.difference.degreeBound then
    clearAtomPositive a b atom
  else
    (atomRelation atom).reverse.atom
      (Poly.linearClear a b atom.difference)

theorem eval_clearAtomPositive_of_pow_pos {V : Type} (ν : V → ℝ)
    (a b : Poly V) (atom : ArithAtom (Option V))
    (ha0 : a.eval ν ≠ 0)
    (hpow : 0 < (a.eval ν) ^ atom.difference.degreeBound) :
    (clearAtomPositive a b atom).eval ν ↔
      atom.eval (extend ν (-b.eval ν / a.eval ν)) := by
  rw [clearAtomPositive, ZeroRelation.eval_atom,
    Poly.eval_linearClear ν a b atom.difference ha0,
    ZeroRelation.holds_mul_pos _ hpow]
  exact (eval_iff_relation_difference atom _).symm

theorem eval_clearAtomPositive {V : Type} (ν : V → ℝ)
    (a b : Poly V) (atom : ArithAtom (Option V))
    (ha : 0 < a.eval ν) :
    (clearAtomPositive a b atom).eval ν ↔
      atom.eval (extend ν (-b.eval ν / a.eval ν)) :=
  eval_clearAtomPositive_of_pow_pos ν a b atom ha.ne'
    (pow_pos ha _)

theorem eval_clearAtomNegative {V : Type} (ν : V → ℝ)
    (a b : Poly V) (atom : ArithAtom (Option V))
    (ha : a.eval ν < 0) :
    (clearAtomNegative a b atom).eval ν ↔
      atom.eval (extend ν (-b.eval ν / a.eval ν)) := by
  by_cases heven : Even atom.difference.degreeBound
  · simp only [clearAtomNegative, heven, ↓reduceIte]
    exact eval_clearAtomPositive_of_pow_pos ν a b atom ha.ne
      (Even.pow_pos heven ha.ne)
  · have hodd : Odd atom.difference.degreeBound :=
      Nat.not_even_iff_odd.mp heven
    simp only [clearAtomNegative, heven, ↓reduceIte]
    rw [ZeroRelation.eval_atom,
      Poly.eval_linearClear ν a b atom.difference ha.ne,
      ZeroRelation.holds_reverse_mul_neg _ (hodd.pow_neg ha)]
    exact (eval_iff_relation_difference atom _).symm

end

end RV.Extensions.RQC.Arithmetic.Symbolic
