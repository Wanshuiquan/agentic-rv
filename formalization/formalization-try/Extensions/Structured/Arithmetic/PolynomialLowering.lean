module

public import Extensions.Structured.Arithmetic.NaturalizedRat
public import Extensions.Structured.NumericWires

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic

namespace NatRat

/-- Exact decomposition of an input rational into two natural magnitudes. -/
def ofBinaryRat (q : BinaryRat) : NatRat where
  pos := componentValue q .positive
  neg := componentValue q .negative
  den := q.denominator
  den_pos := q.positive

@[simp] theorem value_ofBinaryRat (q : BinaryRat) :
    (ofBinaryRat q).value = (q.value : ℝ) := by
  have hn : ((componentValue q .positive : ℝ) - (componentValue q .negative : ℝ)) =
      (q.numerator : ℝ) := by
    unfold componentValue
    cases hz : q.numerator with
    | ofNat n => simp
    | negSucc n => simp
  simp only [value, ofBinaryRat, hn, BinaryRat.value, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast]

/-- Fixed rational constants retain their exact value. -/
def ofRat (q : ℚ) : NatRat :=
  ofBinaryRat ⟨q.num, q.den, q.den_pos⟩

@[simp] theorem value_ofRat (q : ℚ) : (ofRat q).value = (q : ℝ) := by
  rw [ofRat, value_ofBinaryRat]
  congr 1
  exact q.num_div_den

def eval {V : Type} (ν : V → NatRat) : Poly V → NatRat
  | .var v => ν v
  | .const c => ofRat c
  | .add a b => add (eval ν a) (eval ν b)
  | .sub a b => add (eval ν a) (negate (eval ν b))
  | .mul a b => mul (eval ν a) (eval ν b)

@[simp] theorem value_eval {V : Type} (ν : V → NatRat) (p : Poly V) :
    (eval ν p).value = Poly.eval (fun v => (ν v).value) p := by
  induction p <;> simp_all [eval, Poly.eval, value_add, value_mul, value_negate, sub_eq_add_neg]

end NatRat

/-- Three natural expressions representing a rational polynomial. -/
structure RationalExpression (V : Type) where
  positive : NatExpr (V × NumericComponent)
  negative : NatExpr (V × NumericComponent)
  denominator : NatExpr (V × NumericComponent)

namespace RationalExpression

variable {V : Type}

def inputVariable (v : V) : RationalExpression V :=
  ⟨.var (v, .positive), .var (v, .negative), .var (v, .denominator)⟩

def constant (c : ℚ) : RationalExpression V :=
  let q := NatRat.ofRat c
  ⟨.const q.pos, .const q.neg, .const q.den⟩

def add (a b : RationalExpression V) : RationalExpression V :=
  ⟨.add (.mul a.positive b.denominator) (.mul b.positive a.denominator),
   .add (.mul a.negative b.denominator) (.mul b.negative a.denominator),
   .mul a.denominator b.denominator⟩

def negate (a : RationalExpression V) : RationalExpression V :=
  ⟨a.negative, a.positive, a.denominator⟩

def mul (a b : RationalExpression V) : RationalExpression V :=
  ⟨.add (.mul a.positive b.positive) (.mul a.negative b.negative),
   .add (.mul a.positive b.negative) (.mul a.negative b.positive),
   .mul a.denominator b.denominator⟩

def lower : Poly V → RationalExpression V
  | .var v => inputVariable v
  | .const c => constant c
  | .add a b => add (lower a) (lower b)
  | .sub a b => add (lower a) (negate (lower b))
  | .mul a b => mul (lower a) (lower b)

def environment (ν : V → NatRat) : V × NumericComponent → Nat
  | (v, .positive) => (ν v).pos
  | (v, .negative) => (ν v).neg
  | (v, .denominator) => (ν v).den

theorem lower_correct (ν : V → NatRat) (p : Poly V) :
    (lower p).positive.eval (environment ν) = (NatRat.eval ν p).pos ∧
    (lower p).negative.eval (environment ν) = (NatRat.eval ν p).neg ∧
    (lower p).denominator.eval (environment ν) = (NatRat.eval ν p).den := by
  induction p <;> simp_all [lower, inputVariable, constant, add, mul, negate,
    NatExpr.eval, environment, NatRat.eval, NatRat.add, NatRat.mul, NatRat.negate]

def crossLeft (a b : RationalExpression V) : NatExpr (V × NumericComponent) :=
  .add (.mul a.positive b.denominator) (.mul b.negative a.denominator)

def crossRight (a b : RationalExpression V) : NatExpr (V × NumericComponent) :=
  crossLeft b a

theorem eq_iff_natural (ν : V → NatRat) (p q : Poly V) :
    Poly.eval (fun v => (ν v).value) p = Poly.eval (fun v => (ν v).value) q ↔
      (crossLeft (lower p) (lower q)).eval (environment ν) =
      (crossRight (lower p) (lower q)).eval (environment ν) := by
  rw [← NatRat.value_eval, ← NatRat.value_eval, NatRat.value_eq_iff]
  obtain ⟨hp,hn,hd⟩ := lower_correct ν p
  obtain ⟨qp,qn,qd⟩ := lower_correct ν q
  simp [crossLeft, crossRight, NatExpr.eval, hp, hn, hd, qp, qn, qd]

theorem lt_iff_natural (ν : V → NatRat) (p q : Poly V) :
    Poly.eval (fun v => (ν v).value) p < Poly.eval (fun v => (ν v).value) q ↔
      (crossLeft (lower p) (lower q)).eval (environment ν) <
      (crossRight (lower p) (lower q)).eval (environment ν) := by
  rw [← NatRat.value_eval, ← NatRat.value_eval, NatRat.value_lt_iff]
  obtain ⟨hp,hn,hd⟩ := lower_correct ν p
  obtain ⟨qp,qn,qd⟩ := lower_correct ν q
  simp [crossLeft, crossRight, NatExpr.eval, hp, hn, hd, qp, qn, qd]

end RationalExpression
end RV.Extensions.Structured.Arithmetic
