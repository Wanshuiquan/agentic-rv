module

public import Extensions.Route2.RationalArithmetic

@[expose] public section

/-!
# Division-free evaluation of fixed rational polynomials

The concrete input representation permits unreduced positive denominators.
Addition, subtraction, and multiplication below preserve that representation
using only integer addition and multiplication.  Consequently evaluation of a
fixed `Poly` syntax tree does not require a division circuit.  Division occurs
only in the semantic projection `BinaryRat.value` used for correctness.
-/

namespace RV.Extensions.TC0Investigation.Arithmetic

namespace ClearedRat

/-- A fixed rational constant in the same positive-denominator representation
as the input. -/
def ofRat (q : ℚ) : BinaryRat where
  numerator := q.num
  denominator := q.den
  positive := q.den_pos

/-- Unreduced rational addition, using only integer addition and
multiplication. -/
def add (a b : BinaryRat) : BinaryRat where
  numerator := a.numerator * (b.denominator : ℤ) +
    b.numerator * (a.denominator : ℤ)
  denominator := a.denominator * b.denominator
  positive := Nat.mul_pos a.positive b.positive

/-- Unreduced rational negation. -/
def neg (a : BinaryRat) : BinaryRat where
  numerator := -a.numerator
  denominator := a.denominator
  positive := a.positive

/-- Unreduced rational subtraction. -/
def sub (a b : BinaryRat) : BinaryRat := add a (neg b)

/-- Unreduced rational multiplication. -/
def mul (a b : BinaryRat) : BinaryRat where
  numerator := a.numerator * b.numerator
  denominator := a.denominator * b.denominator
  positive := Nat.mul_pos a.positive b.positive

@[simp] theorem value_ofRat (q : ℚ) : (ofRat q).value = q := by
  exact q.num_div_den

@[simp] theorem value_add (a b : BinaryRat) :
    (add a b).value = a.value + b.value := by
  simp only [add, BinaryRat.value]
  have ha : (a.denominator : ℚ) ≠ 0 := by exact_mod_cast a.positive.ne'
  have hb : (b.denominator : ℚ) ≠ 0 := by exact_mod_cast b.positive.ne'
  push_cast
  field_simp

@[simp] theorem value_neg (a : BinaryRat) :
    (neg a).value = -a.value := by
  simp only [neg, BinaryRat.value, Int.cast_neg]
  rw [neg_div]

@[simp] theorem value_sub (a b : BinaryRat) :
    (sub a b).value = a.value - b.value := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem value_mul (a b : BinaryRat) :
    (mul a b).value = a.value * b.value := by
  simp only [mul, BinaryRat.value]
  have ha : (a.denominator : ℚ) ≠ 0 := by exact_mod_cast a.positive.ne'
  have hb : (b.denominator : ℚ) ≠ 0 := by exact_mod_cast b.positive.ne'
  push_cast
  field_simp

/-- Evaluate a fixed polynomial syntax tree while retaining an unreduced
integer numerator and positive denominator. -/
def eval {V : Type} (ν : V → BinaryRat) : Poly V → BinaryRat
  | .var v => ν v
  | .const q => ofRat q
  | .add p q => add (eval ν p) (eval ν q)
  | .sub p q => sub (eval ν p) (eval ν q)
  | .mul p q => mul (eval ν p) (eval ν q)

/-- Correctness of division-free polynomial evaluation. -/
@[simp] theorem value_eval {V : Type} (ν : V → BinaryRat) (p : Poly V) :
    (eval ν p).value = Poly.evalRat (fun v => (ν v).value) p := by
  induction p with
  | var v => rfl
  | const q => simp [eval, Poly.evalRat]
  | add p q hp hq => simp [eval, Poly.evalRat, hp, hq]
  | sub p q hp hq => simp [eval, Poly.evalRat, hp, hq]
  | mul p q hp hq => simp [eval, Poly.evalRat, hp, hq]

/-- Equality of positive-denominator rationals reduces to one cross-product
equality, with no division. -/
theorem value_eq_iff_crossMul_eq (a b : BinaryRat) :
    a.value = b.value ↔
      a.numerator * (b.denominator : ℤ) =
        b.numerator * (a.denominator : ℤ) := by
  simp only [BinaryRat.value]
  have ha : (a.denominator : ℚ) ≠ 0 := by exact_mod_cast a.positive.ne'
  have hb : (b.denominator : ℚ) ≠ 0 := by exact_mod_cast b.positive.ne'
  rw [div_eq_div_iff ha hb]
  exact_mod_cast Iff.rfl

/-- Strict comparison of positive-denominator rationals reduces to one signed
cross-product comparison, with no division. -/
theorem value_lt_iff_crossMul_lt (a b : BinaryRat) :
    a.value < b.value ↔
      a.numerator * (b.denominator : ℤ) <
        b.numerator * (a.denominator : ℤ) := by
  simp only [BinaryRat.value]
  have ha : (0 : ℚ) < a.denominator := by exact_mod_cast a.positive
  have hb : (0 : ℚ) < b.denominator := by exact_mod_cast b.positive
  rw [div_lt_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

/-- Equality of two fixed rational polynomials reduces to equality of two
integer cross products after division-free evaluation. -/
theorem evalRat_eq_iff_crossMul_eq {V : Type} (ν : V → BinaryRat)
    (p q : Poly V) :
    Poly.evalRat (fun v => (ν v).value) p =
        Poly.evalRat (fun v => (ν v).value) q ↔
      (eval ν p).numerator * ((eval ν q).denominator : ℤ) =
        (eval ν q).numerator * ((eval ν p).denominator : ℤ) := by
  rw [← value_eval, ← value_eval, value_eq_iff_crossMul_eq]

/-- Strict comparison of two fixed rational polynomials reduces to comparison
of two integer cross products after division-free evaluation. -/
theorem evalRat_lt_iff_crossMul_lt {V : Type} (ν : V → BinaryRat)
    (p q : Poly V) :
    Poly.evalRat (fun v => (ν v).value) p <
        Poly.evalRat (fun v => (ν v).value) q ↔
      (eval ν p).numerator * ((eval ν q).denominator : ℤ) <
        (eval ν q).numerator * ((eval ν p).denominator : ℤ) := by
  rw [← value_eval, ← value_eval, value_lt_iff_crossMul_lt]

end ClearedRat

end RV.Extensions.TC0Investigation.Arithmetic
