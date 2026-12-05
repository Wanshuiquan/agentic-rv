module

public import Extensions.UniformTC0.Routes.Arithmetic.RationalBundle
public import Extensions.Route2.RationalArithmetic

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.PolynomialSource

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
open RationalBundle

noncomputable section

/-- A rational bundle with its three intermediate widths hidden. -/
structure Packed (inputWidth : Nat) where
  positiveWidth : Nat
  negativeWidth : Nat
  denominatorWidth : Nat
  bundle : Bundle inputWidth positiveWidth negativeWidth denominatorWidth

def Packed.Represents {inputWidth : Nat} (input : Fin inputWidth → Bool)
    (packed : Packed inputWidth) (value : ℝ) : Prop :=
  packed.bundle.Represents input value

/-- One dyadic exponent large enough for all six fields at a binary node. -/
def binaryExponent {inputWidth : Nat} (left right : Packed inputWidth) : Nat :=
  let width := max (max left.positiveWidth left.negativeWidth) left.denominatorWidth
  let width := max width (max (max right.positiveWidth right.negativeWidth) right.denominatorWidth)
  (width + 1).log2 + 1

theorem field_le_operandWidth_left {inputWidth : Nat}
    (left right : Packed inputWidth) :
    left.positiveWidth ≤ operandWidth (binaryExponent left right) ∧
    left.negativeWidth ≤ operandWidth (binaryExponent left right) ∧
    left.denominatorWidth ≤ operandWidth (binaryExponent left right) := by
  have h := @Nat.lt_log2_self
    (max (max (max left.positiveWidth left.negativeWidth) left.denominatorWidth)
      (max (max right.positiveWidth right.negativeWidth) right.denominatorWidth) + 1)
  dsimp only [binaryExponent, operandWidth]
  omega

theorem field_le_operandWidth_right {inputWidth : Nat}
    (left right : Packed inputWidth) :
    right.positiveWidth ≤ operandWidth (binaryExponent left right) ∧
    right.negativeWidth ≤ operandWidth (binaryExponent left right) ∧
    right.denominatorWidth ≤ operandWidth (binaryExponent left right) := by
  have h := @Nat.lt_log2_self
    (max (max (max left.positiveWidth left.negativeWidth) left.denominatorWidth)
      (max (max right.positiveWidth right.negativeWidth) right.denominatorWidth) + 1)
  dsimp only [binaryExponent, operandWidth]
  omega

def Packed.add {inputWidth : Nat} (left right : Packed inputWidth) : Packed inputWidth :=
  let k := binaryExponent left right
  let hl := field_le_operandWidth_left left right
  let hr := field_le_operandWidth_right left right
  ⟨addNumeratorWidth k, addNumeratorWidth k, outputWidth k,
    left.bundle.addAt k hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2 right.bundle⟩

def Packed.mul {inputWidth : Nat} (left right : Packed inputWidth) : Packed inputWidth :=
  let k := binaryExponent left right
  let hl := field_le_operandWidth_left left right
  let hr := field_le_operandWidth_right left right
  ⟨mulNumeratorWidth k, mulNumeratorWidth k, outputWidth k,
    left.bundle.mulAt k hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2 right.bundle⟩

def Packed.neg {inputWidth : Nat} (source : Packed inputWidth) : Packed inputWidth :=
  ⟨source.negativeWidth, source.positiveWidth, source.denominatorWidth,
    ⟨source.bundle.negative, source.bundle.positive, source.bundle.denominator⟩⟩

def Packed.sub {inputWidth : Nat} (left right : Packed inputWidth) : Packed inputWidth :=
  left.add right.neg

def Packed.equal {inputWidth : Nat} (left right : Packed inputWidth) :
    ThresholdCircuit inputWidth :=
  let k := binaryExponent left right
  let hl := field_le_operandWidth_left left right
  let hr := field_le_operandWidth_right left right
  left.bundle.equalAt k hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2 right.bundle

def Packed.less {inputWidth : Nat} (left right : Packed inputWidth) :
    ThresholdCircuit inputWidth :=
  let k := binaryExponent left right
  let hl := field_le_operandWidth_left left right
  let hr := field_le_operandWidth_right left right
  left.bundle.lessAt k hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2 right.bundle

theorem Packed.represents_add {inputWidth : Nat} (left right : Packed inputWidth)
    (input : Fin inputWidth → Bool) (a b : ℝ)
    (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.add right).Represents input (a + b) := by
  unfold Packed.add
  exact Bundle.represents_addAt _ _ _ _ _ _ _ left.bundle right.bundle input a b ha hb

theorem Packed.represents_mul {inputWidth : Nat} (left right : Packed inputWidth)
    (input : Fin inputWidth → Bool) (a b : ℝ)
    (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.mul right).Represents input (a * b) := by
  unfold Packed.mul
  exact Bundle.represents_mulAt _ _ _ _ _ _ _ left.bundle right.bundle input a b ha hb

theorem Packed.represents_neg {inputWidth : Nat} (source : Packed inputWidth)
    (input : Fin inputWidth → Bool) (a : ℝ) (ha : source.Represents input a) :
    source.neg.Represents input (-a) := by
  rcases ha with ⟨hd, ha⟩
  exact ⟨hd, by
    dsimp [Packed.neg, Packed.Represents, Bundle.Represents] at *
    push_cast at ha ⊢
    rw [ha]
    ring⟩

theorem Packed.represents_sub {inputWidth : Nat} (left right : Packed inputWidth)
    (input : Fin inputWidth → Bool) (a b : ℝ)
    (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.sub right).Represents input (a - b) := by
  simpa [Packed.sub, sub_eq_add_neg] using
    Packed.represents_add left right.neg input a (-b) ha
      (Packed.represents_neg right input b hb)

@[simp] theorem Packed.eval_equal_iff {inputWidth : Nat} (left right : Packed inputWidth)
    (input : Fin inputWidth → Bool) (a b : ℝ)
    (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.equal right).eval input = true ↔ a = b := by
  unfold Packed.equal
  exact Bundle.eval_equalAt_iff _ _ _ _ _ _ _ left.bundle right.bundle input a b ha hb

@[simp] theorem Packed.eval_less_iff {inputWidth : Nat} (left right : Packed inputWidth)
    (input : Fin inputWidth → Bool) (a b : ℝ)
    (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.less right).eval input = true ↔ a < b := by
  unfold Packed.less
  exact Bundle.eval_lessAt_iff _ _ _ _ _ _ _ left.bundle right.bundle input a b ha hb

/-- Recursively compile every polynomial constructor.  Concrete variables and
constants are supplied as packed bundles; no width agreement is required. -/
def compile {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (constantSource : ℚ → Packed inputWidth) :
    Poly V → Packed inputWidth
  | .var v => variableSource v
  | .const q => constantSource q
  | .add p q => (compile variableSource constantSource p).add
      (compile variableSource constantSource q)
  | .sub p q => (compile variableSource constantSource p).sub
      (compile variableSource constantSource q)
  | .mul p q => (compile variableSource constantSource p).mul
      (compile variableSource constantSource q)

theorem compile_represents {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (constantSource : ℚ → Packed inputWidth)
    (input : Fin inputWidth → Bool) (valuation : V → ℝ)
    (hvar : ∀ v, (variableSource v).Represents input (valuation v))
    (hconst : ∀ q, (constantSource q).Represents input (q : ℝ))
    (p : Poly V) :
    (compile variableSource constantSource p).Represents input (Poly.eval valuation p) := by
  induction p with
  | var v => exact hvar v
  | const q => exact hconst q
  | add p q hp hq => exact Packed.represents_add _ _ input _ _ hp hq
  | sub p q hp hq => exact Packed.represents_sub _ _ input _ _ hp hq
  | mul p q hp hq => exact Packed.represents_mul _ _ input _ _ hp hq

def compileAtom {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (constantSource : ℚ → Packed inputWidth) :
    ArithAtom V → ThresholdCircuit inputWidth
  | .eq p q => (compile variableSource constantSource p).equal
      (compile variableSource constantSource q)
  | .ne p q => .neg ((compile variableSource constantSource p).equal
      (compile variableSource constantSource q))
  | .lt p q => (compile variableSource constantSource p).less
      (compile variableSource constantSource q)
  | .le p q => .neg ((compile variableSource constantSource q).less
      (compile variableSource constantSource p))
  | .gt p q => (compile variableSource constantSource q).less
      (compile variableSource constantSource p)
  | .ge p q => .neg ((compile variableSource constantSource p).less
      (compile variableSource constantSource q))

theorem compileAtom_correct {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (constantSource : ℚ → Packed inputWidth)
    (input : Fin inputWidth → Bool) (valuation : V → ℝ)
    (hvar : ∀ v, (variableSource v).Represents input (valuation v))
    (hconst : ∀ q, (constantSource q).Represents input (q : ℝ))
    (atom : ArithAtom V) :
    (compileAtom variableSource constantSource atom).eval input = true ↔
      ArithAtom.eval valuation atom := by
  cases atom with
  | eq p q =>
      exact Packed.eval_equal_iff _ _ input _ _
        (compile_represents variableSource constantSource input valuation hvar hconst p)
        (compile_represents variableSource constantSource input valuation hvar hconst q)
  | ne p q =>
      have hc := Packed.eval_equal_iff _ _ input _ _
        (compile_represents variableSource constantSource input valuation hvar hconst p)
        (compile_represents variableSource constantSource input valuation hvar hconst q)
      cases he : ((compile variableSource constantSource p).equal
          (compile variableSource constantSource q)).eval input <;>
        simp [compileAtom, ThresholdCircuit.eval, he, ArithAtom.eval] at hc ⊢ <;>
        assumption
  | lt p q =>
      exact Packed.eval_less_iff _ _ input _ _
        (compile_represents variableSource constantSource input valuation hvar hconst p)
        (compile_represents variableSource constantSource input valuation hvar hconst q)
  | le p q =>
      have hc := Packed.eval_less_iff _ _ input _ _
        (compile_represents variableSource constantSource input valuation hvar hconst q)
        (compile_represents variableSource constantSource input valuation hvar hconst p)
      cases he : ((compile variableSource constantSource q).less
          (compile variableSource constantSource p)).eval input <;>
        simp [compileAtom, ThresholdCircuit.eval, he, ArithAtom.eval] at hc ⊢ <;> linarith
  | gt p q =>
      exact Packed.eval_less_iff _ _ input _ _
        (compile_represents variableSource constantSource input valuation hvar hconst q)
        (compile_represents variableSource constantSource input valuation hvar hconst p)
  | ge p q =>
      have hc := Packed.eval_less_iff _ _ input _ _
        (compile_represents variableSource constantSource input valuation hvar hconst p)
        (compile_represents variableSource constantSource input valuation hvar hconst q)
      cases he : ((compile variableSource constantSource p).less
          (compile variableSource constantSource q)).eval input <;>
        simp [compileAtom, ThresholdCircuit.eval, he, ArithAtom.eval] at hc ⊢ <;> linarith

/-- Concrete normalized signed input leaf. -/
def ofSignedBits {inputWidth k : Nat}
    (bits : SignedRationalSource.Bits inputWidth k) : Packed inputWidth :=
  ⟨operandWidth k, operandWidth k, operandWidth k, Bundle.ofSignedBits bits⟩

theorem represents_ofSignedBits {inputWidth k : Nat}
    (bits : SignedRationalSource.Bits inputWidth k)
    (input : Fin inputWidth → Bool) (q : BinaryRat)
    (hf : Fits (operandWidth k) q)
    (hrep : SignedRationalSource.Represents input bits q) :
    (ofSignedBits bits).Represents input (q.value : ℝ) :=
  Bundle.represents_ofSignedBits bits input q hf hrep

/-- Direct legacy tagged-wire leaf for a concrete `ValueRef`. -/
def ofValueRef {σ : Vocabulary} {n k : Nat}
    (r : ValueRef σ n (operandWidth k)) :
    Packed (Fintype.card (Wire σ n (operandWidth k))) :=
  ofSignedBits (SignedRationalSource.ofValueRef r)

theorem represents_ofValueRef {σ : Vocabulary} {n k : Nat}
    (x : FixedInput σ n (operandWidth k)) (h : x.Valid)
    (r : ValueRef σ n (operandWidth k)) :
    (ofValueRef r).Represents x.wireBits (x.refValue r) := by
  exact represents_ofSignedBits (SignedRationalSource.ofValueRef r) x.wireBits
    (x.refRat r) (x.refRat_fits h r) (SignedRationalSource.represents_ofValueRef x r)

def constantRat (q : ℚ) : BinaryRat :=
  TC0Investigation.Arithmetic.ClearedRat.ofRat q

def constantExponent (q : ℚ) : Nat :=
  (max (constantRat q).numerator.natAbs.bits.length
    (constantRat q).denominator.bits.length + 1).log2 + 1

def constantBits (inputWidth : Nat) (q : ℚ) :
    SignedRationalSource.Bits inputWidth (constantExponent q) where
  sign := .const (decide ((constantRat q).numerator < 0))
  magnitude i := .const ((constantRat q).numerator.natAbs.testBit i)
  denominator i := .const ((constantRat q).denominator.testBit i)

theorem constantRat_fits (q : ℚ) :
    Fits (operandWidth (constantExponent q)) (constantRat q) := by
  have h := @Nat.lt_log2_self
    (max (constantRat q).numerator.natAbs.bits.length
      (constantRat q).denominator.bits.length + 1)
  unfold Fits constantExponent operandWidth
  omega

theorem constantBits_represents (inputWidth : Nat) (q : ℚ)
    (input : Fin inputWidth → Bool) :
    SignedRationalSource.Represents input (constantBits inputWidth q) (constantRat q) := by
  constructor
  · rfl
  constructor <;> intro i <;> rfl

def constant (inputWidth : Nat) (q : ℚ) : Packed inputWidth :=
  ofSignedBits (constantBits inputWidth q)

theorem constant_represents (inputWidth : Nat) (q : ℚ)
    (input : Fin inputWidth → Bool) :
    (constant inputWidth q).Represents input (q : ℝ) := by
  have h := represents_ofSignedBits (constantBits inputWidth q) input (constantRat q)
    (constantRat_fits q) (constantBits_represents inputWidth q input)
  simpa [constant, constantRat,
    TC0Investigation.Arithmetic.ClearedRat.value_ofRat] using h

/-- Fully concrete atom compiler once the variable leaves are supplied. -/
def compileAtomConcrete {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (atom : ArithAtom V) :
    ThresholdCircuit inputWidth :=
  compileAtom variableSource (constant inputWidth) atom

theorem compileAtomConcrete_correct {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (input : Fin inputWidth → Bool)
    (valuation : V → ℝ)
    (hvar : ∀ v, (variableSource v).Represents input (valuation v))
    (atom : ArithAtom V) :
    (compileAtomConcrete variableSource atom).eval input = true ↔
      ArithAtom.eval valuation atom := by
  exact compileAtom_correct variableSource (constant inputWidth) input valuation hvar
    (fun q => constant_represents inputWidth q input) atom

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.PolynomialSource
