module

public import Extensions.Structured.NumericWires
public import Extensions.Structured.Arithmetic.Comparison
public import Extensions.Route3.BitEquality
public import Extensions.TC0Investigation.Arithmetic.ClearedRational
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitUniformIndexed
public import Extensions.UniformTC0.Routes.Leaves.NormalizedWire

@[expose] public section

/-!
# Signed rational equality from explicit unsigned multiplication ports

The unsigned multiplier is used only on numerator magnitudes and positive
denominators.  The sign bit is compared separately.  This keeps every
multiplier input a genuine bit circuit and works both for direct normalized
field inputs and for selected `ValueRef` inputs.
-/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.SignedRationalSource

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Model
open DyadicExplicitMultiplication
open DyadicExplicitUniformIndexed

noncomputable section

/-- Circuit-valued sign, numerator-magnitude, and denominator bits. -/
structure Bits (inputWidth k : Nat) where
  sign : ThresholdCircuit inputWidth
  magnitude : Fin (operandWidth k) → ThresholdCircuit inputWidth
  denominator : Fin (operandWidth k) → ThresholdCircuit inputWidth

/-- The two multiplier fields, in the exact left/right layout expected by
`uniformPortCircuit`. -/
def multiplierFeed {inputWidth k : Nat}
    (left right : Fin (operandWidth k) → ThresholdCircuit inputWidth) :
    Fin (columnSlots k) → ThresholdCircuit inputWidth :=
  Fin.append left right

/-- One concrete source bit of the unsigned product.  This is the source
whose fixed-dyadic compilation is `uniformPortCircuit`, with its raw input
ports replaced by the supplied operand bit circuits. -/
def productBit {inputWidth k : Nat}
    (left right : Fin (operandWidth k) → ThresholdCircuit inputWidth)
    (q : Fin (outputWidth k)) : ThresholdCircuit inputWidth :=
  subst (multiplierFeed left right) (uniformBit k q)

@[simp] theorem eval_productBit {inputWidth k : Nat}
    (left right : Fin (operandWidth k) → ThresholdCircuit inputWidth)
    (q : Fin (outputWidth k)) (input : Fin inputWidth → Bool) :
    (productBit left right q).eval input =
      (uniformBit k q).eval (fun i => (multiplierFeed left right i).eval input) := by
  simp [productBit]

/-- The source substitution and the already compiled explicit multiplication
port have exactly the same output value. -/
theorem eval_productBit_eq_uniformPort {inputWidth k : Nat}
    (left right : Fin (operandWidth k) → ThresholdCircuit inputWidth)
    (q : Fin (outputWidth k)) (input : Fin inputWidth → Bool) :
    (productBit left right q).eval input =
      (uniformPortCircuit k q).evaluation
        (fun i => (multiplierFeed left right i).eval input)
        (uniformPortCircuit k q).output := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_productBit, ← uniformPort_accepts]
  exact (uniformPortCircuit k q).accepts_iff_evaluation_output _

/-- Reading all explicit product ports gives exact natural multiplication. -/
theorem productBits_value {inputWidth k : Nat}
    (left right : Fin (operandWidth k) → ThresholdCircuit inputWidth)
    (input : Fin inputWidth → Bool) :
    binaryValue (fun q : Fin (outputWidth k) =>
      (productBit left right q).eval input) =
      binaryValue (fun i => (left i).eval input) *
        binaryValue (fun i => (right i).eval input) := by
  rw [show (fun q : Fin (outputWidth k) => (productBit left right q).eval input) =
      (fun q => (uniformBit k q).eval
        (fun i => (multiplierFeed left right i).eval input)) by
    funext q
    exact eval_productBit left right q input]
  rw [uniformBit_value]
  congr 1 <;> apply congrArg binaryValue <;> funext i
  · simp [multiplierFeed]
  · exact congrArg (fun C => C.eval input) (Fin.append_right left right i)

/-- Boolean equality of two circuit outputs. -/
def circuitEq {n : Nat} (left right : ThresholdCircuit n) : ThresholdCircuit n :=
  or2 (and2 left right) (and2 (.neg left) (.neg right))

@[simp] theorem eval_circuitEq {n : Nat} (left right : ThresholdCircuit n)
    (input : Fin n → Bool) :
    (circuitEq left right).eval input = true ↔ left.eval input = right.eval input := by
  cases hl : left.eval input <;> cases hr : right.eval input <;>
    simp [circuitEq, ThresholdCircuit.eval, hl, hr]

/-- Unsigned comparison of two circuit-valued words. -/
def circuitLT {n w : Nat} (left right : Fin w → ThresholdCircuit n) :
    ThresholdCircuit n :=
  subst (Fin.append left right)
    (Structured.Arithmetic.unsignedLT
      (fun i : Fin w => i.castAdd w) (fun i : Fin w => i.natAdd w))

@[simp] theorem eval_circuitLT {n w : Nat}
    (left right : Fin w → ThresholdCircuit n) (input : Fin n → Bool) :
    (circuitLT left right).eval input = true ↔
      binaryValue (fun i => (left i).eval input) <
        binaryValue (fun i => (right i).eval input) := by
  rw [circuitLT, eval_subst, Structured.Arithmetic.eval_unsignedLT]
  constructor <;> intro h
  · simpa only [Fin.append_left, Fin.append_right] using h
  · simpa only [Fin.append_left, Fin.append_right] using h

/-- Sign equality and equality of the two magnitude/denominator cross
products. -/
def equality {inputWidth k : Nat} (left right : Bits inputWidth k) :
    ThresholdCircuit inputWidth :=
  and2 (circuitEq left.sign right.sign)
    (andMany (fun q : Fin (outputWidth k) =>
      circuitEq
        (productBit left.magnitude right.denominator q)
        (productBit right.magnitude left.denominator q)))

/-- Exact signed order: negative/nonnegative is decided by the signs;
equal-sign inputs compare the two unsigned cross-product magnitudes in the
appropriate direction. -/
def less {inputWidth k : Nat} (left right : Bits inputWidth k) :
    ThresholdCircuit inputWidth :=
  let lr := fun q : Fin (outputWidth k) =>
    productBit left.magnitude right.denominator q
  let rl := fun q : Fin (outputWidth k) =>
    productBit right.magnitude left.denominator q
  or2 (and2 left.sign (.neg right.sign))
    (and2 (circuitEq left.sign right.sign)
      (or2 (and2 (.neg left.sign) (circuitLT lr rl))
        (and2 left.sign (circuitLT rl lr))))

/-- A bit bundle denotes a `BinaryRat` on a particular input. -/
def Represents {inputWidth k : Nat} (input : Fin inputWidth → Bool)
    (bits : Bits inputWidth k) (q : BinaryRat) : Prop :=
  bits.sign.eval input = decide (q.numerator < 0) ∧
  (∀ i, (bits.magnitude i).eval input = q.numerator.natAbs.testBit i) ∧
  ∀ i, (bits.denominator i).eval input = q.denominator.testBit i

private theorem value_eq_iff_sign_abs_cross (a b : BinaryRat) :
    (a.value : ℝ) = (b.value : ℝ) ↔
      decide (a.numerator < 0) = decide (b.numerator < 0) ∧
        a.numerator.natAbs * b.denominator =
          b.numerator.natAbs * a.denominator := by
  rw [BinaryRat.real_cast_value_eq_iff,
    TC0Investigation.Arithmetic.ClearedRat.value_eq_iff_crossMul_eq]
  cases ha : a.numerator with
  | ofNat av =>
      cases hb : b.numerator with
      | ofNat bv =>
          simp only [Int.natAbs_ofNat', Int.ofNat_lt, Nat.not_lt_zero,
            decide_false]
          change ((av : ℤ) * (b.denominator : ℤ) =
              (bv : ℤ) * (a.denominator : ℤ)) ↔
            (false = false ∧ av * b.denominator = bv * a.denominator)
          simp only [true_and]
          exact_mod_cast Iff.rfl
      | negSucc bv =>
          simp only [Int.natAbs_ofNat', Int.natAbs_negSucc, Int.ofNat_lt,
            Nat.not_lt_zero, decide_false, Int.negSucc_lt_zero, decide_true]
          change ((av : ℤ) * (b.denominator : ℤ) =
              Int.negSucc bv * (a.denominator : ℤ)) ↔
            (false = true ∧ av * b.denominator = (bv + 1) * a.denominator)
          simp only [Bool.false_eq_true, false_and, iff_false]
          intro h
          have hleft : 0 ≤ (av : ℤ) * (b.denominator : ℤ) :=
            mul_nonneg (by omega) (by exact_mod_cast b.positive.le)
          have hright : Int.negSucc bv * (a.denominator : ℤ) < 0 :=
            mul_neg_of_neg_of_pos (Int.negSucc_lt_zero bv)
              (by exact_mod_cast a.positive)
          omega
  | negSucc av =>
      cases hb : b.numerator with
      | ofNat bv =>
          simp only [Int.natAbs_ofNat', Int.natAbs_negSucc, Int.ofNat_lt,
            Nat.not_lt_zero, decide_false, Int.negSucc_lt_zero, decide_true]
          change (Int.negSucc av * (b.denominator : ℤ) =
              (bv : ℤ) * (a.denominator : ℤ)) ↔
            (true = false ∧ (av + 1) * b.denominator = bv * a.denominator)
          simp only [Bool.true_eq_false, false_and, iff_false]
          intro h
          have hleft : Int.negSucc av * (b.denominator : ℤ) < 0 :=
            mul_neg_of_neg_of_pos (Int.negSucc_lt_zero av)
              (by exact_mod_cast b.positive)
          have hright : 0 ≤ (bv : ℤ) * (a.denominator : ℤ) :=
            mul_nonneg (by omega) (by exact_mod_cast a.positive.le)
          omega
      | negSucc bv =>
          simp only [Int.natAbs_negSucc, Int.negSucc_lt_zero, decide_true]
          change (Int.negSucc av * (b.denominator : ℤ) =
              Int.negSucc bv * (a.denominator : ℤ)) ↔
            (True ∧
              av.succ * b.denominator = bv.succ * a.denominator)
          simp only [true_and]
          constructor <;> intro h
          · have h' : ((av.succ : Nat) : ℤ) * (b.denominator : ℤ) =
                ((bv.succ : Nat) : ℤ) * (a.denominator : ℤ) := by
              calc
                ((av.succ : Nat) : ℤ) * (b.denominator : ℤ) =
                    (- Int.negSucc av) * (b.denominator : ℤ) := by
                      congr 1 <;> omega
                _ = -(Int.negSucc av * (b.denominator : ℤ)) := by ring
                _ = -(Int.negSucc bv * (a.denominator : ℤ)) := by rw [h]
                _ = (- Int.negSucc bv) * (a.denominator : ℤ) := by ring
                _ = ((bv.succ : Nat) : ℤ) * (a.denominator : ℤ) := by
                      congr 1 <;> omega
            exact_mod_cast h'
          · have h' : ((av + 1) : ℤ) * (b.denominator : ℤ) =
                ((bv + 1) : ℤ) * (a.denominator : ℤ) := by exact_mod_cast h
            simpa only [Int.negSucc_eq, neg_mul, neg_inj] using h'

private theorem value_lt_iff_sign_abs_cross (a b : BinaryRat) :
    (a.value : ℝ) < (b.value : ℝ) ↔
      (decide (a.numerator < 0) = true ∧ decide (b.numerator < 0) = false) ∨
      (decide (a.numerator < 0) = decide (b.numerator < 0) ∧
        ((decide (a.numerator < 0) = false ∧
            a.numerator.natAbs * b.denominator <
              b.numerator.natAbs * a.denominator) ∨
         (decide (a.numerator < 0) = true ∧
            b.numerator.natAbs * a.denominator <
              a.numerator.natAbs * b.denominator))) := by
  rw [show ((a.value : ℝ) < (b.value : ℝ)) ↔ a.value < b.value by
    exact Rat.cast_lt, TC0Investigation.Arithmetic.ClearedRat.value_lt_iff_crossMul_lt]
  cases ha : a.numerator with
  | ofNat av =>
      cases hb : b.numerator with
      | ofNat bv =>
          simp [Int.natAbs_ofNat']
          omega
      | negSucc bv =>
          simp [Int.natAbs_ofNat']
          have hleft : 0 ≤ (av : ℤ) * (b.denominator : ℤ) :=
            mul_nonneg (by omega) (by exact_mod_cast b.positive.le)
          have hright : Int.negSucc bv * (a.denominator : ℤ) < 0 :=
            mul_neg_of_neg_of_pos (Int.negSucc_lt_zero bv)
              (by exact_mod_cast a.positive)
          omega
  | negSucc av =>
      cases hb : b.numerator with
      | ofNat bv =>
          simp [Int.natAbs_ofNat']
          have hleft : Int.negSucc av * (b.denominator : ℤ) < 0 :=
            mul_neg_of_neg_of_pos (Int.negSucc_lt_zero av)
              (by exact_mod_cast b.positive)
          have hright : 0 ≤ (bv : ℤ) * (a.denominator : ℤ) :=
            mul_nonneg (by omega) (by exact_mod_cast a.positive.le)
          omega
      | negSucc bv =>
          simp [Int.natAbs_ofNat']
          constructor <;> intro h
          · have h' : ((bv.succ : Nat) : ℤ) * (a.denominator : ℤ) <
                ((av.succ : Nat) : ℤ) * (b.denominator : ℤ) := by
              calc
                ((bv.succ : Nat) : ℤ) * (a.denominator : ℤ) =
                    (-Int.negSucc bv) * (a.denominator : ℤ) := by congr 1 <;> omega
                _ = -(Int.negSucc bv * (a.denominator : ℤ)) := by ring
                _ < -(Int.negSucc av * (b.denominator : ℤ)) := by exact neg_lt_neg h
                _ = (-Int.negSucc av) * (b.denominator : ℤ) := by ring
                _ = ((av.succ : Nat) : ℤ) * (b.denominator : ℤ) := by
                    congr 1 <;> omega
            exact_mod_cast h'
          · have h' : ((bv.succ : Nat) : ℤ) * (a.denominator : ℤ) <
                ((av.succ : Nat) : ℤ) * (b.denominator : ℤ) := by exact_mod_cast h
            calc
              Int.negSucc av * (b.denominator : ℤ) =
                  -(((av.succ : Nat) : ℤ) * (b.denominator : ℤ)) := by
                    have hav : Int.negSucc av = -((av.succ : Nat) : ℤ) := by omega
                    rw [hav]
                    ring
              _ < -(((bv.succ : Nat) : ℤ) * (a.denominator : ℤ)) := neg_lt_neg h'
              _ = Int.negSucc bv * (a.denominator : ℤ) := by
                    have hbv : Int.negSucc bv = -((bv.succ : Nat) : ℤ) := by omega
                    rw [hbv]
                    ring

/-- The concrete signed-rational source recognizes exact real strict order. -/
theorem eval_less_iff {inputWidth k : Nat}
    (left right : Bits inputWidth k) (input : Fin inputWidth → Bool)
    (a b : BinaryRat) (ha : Fits (operandWidth k) a)
    (hb : Fits (operandWidth k) b)
    (hleft : Represents input left a) (hright : Represents input right b) :
    (less left right).eval input = true ↔ (a.value : ℝ) < (b.value : ℝ) := by
  have hmagA := binaryValue_rationalBit_num a ha
  have hmagB := binaryValue_rationalBit_num b hb
  have hdenA := binaryValue_rationalBit_den a ha
  have hdenB := binaryValue_rationalBit_den b hb
  have hmA : binaryValue (fun i => (left.magnitude i).eval input) =
      a.numerator.natAbs := by
    rw [show (fun i => (left.magnitude i).eval input) =
      (fun i : Fin (operandWidth k) => a.numerator.natAbs.testBit i) by
        funext i; exact hleft.2.1 i]
    exact hmagA
  have hmB : binaryValue (fun i => (right.magnitude i).eval input) =
      b.numerator.natAbs := by
    rw [show (fun i => (right.magnitude i).eval input) =
      (fun i : Fin (operandWidth k) => b.numerator.natAbs.testBit i) by
        funext i; exact hright.2.1 i]
    exact hmagB
  have hdA : binaryValue (fun i => (left.denominator i).eval input) =
      a.denominator := by
    rw [show (fun i => (left.denominator i).eval input) =
      (fun i : Fin (operandWidth k) => a.denominator.testBit i) by
        funext i; exact hleft.2.2 i]
    exact hdenA
  have hdB : binaryValue (fun i => (right.denominator i).eval input) =
      b.denominator := by
    rw [show (fun i => (right.denominator i).eval input) =
      (fun i : Fin (operandWidth k) => b.denominator.testBit i) by
        funext i; exact hright.2.2 i]
    exact hdenB
  rw [less, eval_or2, eval_and2, eval_and2, eval_circuitEq, eval_or2,
    eval_and2, eval_circuitLT, eval_and2, eval_circuitLT,
    value_lt_iff_sign_abs_cross]
  simp only [productBits_value, hmA, hmB, hdA, hdB, hleft.1, hright.1,
    ThresholdCircuit.eval, Bool.not_eq_true_eq_eq_false]

/-- The concrete signed-rational source recognizes exact real equality.  The
only width premise is the ordinary representation invariant already supplied
by the normalized validator. -/
theorem eval_equality_iff {inputWidth k : Nat}
    (left right : Bits inputWidth k) (input : Fin inputWidth → Bool)
    (a b : BinaryRat) (ha : Fits (operandWidth k) a)
    (hb : Fits (operandWidth k) b)
    (hleft : Represents input left a) (hright : Represents input right b) :
    (equality left right).eval input = true ↔ (a.value : ℝ) = (b.value : ℝ) := by
  rw [equality, eval_and2, eval_circuitEq, eval_andMany]
  have hmagA := binaryValue_rationalBit_num a ha
  have hmagB := binaryValue_rationalBit_num b hb
  have hdenA := binaryValue_rationalBit_den a ha
  have hdenB := binaryValue_rationalBit_den b hb
  have hmA : binaryValue (fun i => (left.magnitude i).eval input) =
      a.numerator.natAbs := by
    rw [show (fun i => (left.magnitude i).eval input) =
      (fun i : Fin (operandWidth k) => a.numerator.natAbs.testBit i) by funext i; exact hleft.2.1 i]
    exact hmagA
  have hmB : binaryValue (fun i => (right.magnitude i).eval input) =
      b.numerator.natAbs := by
    rw [show (fun i => (right.magnitude i).eval input) =
      (fun i : Fin (operandWidth k) => b.numerator.natAbs.testBit i) by funext i; exact hright.2.1 i]
    exact hmagB
  have hdA : binaryValue (fun i => (left.denominator i).eval input) =
      a.denominator := by
    rw [show (fun i => (left.denominator i).eval input) =
      (fun i : Fin (operandWidth k) => a.denominator.testBit i) by funext i; exact hleft.2.2 i]
    exact hdenA
  have hdB : binaryValue (fun i => (right.denominator i).eval input) =
      b.denominator := by
    rw [show (fun i => (right.denominator i).eval input) =
      (fun i : Fin (operandWidth k) => b.denominator.testBit i) by funext i; exact hright.2.2 i]
    exact hdenB
  rw [value_eq_iff_sign_abs_cross]
  constructor
  · rintro ⟨hsign, hproducts⟩
    refine ⟨hleft.1 ▸ hright.1 ▸ hsign, ?_⟩
    have heq :
        (fun q : Fin (outputWidth k) =>
          (productBit left.magnitude right.denominator q).eval input) =
        (fun q : Fin (outputWidth k) =>
          (productBit right.magnitude left.denominator q).eval input) := by
      funext q
      exact (eval_circuitEq _ _ input).mp (hproducts q)
    have hv := congrArg binaryValue heq
    rw [productBits_value, productBits_value] at hv
    simpa [hmA, hmB, hdA, hdB] using hv
  · rintro ⟨hsign, hcross⟩
    constructor
    · simpa [hleft.1, hright.1] using hsign
    · intro q
      apply (eval_circuitEq _ _ input).mpr
      apply congrFun (binaryValue_injective (outputWidth k) ?_) q
      rw [productBits_value, productBits_value]
      simpa [hmA, hmB, hdA, hdB] using hcross


/-- Direct normalized-layout bits of one physical rational cell.  Every
leaf is the explicit arithmetic address `rank (wireAddress ...)`. -/
def ofRatCell {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (c : RatCell σ n (operandWidth k)) :
    Bits (Layout.width σ n k) k where
  sign := .input (Layout.rank (Layout.wireAddress order (.inr (.inl (c, .inl ())))))
  magnitude i := .input
    (Layout.rank (Layout.wireAddress order (.inr (.inl (c, .inr (.inl i))))))
  denominator i := .input
    (Layout.rank (Layout.wireAddress order (.inr (.inl (c, .inr (.inr i))))))

theorem represents_ofRatCell {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (operandWidth k))
    (bits : Fin (Layout.width σ n k) → Bool)
    (hrep : Layout.Represents order x bits)
    (c : RatCell σ n (operandWidth k)) :
    Represents bits (ofRatCell order c) (x.cell c) := by
  have hw := (Leaves.NormalizedWire.represents_iff_explicit order x bits).mp hrep
  refine ⟨?_, ?_, ?_⟩
  · change bits (Layout.rank (Layout.wireAddress order
      (.inr (.inl (c, .inl ()))))) = rationalBit (N := operandWidth k) (x.cell c) (.inl ())
    exact hw (.inr (.inl (c, .inl ())))
  · intro i
    change bits (Layout.rank (Layout.wireAddress order
      (.inr (.inl (c, .inr (.inl i)))))) =
        rationalBit (N := operandWidth k) (x.cell c) (.inr (.inl i))
    exact hw (.inr (.inl (c, .inr (.inl i))))
  · intro i
    change bits (Layout.rank (Layout.wireAddress order
      (.inr (.inl (c, .inr (.inr i)))))) =
        rationalBit (N := operandWidth k) (x.cell c) (.inr (.inr i))
    exact hw (.inr (.inl (c, .inr (.inr i))))

/-- Equality of two physical rational fields directly on normalized input
coordinates. -/
def normalizedCellEquality {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (left right : RatCell σ n (operandWidth k)) :
    ThresholdCircuit (Layout.width σ n k) :=
  equality (ofRatCell order left) (ofRatCell order right)

@[simp] theorem eval_normalizedCellEquality_iff {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (left right : RatCell σ n (operandWidth k))
    (x : FixedInput σ n (operandWidth k)) (hx : x.Valid)
    (bits : Fin (Layout.width σ n k) → Bool)
    (hrep : Layout.Represents order x bits) :
    (normalizedCellEquality order left right).eval bits = true ↔
      ((x.cell left).value : ℝ) = ((x.cell right).value : ℝ) := by
  rw [normalizedCellEquality]
  exact eval_equality_iff (ofRatCell order left) (ofRatCell order right) bits
    (x.cell left) (x.cell right) (x.cell_fits hx left) (x.cell_fits hx right)
    (represents_ofRatCell order x bits hrep left)
    (represents_ofRatCell order x bits hrep right)

/-- Strict order of two physical rational fields directly on normalized
input coordinates. -/
def normalizedCellLess {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (left right : RatCell σ n (operandWidth k)) :
    ThresholdCircuit (Layout.width σ n k) :=
  less (ofRatCell order left) (ofRatCell order right)

@[simp] theorem eval_normalizedCellLess_iff {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (left right : RatCell σ n (operandWidth k))
    (x : FixedInput σ n (operandWidth k)) (hx : x.Valid)
    (bits : Fin (Layout.width σ n k) → Bool)
    (hrep : Layout.Represents order x bits) :
    (normalizedCellLess order left right).eval bits = true ↔
      ((x.cell left).value : ℝ) < ((x.cell right).value : ℝ) := by
  rw [normalizedCellLess]
  exact eval_less_iff (ofRatCell order left) (ofRatCell order right) bits
    (x.cell left) (x.cell right) (x.cell_fits hx left) (x.cell_fits hx right)
    (represents_ofRatCell order x bits hrep left)
    (represents_ofRatCell order x bits hrep right)

/-- The actual legacy tagged-wire implementation for an arbitrary `ValueRef`.
This includes the query-time reference, whose bits are selected by its explicit
one-hot circuit. -/
def ofValueRef {σ : Vocabulary} {n k : Nat}
    (r : ValueRef σ n (operandWidth k)) :
    Bits (Fintype.card (Wire σ n (operandWidth k))) k where
  sign := refBitCircuit r (.inl ())
  magnitude i := refBitCircuit r (.inr (.inl i))
  denominator i := refBitCircuit r (.inr (.inr i))

theorem represents_ofValueRef {σ : Vocabulary} {n k : Nat}
    (x : FixedInput σ n (operandWidth k))
    (r : ValueRef σ n (operandWidth k)) :
    Represents x.wireBits (ofValueRef r) (x.refRat r) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eval_refBitCircuit_eq x r (.inl ())
  · intro i
    exact eval_refBitCircuit_eq x r (.inr (.inl i))
  · intro i
    exact eval_refBitCircuit_eq x r (.inr (.inr i))

/-- One concrete signed-rational equality source for arbitrary logical
references, including selected query time. -/
def valueRefEquality {σ : Vocabulary} {n k : Nat}
    (left right : ValueRef σ n (operandWidth k)) :
    ThresholdCircuit (Fintype.card (Wire σ n (operandWidth k))) :=
  equality (ofValueRef left) (ofValueRef right)

/-- Concrete strict order for arbitrary logical references. -/
def valueRefLess {σ : Vocabulary} {n k : Nat}
    (left right : ValueRef σ n (operandWidth k)) :
    ThresholdCircuit (Fintype.card (Wire σ n (operandWidth k))) :=
  less (ofValueRef left) (ofValueRef right)

@[simp] theorem eval_valueRefLess_iff {σ : Vocabulary} {n k : Nat}
    (left right : ValueRef σ n (operandWidth k))
    (x : FixedInput σ n (operandWidth k)) (hx : x.Valid) :
    (valueRefLess left right).eval x.wireBits = true ↔
      x.refValue left < x.refValue right := by
  simpa [valueRefLess, FixedInput.refValue] using
    eval_less_iff (ofValueRef left) (ofValueRef right) x.wireBits
      (x.refRat left) (x.refRat right)
      (x.refRat_fits hx left) (x.refRat_fits hx right)
      (represents_ofValueRef x left) (represents_ofValueRef x right)

@[simp] theorem eval_valueRefEquality_iff {σ : Vocabulary} {n k : Nat}
    (left right : ValueRef σ n (operandWidth k))
    (x : FixedInput σ n (operandWidth k)) (hx : x.Valid) :
    (valueRefEquality left right).eval x.wireBits = true ↔
      x.refValue left = x.refValue right := by
  simpa [valueRefEquality, FixedInput.refValue] using
    eval_equality_iff (ofValueRef left) (ofValueRef right) x.wireBits
      (x.refRat left) (x.refRat right)
      (x.refRat_fits hx left) (x.refRat_fits hx right)
      (represents_ofValueRef x left) (represents_ofValueRef x right)

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.SignedRationalSource
