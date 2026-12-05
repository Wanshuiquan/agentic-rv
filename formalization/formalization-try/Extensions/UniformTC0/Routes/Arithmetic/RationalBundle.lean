module

public import Extensions.UniformTC0.Routes.Arithmetic.SignedRationalSource
public import Extensions.Structured.Arithmetic.Addition

@[expose] public section

/-!
# Composable rational arithmetic bundles

A signed numerator is represented as the difference of two natural words.
This representation is closed under addition and multiplication using only
unsigned addition and the explicit uniform dyadic multiplication ports.
-/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.RationalBundle

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured
open RV.Extensions.Structured.Arithmetic
open DyadicExplicitMultiplication
open SignedRationalSource

noncomputable section

/-- A circuit-valued little-endian natural word. -/
structure Word (inputWidth width : Nat) where
  bit : Fin width → ThresholdCircuit inputWidth

def Word.value {inputWidth width : Nat} (input : Fin inputWidth → Bool)
    (word : Word inputWidth width) : Nat :=
  binaryValue (fun i => (word.bit i).eval input)

/-- Zero extension to one dyadic multiplier operand. -/
def Word.pad {inputWidth width : Nat} (k : Nat) (h : width ≤ operandWidth k)
    (word : Word inputWidth width) : Word inputWidth (operandWidth k) where
  bit i := if hi : i.val < width then word.bit ⟨i.val, hi⟩ else .const false

@[simp] theorem Word.eval_pad_bit {inputWidth width : Nat} (k : Nat)
    (h : width ≤ operandWidth k) (word : Word inputWidth width)
    (input : Fin inputWidth → Bool) (i : Fin (operandWidth k)) :
    ((word.pad k h).bit i).eval input =
      binaryPad (operandWidth k) (fun j => (word.bit j).eval input) i := by
  dsimp only [Word.pad, binaryPad]
  split <;> rfl

theorem Word.value_pad {inputWidth width : Nat} (k : Nat)
    (h : width ≤ operandWidth k) (word : Word inputWidth width)
    (input : Fin inputWidth → Bool) :
    (word.pad k h).value input = word.value input := by
  rw [Word.value, Word.value]
  simp_rw [Word.eval_pad_bit]
  exact binaryValue_pad h _

/-- Unsigned sum, with the exact output width of the existing addition
construction. -/
def Word.add {inputWidth a b : Nat} (left : Word inputWidth a)
    (right : Word inputWidth b) : Word inputWidth (additionWidth a b) where
  bit q := subst (Fin.append left.bit right.bit) (additionBit a b q)

theorem Word.value_add {inputWidth a b : Nat} (left : Word inputWidth a)
    (right : Word inputWidth b) (input : Fin inputWidth → Bool) :
    (left.add right).value input = left.value input + right.value input := by
  change binaryValue (fun q =>
      (subst (Fin.append left.bit right.bit) (additionBit a b q)).eval input) = _
  simp only [eval_subst]
  rw [additionBit_value, Word.value, Word.value]
  congr 1 <;> apply congrArg binaryValue <;> funext i
  · simp
  · exact congrArg (fun C => C.eval input) (Fin.append_right left.bit right.bit i)

/-- Unsigned product through the actual explicit uniform indexed port source. -/
def Word.mulDyadic {inputWidth k : Nat}
    (left right : Word inputWidth (operandWidth k)) :
    Word inputWidth (outputWidth k) where
  bit := productBit left.bit right.bit

theorem Word.value_mulDyadic {inputWidth k : Nat}
    (left right : Word inputWidth (operandWidth k))
    (input : Fin inputWidth → Bool) :
    (left.mulDyadic right).value input = left.value input * right.value input := by
  exact productBits_value left.bit right.bit input

/-- Pad two arbitrary words into the public dyadic operand width and multiply
them through `uniformPortCircuit`. -/
def Word.mulAt {inputWidth a b : Nat} (k : Nat)
    (ha : a ≤ operandWidth k) (hb : b ≤ operandWidth k)
    (left : Word inputWidth a) (right : Word inputWidth b) :
    Word inputWidth (outputWidth k) :=
  (left.pad k ha).mulDyadic (right.pad k hb)

theorem Word.value_mulAt {inputWidth a b : Nat} (k : Nat)
    (ha : a ≤ operandWidth k) (hb : b ≤ operandWidth k)
    (left : Word inputWidth a) (right : Word inputWidth b)
    (input : Fin inputWidth → Bool) :
    (left.mulAt k ha hb right).value input = left.value input * right.value input := by
  rw [Word.mulAt, Word.value_mulDyadic, Word.value_pad, Word.value_pad]

def Word.equal {inputWidth width : Nat} (left right : Word inputWidth width) :
    ThresholdCircuit inputWidth :=
  andMany fun i => circuitEq (left.bit i) (right.bit i)

@[simp] theorem Word.eval_equal {inputWidth width : Nat}
    (left right : Word inputWidth width) (input : Fin inputWidth → Bool) :
    (left.equal right).eval input = true ↔ left.value input = right.value input := by
  rw [Word.equal, eval_andMany]
  constructor
  · intro h
    apply congrArg binaryValue
    funext i
    exact (eval_circuitEq _ _ input).mp (h i)
  · intro h i
    apply (eval_circuitEq _ _ input).mpr
    exact congrFun (binaryValue_injective width h) i

def Word.less {inputWidth width : Nat} (left right : Word inputWidth width) :
    ThresholdCircuit inputWidth :=
  circuitLT left.bit right.bit

@[simp] theorem Word.eval_less {inputWidth width : Nat}
    (left right : Word inputWidth width) (input : Fin inputWidth → Bool) :
    (left.less right).eval input = true ↔ left.value input < right.value input :=
  eval_circuitLT left.bit right.bit input

/-- A rational bundle denotes `(positive - negative) / denominator`.  The
three widths are explicit so every intermediate-width budget remains visible
in the type. -/
structure Bundle (inputWidth positiveWidth negativeWidth denominatorWidth : Nat) where
  positive : Word inputWidth positiveWidth
  negative : Word inputWidth negativeWidth
  denominator : Word inputWidth denominatorWidth

def Bundle.Represents {inputWidth p n d : Nat}
    (input : Fin inputWidth → Bool) (bundle : Bundle inputWidth p n d)
    (value : ℝ) : Prop :=
  bundle.denominator.value input ≠ 0 ∧
  value = ((bundle.positive.value input : ℤ) - bundle.negative.value input) /
    (bundle.denominator.value input : ℝ)

/-- Embed the sign/magnitude normalized input representation into the
difference-of-naturals representation. -/
def Bundle.ofSignedBits {inputWidth k : Nat} (bits : SignedRationalSource.Bits inputWidth k) :
    Bundle inputWidth (operandWidth k) (operandWidth k) (operandWidth k) where
  positive.bit i := and2 (.neg bits.sign) (bits.magnitude i)
  negative.bit i := and2 bits.sign (bits.magnitude i)
  denominator.bit := bits.denominator

theorem Bundle.represents_ofSignedBits {inputWidth k : Nat}
    (bits : SignedRationalSource.Bits inputWidth k)
    (input : Fin inputWidth → Bool) (q : BinaryRat)
    (hf : Fits (operandWidth k) q)
    (hrep : SignedRationalSource.Represents input bits q) :
    (Bundle.ofSignedBits bits).Represents input (q.value : ℝ) := by
  have hm : binaryValue (fun i => (bits.magnitude i).eval input) =
      q.numerator.natAbs := by
    rw [show (fun i => (bits.magnitude i).eval input) =
      (fun i : Fin (operandWidth k) => q.numerator.natAbs.testBit i) by
        funext i; exact hrep.2.1 i]
    exact binaryValue_rationalBit_num q hf
  have hd : (Bundle.ofSignedBits bits).denominator.value input = q.denominator := by
    rw [Word.value]
    change binaryValue (fun i => (bits.denominator i).eval input) = _
    rw [show (fun i => (bits.denominator i).eval input) =
      (fun i : Fin (operandWidth k) => q.denominator.testBit i) by
        funext i; exact hrep.2.2 i]
    exact binaryValue_rationalBit_den q hf
  by_cases hs : q.numerator < 0
  · have hsign : bits.sign.eval input = true := by simpa [hs] using hrep.1
    have hp : (Bundle.ofSignedBits bits).positive.value input = 0 := by
      rw [Word.value]
      change binaryValue (fun i => (and2 (.neg bits.sign) (bits.magnitude i)).eval input) = 0
      rw [show (fun i => (and2 (.neg bits.sign) (bits.magnitude i)).eval input) =
          (fun _ : Fin (operandWidth k) => false) by
        funext i
        apply Bool.eq_iff_iff.mpr
        simp [ThresholdCircuit.eval, hsign]]
      simp [binaryValue]
    have hn : (Bundle.ofSignedBits bits).negative.value input = q.numerator.natAbs := by
      rw [Word.value]
      change binaryValue (fun i => (and2 bits.sign (bits.magnitude i)).eval input) = _
      rw [show (fun i => (and2 bits.sign (bits.magnitude i)).eval input) =
          (fun i => (bits.magnitude i).eval input) by
        funext i
        apply Bool.eq_iff_iff.mpr
        simp [ThresholdCircuit.eval, hsign]]
      exact hm
    refine ⟨by simpa [hd] using q.positive.ne', ?_⟩
    rw [hp, hn, hd]
    unfold BinaryRat.value
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    have hi : (q.numerator.natAbs : ℤ) = -q.numerator := by
      rw [Int.ofNat_natAbs_of_nonpos hs.le]
    have hiR : ((q.numerator.natAbs : ℤ) : ℝ) = -(q.numerator : ℝ) := by
      simpa using congrArg (fun z : ℤ => (z : ℝ)) hi
    have hiRN : (q.numerator.natAbs : ℝ) = -(q.numerator : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using hiR
    rw [hiRN]
    ring
  · have hsign : bits.sign.eval input = false := by simpa [hs] using hrep.1
    have hp : (Bundle.ofSignedBits bits).positive.value input = q.numerator.natAbs := by
      rw [Word.value]
      change binaryValue (fun i => (and2 (.neg bits.sign) (bits.magnitude i)).eval input) = _
      rw [show (fun i => (and2 (.neg bits.sign) (bits.magnitude i)).eval input) =
          (fun i => (bits.magnitude i).eval input) by
        funext i
        apply Bool.eq_iff_iff.mpr
        simp [ThresholdCircuit.eval, hsign]]
      exact hm
    have hn : (Bundle.ofSignedBits bits).negative.value input = 0 := by
      rw [Word.value]
      change binaryValue (fun i => (and2 bits.sign (bits.magnitude i)).eval input) = 0
      rw [show (fun i => (and2 bits.sign (bits.magnitude i)).eval input) =
          (fun _ : Fin (operandWidth k) => false) by
        funext i
        apply Bool.eq_iff_iff.mpr
        simp [ThresholdCircuit.eval, hsign]]
      simp [binaryValue]
    refine ⟨by simpa [hd] using q.positive.ne', ?_⟩
    rw [hp, hn, hd]
    unfold BinaryRat.value
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    have hi : (q.numerator.natAbs : ℤ) = q.numerator :=
      Int.ofNat_natAbs_of_nonneg (le_of_not_gt hs)
    have hiR : ((q.numerator.natAbs : ℤ) : ℝ) = (q.numerator : ℝ) := by
      exact congrArg (fun z : ℤ => (z : ℝ)) hi
    rw [hiR]
    ring

/-- Exact width of each signed-numerator side after one rational addition. -/
abbrev addNumeratorWidth (k : Nat) := additionWidth (outputWidth k) (outputWidth k)

/-- Addition of two bundles whose six fields fit the chosen dyadic operand
width. -/
def Bundle.addAt {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) :
    Bundle inputWidth (addNumeratorWidth k) (addNumeratorWidth k) (outputWidth k) where
  positive := (left.positive.mulAt k hp₁ hd₂ right.denominator).add
    (right.positive.mulAt k hp₂ hd₁ left.denominator)
  negative := (left.negative.mulAt k hn₁ hd₂ right.denominator).add
    (right.negative.mulAt k hn₂ hd₁ left.denominator)
  denominator := left.denominator.mulAt k hd₁ hd₂ right.denominator

/-- Exact width of each signed-numerator side after one rational
multiplication. -/
abbrev mulNumeratorWidth (k : Nat) := additionWidth (outputWidth k) (outputWidth k)

/-- Multiplication in difference-of-naturals form:
`(p₁-n₁)(p₂-n₂) = (p₁p₂+n₁n₂) - (p₁n₂+n₁p₂)`. -/
def Bundle.mulAt {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) :
    Bundle inputWidth (mulNumeratorWidth k) (mulNumeratorWidth k) (outputWidth k) where
  positive := (left.positive.mulAt k hp₁ hp₂ right.positive).add
    (left.negative.mulAt k hn₁ hn₂ right.negative)
  negative := (left.positive.mulAt k hp₁ hn₂ right.negative).add
    (left.negative.mulAt k hn₁ hp₂ right.positive)
  denominator := left.denominator.mulAt k hd₁ hd₂ right.denominator

/-- The two natural cross-multiplied sides used for exact signed comparison. -/
def Bundle.comparisonSidesAt {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) :
    Word inputWidth (addNumeratorWidth k) × Word inputWidth (addNumeratorWidth k) :=
  ((left.positive.mulAt k hp₁ hd₂ right.denominator).add
      (right.negative.mulAt k hn₂ hd₁ left.denominator),
   (left.negative.mulAt k hn₁ hd₂ right.denominator).add
      (right.positive.mulAt k hp₂ hd₁ left.denominator))

def Bundle.equalAt {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) : ThresholdCircuit inputWidth :=
  let sides := left.comparisonSidesAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right
  sides.1.equal sides.2

def Bundle.lessAt {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) : ThresholdCircuit inputWidth :=
  let sides := left.comparisonSidesAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right
  sides.1.less sides.2

theorem Bundle.comparisonSidesAt_values
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) (input : Fin inputWidth → Bool) :
    let sides := left.comparisonSidesAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right
    sides.1.value input =
        left.positive.value input * right.denominator.value input +
          right.negative.value input * left.denominator.value input ∧
      sides.2.value input =
        left.negative.value input * right.denominator.value input +
          right.positive.value input * left.denominator.value input := by
  simp [Bundle.comparisonSidesAt, Word.value_add, Word.value_mulAt]

@[simp] theorem Bundle.eval_equalAt_iff
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) (input : Fin inputWidth → Bool)
    (a b : ℝ) (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.equalAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).eval input = true ↔ a = b := by
  rcases ha with ⟨hda, ha⟩
  rcases hb with ⟨hdb, hb⟩
  rw [Bundle.equalAt, Word.eval_equal]
  have hs := Bundle.comparisonSidesAt_values k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂
    left right input
  dsimp only at hs
  rw [hs.1, hs.2, ha, hb]
  have hdaR : (left.denominator.value input : ℝ) ≠ 0 := by exact_mod_cast hda
  have hdbR : (right.denominator.value input : ℝ) ≠ 0 := by exact_mod_cast hdb
  push_cast
  field_simp
  constructor
  · intro h
    have h' := congrArg (fun z : Nat => (z : ℝ)) h
    push_cast at h'
    linarith
  · intro h
    apply Nat.cast_injective (R := ℝ)
    push_cast
    linarith

@[simp] theorem Bundle.eval_lessAt_iff
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) (input : Fin inputWidth → Bool)
    (a b : ℝ) (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.lessAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).eval input = true ↔ a < b := by
  rcases ha with ⟨hda, ha⟩
  rcases hb with ⟨hdb, hb⟩
  rw [Bundle.lessAt, Word.eval_less]
  have hs := Bundle.comparisonSidesAt_values k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂
    left right input
  dsimp only at hs
  rw [hs.1, hs.2, ha, hb]
  have hdaR : (0 : ℝ) < left.denominator.value input := by exact_mod_cast Nat.pos_of_ne_zero hda
  have hdbR : (0 : ℝ) < right.denominator.value input := by exact_mod_cast Nat.pos_of_ne_zero hdb
  rw [div_lt_div_iff₀ hdaR hdbR]
  push_cast
  ring_nf
  constructor
  · intro h
    have h' :
        ((left.positive.value input * right.denominator.value input +
          right.negative.value input * left.denominator.value input : Nat) : ℝ) <
        ((right.denominator.value input * left.negative.value input +
          left.denominator.value input * right.positive.value input : Nat) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  · intro h
    have h' :
        ((left.positive.value input * right.denominator.value input +
          right.negative.value input * left.denominator.value input : Nat) : ℝ) <
        ((right.denominator.value input * left.negative.value input +
          left.denominator.value input * right.positive.value input : Nat) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'

theorem Bundle.represents_addAt {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat}
    (k : Nat) (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂)
    (input : Fin inputWidth → Bool) (a b : ℝ)
    (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.addAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).Represents input (a + b) := by
  rcases ha with ⟨hda, ha⟩
  rcases hb with ⟨hdb, hb⟩
  constructor
  · change (left.denominator.mulAt k hd₁ hd₂ right.denominator).value input ≠ 0
    rw [Word.value_mulAt]
    exact Nat.mul_ne_zero hda hdb
  · dsimp only [Bundle.addAt, Bundle.Represents]
    simp only [Word.value_add, Word.value_mulAt]
    rw [ha, hb]
    push_cast
    field_simp
    ring

theorem Bundle.represents_mulAt {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat}
    (k : Nat) (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂)
    (input : Fin inputWidth → Bool) (a b : ℝ)
    (ha : left.Represents input a) (hb : right.Represents input b) :
    (left.mulAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).Represents input (a * b) := by
  rcases ha with ⟨hda, ha⟩
  rcases hb with ⟨hdb, hb⟩
  constructor
  · change (left.denominator.mulAt k hd₁ hd₂ right.denominator).value input ≠ 0
    rw [Word.value_mulAt]
    exact Nat.mul_ne_zero hda hdb
  · dsimp only [Bundle.mulAt, Bundle.Represents]
    simp only [Word.value_add, Word.value_mulAt]
    rw [ha, hb]
    push_cast
    field_simp
    ring

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.RationalBundle
