module

public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSource

@[expose] public section

/-!
# Numeric descriptors and bounds for the uniform rational polynomial source

The descriptor in this file contains no circuits.  It is therefore suitable
for the timed query machine: at every binary node it records the common
next-power-of-two operand width, the zero padding of all six incoming fields,
and the three resulting field widths.
-/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.PolynomialSource

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured
open RV.Extensions.Structured.Arithmetic
open DyadicExplicitMultiplication
open DyadicExplicitUniformIndexed
open RationalBundle

noncomputable section

/-- The three widths of a packed rational, without any circuit payload. -/
structure Shape where
  positiveWidth : Nat
  negativeWidth : Nat
  denominatorWidth : Nat
  deriving DecidableEq, Repr

def Packed.shape {inputWidth : Nat} (p : Packed inputWidth) : Shape :=
  ⟨p.positiveWidth, p.negativeWidth, p.denominatorWidth⟩

def Shape.maxWidth (s : Shape) : Nat :=
  max (max s.positiveWidth s.negativeWidth) s.denominatorWidth

/-- Exponent of the common power-of-two operand width at a binary node. -/
def Shape.binaryExponent (left right : Shape) : Nat :=
  (max left.maxWidth right.maxWidth + 1).log2 + 1

def Shape.operand (left right : Shape) : Nat :=
  operandWidth (left.binaryExponent right)

/-- Amount of zero padding applied to the six incoming words. -/
structure BinaryPadding where
  leftPositive : Nat
  leftNegative : Nat
  leftDenominator : Nat
  rightPositive : Nat
  rightNegative : Nat
  rightDenominator : Nat
  deriving DecidableEq, Repr

def Shape.padding (left right : Shape) : BinaryPadding :=
  let w := left.operand right
  ⟨w - left.positiveWidth, w - left.negativeWidth, w - left.denominatorWidth,
    w - right.positiveWidth, w - right.negativeWidth, w - right.denominatorWidth⟩

def Shape.add (left right : Shape) : Shape :=
  let k := left.binaryExponent right
  ⟨addNumeratorWidth k, addNumeratorWidth k, outputWidth k⟩

def Shape.mul (left right : Shape) : Shape :=
  let k := left.binaryExponent right
  ⟨mulNumeratorWidth k, mulNumeratorWidth k, outputWidth k⟩

def Shape.neg (source : Shape) : Shape :=
  ⟨source.negativeWidth, source.positiveWidth, source.denominatorWidth⟩

def Shape.sub (left right : Shape) : Shape := left.add right.neg

@[simp] theorem shape_binaryExponent {inputWidth : Nat}
    (left right : Packed inputWidth) :
    left.shape.binaryExponent right.shape = binaryExponent left right := by
  rfl

@[simp] theorem shape_add {inputWidth : Nat} (left right : Packed inputWidth) :
    (left.add right).shape = left.shape.add right.shape := by
  rfl

@[simp] theorem shape_mul {inputWidth : Nat} (left right : Packed inputWidth) :
    (left.mul right).shape = left.shape.mul right.shape := by
  rfl

@[simp] theorem shape_neg {inputWidth : Nat} (source : Packed inputWidth) :
    source.neg.shape = source.shape.neg := by
  rfl

@[simp] theorem shape_sub {inputWidth : Nat} (left right : Packed inputWidth) :
    (left.sub right).shape = left.shape.sub right.shape := by
  rfl

/-- Pure width recursion for a polynomial syntax tree. -/
def shapeCompile {V : Type} (variableShape : V → Shape)
    (constantShape : ℚ → Shape) : Poly V → Shape
  | .var v => variableShape v
  | .const q => constantShape q
  | .add p q => (shapeCompile variableShape constantShape p).add
      (shapeCompile variableShape constantShape q)
  | .sub p q => (shapeCompile variableShape constantShape p).sub
      (shapeCompile variableShape constantShape q)
  | .mul p q => (shapeCompile variableShape constantShape p).mul
      (shapeCompile variableShape constantShape q)

theorem shape_compile {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth)
    (constantSource : ℚ → Packed inputWidth) (p : Poly V) :
    (compile variableSource constantSource p).shape =
      shapeCompile (fun v => (variableSource v).shape)
        (fun q => (constantSource q).shape) p := by
  induction p <;> simp [compile, shapeCompile, *]

def valueRefShape (k : Nat) : Shape :=
  ⟨operandWidth k, operandWidth k, operandWidth k⟩

def constantShape (q : ℚ) : Shape := valueRefShape (constantExponent q)

@[simp] theorem shape_ofValueRef {σ : Vocabulary} {n k : Nat}
    (r : ValueRef σ n (operandWidth k)) :
    (ofValueRef r).shape = valueRefShape k := by
  rfl

@[simp] theorem shape_constant (inputWidth : Nat) (q : ℚ) :
    (constant inputWidth q).shape = constantShape q := by
  rfl

theorem shape_compileConcrete {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (p : Poly V) :
    (compile variableSource (constant inputWidth) p).shape =
      shapeCompile (fun v => (variableSource v).shape) constantShape p := by
  simpa only [shape_constant] using
    shape_compile variableSource (constant inputWidth) p

/-- Every incoming field fits the power-of-two operand selected by the pure
descriptor.  These are exactly the six padding side conditions used by the
circuit construction. -/
theorem Shape.fields_le_operand_left (left right : Shape) :
    left.positiveWidth ≤ left.operand right ∧
    left.negativeWidth ≤ left.operand right ∧
    left.denominatorWidth ≤ left.operand right := by
  let M := max left.maxWidth right.maxWidth
  have hpow : M + 1 < 2 ^ ((M + 1).log2 + 1) :=
    @Nat.lt_log2_self (M + 1)
  have hp : left.positiveWidth ≤ M := by
    dsimp only [M, Shape.maxWidth]
    omega
  have hn : left.negativeWidth ≤ M := by
    dsimp only [M, Shape.maxWidth]
    omega
  have hd : left.denominatorWidth ≤ M := by
    dsimp only [M, Shape.maxWidth]
    omega
  change left.positiveWidth ≤ 2 ^ ((M + 1).log2 + 1) ∧
    left.negativeWidth ≤ 2 ^ ((M + 1).log2 + 1) ∧
    left.denominatorWidth ≤ 2 ^ ((M + 1).log2 + 1)
  omega

theorem Shape.fields_le_operand_right (left right : Shape) :
    right.positiveWidth ≤ left.operand right ∧
    right.negativeWidth ≤ left.operand right ∧
    right.denominatorWidth ≤ left.operand right := by
  let M := max left.maxWidth right.maxWidth
  have hpow : M + 1 < 2 ^ ((M + 1).log2 + 1) :=
    @Nat.lt_log2_self (M + 1)
  have hp : right.positiveWidth ≤ M := by
    dsimp only [M, Shape.maxWidth]
    omega
  have hn : right.negativeWidth ≤ M := by
    dsimp only [M, Shape.maxWidth]
    omega
  have hd : right.denominatorWidth ≤ M := by
    dsimp only [M, Shape.maxWidth]
    omega
  change right.positiveWidth ≤ 2 ^ ((M + 1).log2 + 1) ∧
    right.negativeWidth ≤ 2 ^ ((M + 1).log2 + 1) ∧
    right.denominatorWidth ≤ 2 ^ ((M + 1).log2 + 1)
  omega

/-- Descriptor-level reconstruction of each padded width. -/
theorem Shape.padding_spec (left right : Shape) :
    left.positiveWidth + (left.padding right).leftPositive = left.operand right ∧
    left.negativeWidth + (left.padding right).leftNegative = left.operand right ∧
    left.denominatorWidth + (left.padding right).leftDenominator = left.operand right ∧
    right.positiveWidth + (left.padding right).rightPositive = left.operand right ∧
    right.negativeWidth + (left.padding right).rightNegative = left.operand right ∧
    right.denominatorWidth + (left.padding right).rightDenominator = left.operand right := by
  have hl := left.fields_le_operand_left right
  have hr := left.fields_le_operand_right right
  simp only [Shape.padding]
  omega

/-! ## Formula-depth bounds -/

def WordDepthLe {inputWidth width : Nat} (word : Word inputWidth width)
    (d : Nat) : Prop :=
  ∀ i, (word.bit i).depth ≤ d

def BundleDepthLe {inputWidth p n d : Nat} (bundle : Bundle inputWidth p n d)
    (bound : Nat) : Prop :=
  WordDepthLe bundle.positive bound ∧ WordDepthLe bundle.negative bound ∧
    WordDepthLe bundle.denominator bound

def PackedDepthLe {inputWidth : Nat} (packed : Packed inputWidth)
    (bound : Nat) : Prop := BundleDepthLe packed.bundle bound

theorem WordDepthLe.mono {inputWidth width a b : Nat}
    {word : Word inputWidth width} (h : WordDepthLe word a) (hab : a ≤ b) :
    WordDepthLe word b := fun i => (h i).trans hab

theorem PackedDepthLe.mono {inputWidth a b : Nat} {packed : Packed inputWidth}
    (h : PackedDepthLe packed a) (hab : a ≤ b) : PackedDepthLe packed b :=
  ⟨h.1.mono hab, h.2.1.mono hab, h.2.2.mono hab⟩

theorem Word.depth_pad {inputWidth width : Nat} (k : Nat)
    (h : width ≤ operandWidth k) (word : Word inputWidth width) {d : Nat}
    (hw : WordDepthLe word d) : WordDepthLe (word.pad k h) d := by
  unfold WordDepthLe
  intro i
  simp only [Word.pad]
  split
  · exact hw _
  · simp [ThresholdCircuit.depth]

theorem Word.depth_mulAt {inputWidth a b : Nat} (k : Nat)
    (ha : a ≤ operandWidth k) (hb : b ≤ operandWidth k)
    (left : Word inputWidth a) (right : Word inputWidth b) {d : Nat}
    (hl : WordDepthLe left d) (hr : WordDepthLe right d) :
    WordDepthLe (left.mulAt k ha hb right) (12 + d) := by
  unfold WordDepthLe
  intro q
  change (SignedRationalSource.productBit
    (left.pad k ha).bit (right.pad k hb).bit q).depth ≤ 12 + d
  unfold SignedRationalSource.productBit
  apply (depth_subst_le _ _ d ?_).trans
  · simpa [Nat.add_comm] using
      Nat.add_le_add_right (depth_uniformBit_le k q) d
  · intro i
    exact Fin.addCases
      (fun j => by simpa only [SignedRationalSource.multiplierFeed, Fin.append_left]
        using Word.depth_pad k ha left hl j)
      (fun j => by simpa only [SignedRationalSource.multiplierFeed, Fin.append_right]
        using Word.depth_pad k hb right hr j) i

theorem Word.depth_add {inputWidth a b : Nat}
    (left : Word inputWidth a) (right : Word inputWidth b) {d : Nat}
    (hl : WordDepthLe left d) (hr : WordDepthLe right d) :
    WordDepthLe (left.add right) (11 + d) := by
  unfold WordDepthLe
  intro q
  change (subst (Fin.append left.bit right.bit) (additionBit a b q)).depth ≤ 11 + d
  apply (depth_subst_le _ _ d ?_).trans
  · simpa [Nat.add_comm] using Nat.add_le_add_right (depth_additionBit_le a b q) d
  · intro i
    exact Fin.addCases
      (fun j => by simpa only [Fin.append_left] using hl j)
      (fun j => by simpa only [Fin.append_right] using hr j) i

theorem Word.depth_equal {inputWidth width : Nat}
    (left right : Word inputWidth width) {d : Nat}
    (hl : WordDepthLe left d) (hr : WordDepthLe right d) :
    (left.equal right).depth ≤ 4 + d := by
  rw [Word.equal, depth_andMany]
  have hs : Finset.univ.sup
      (fun i => (SignedRationalSource.circuitEq (left.bit i) (right.bit i)).depth) ≤
      3 + d := by
    apply Finset.sup_le
    intro i _
    unfold SignedRationalSource.circuitEq
    exact (depth_or2_le _ _).trans <| by
      have hli := hl i
      have hri := hr i
      have hll := depth_and2_le (left.bit i) (right.bit i)
      have hrr := depth_and2_le (.neg (left.bit i)) (.neg (right.bit i))
      simp only [ThresholdCircuit.depth] at hrr
      omega
  omega

theorem Word.depth_less {inputWidth width : Nat}
    (left right : Word inputWidth width) {d : Nat}
    (hl : WordDepthLe left d) (hr : WordDepthLe right d) :
    (left.less right).depth ≤ 6 + d := by
  unfold Word.less SignedRationalSource.circuitLT
  apply (depth_subst_le _ _ d ?_).trans
  · simpa using Nat.add_le_add_right
      (depth_unsignedLT_le (fun i : Fin width => i.castAdd width)
        (fun i : Fin width => i.natAdd width)) d
  · intro i
    exact Fin.addCases
      (fun j => by simpa only [Fin.append_left] using hl j)
      (fun j => by simpa only [Fin.append_right] using hr j) i

theorem Bundle.depth_addAt
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) {d : Nat}
    (hl : BundleDepthLe left d) (hr : BundleDepthLe right d) :
    BundleDepthLe (left.addAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right) (23 + d) := by
  rcases hl with ⟨hlp, hln, hld⟩
  rcases hr with ⟨hrp, hrn, hrd⟩
  constructor
  · exact (Word.depth_add _ _ (Word.depth_mulAt k hp₁ hd₂ _ _ hlp hrd)
      (Word.depth_mulAt k hp₂ hd₁ _ _ hrp hld)).mono (by omega)
  constructor
  · exact (Word.depth_add _ _ (Word.depth_mulAt k hn₁ hd₂ _ _ hln hrd)
      (Word.depth_mulAt k hn₂ hd₁ _ _ hrn hld)).mono (by omega)
  · exact (Word.depth_mulAt k hd₁ hd₂ _ _ hld hrd).mono (by omega)

theorem Bundle.depth_mulAt
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) {d : Nat}
    (hl : BundleDepthLe left d) (hr : BundleDepthLe right d) :
    BundleDepthLe (left.mulAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right) (23 + d) := by
  rcases hl with ⟨hlp, hln, hld⟩
  rcases hr with ⟨hrp, hrn, hrd⟩
  constructor
  · exact (Word.depth_add _ _ (Word.depth_mulAt k hp₁ hp₂ _ _ hlp hrp)
      (Word.depth_mulAt k hn₁ hn₂ _ _ hln hrn)).mono (by omega)
  constructor
  · exact (Word.depth_add _ _ (Word.depth_mulAt k hp₁ hn₂ _ _ hlp hrn)
      (Word.depth_mulAt k hn₁ hp₂ _ _ hln hrp)).mono (by omega)
  · exact (Word.depth_mulAt k hd₁ hd₂ _ _ hld hrd).mono (by omega)

theorem Packed.depth_add {inputWidth : Nat} (left right : Packed inputWidth)
    {d : Nat} (hl : PackedDepthLe left d) (hr : PackedDepthLe right d) :
    PackedDepthLe (left.add right) (23 + d) := by
  unfold Packed.add PackedDepthLe
  dsimp only
  exact Bundle.depth_addAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hl hr

theorem Packed.depth_mul {inputWidth : Nat} (left right : Packed inputWidth)
    {d : Nat} (hl : PackedDepthLe left d) (hr : PackedDepthLe right d) :
    PackedDepthLe (left.mul right) (23 + d) := by
  unfold Packed.mul PackedDepthLe
  dsimp only
  exact Bundle.depth_mulAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hl hr

theorem Packed.depth_neg {inputWidth : Nat} (source : Packed inputWidth)
    {d : Nat} (h : PackedDepthLe source d) : PackedDepthLe source.neg d := by
  exact ⟨h.2.1, h.1, h.2.2⟩

theorem Packed.depth_sub {inputWidth : Nat} (left right : Packed inputWidth)
    {d : Nat} (hl : PackedDepthLe left d) (hr : PackedDepthLe right d) :
    PackedDepthLe (left.sub right) (23 + d) :=
  Packed.depth_add left right.neg hl (Packed.depth_neg right hr)

/-- Formula-fixed depth cost of compiling one polynomial. -/
def polyDepth {V : Type} (variableDepth : V → Nat) : Poly V → Nat
  | .var v => variableDepth v
  | .const _ => 2
  | .add p q | .sub p q | .mul p q =>
      23 + max (polyDepth variableDepth p) (polyDepth variableDepth q)

theorem depth_constant (inputWidth : Nat) (q : ℚ) :
    PackedDepthLe (constant inputWidth q) 2 := by
  unfold PackedDepthLe constant ofSignedBits Bundle.ofSignedBits BundleDepthLe
    WordDepthLe
  dsimp only [constantBits]
  constructor
  · intro i
    exact (depth_and2_le _ _).trans (by simp [ThresholdCircuit.depth])
  constructor
  · intro i
    exact (depth_and2_le _ _).trans (by simp [ThresholdCircuit.depth])
  · intro i; simp [ThresholdCircuit.depth]

theorem depth_compile {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableDepth : V → Nat)
    (hvar : ∀ v, PackedDepthLe (variableSource v) (variableDepth v))
    (p : Poly V) :
    PackedDepthLe (compile variableSource (constant inputWidth) p)
      (polyDepth variableDepth p) := by
  induction p with
  | var v => exact hvar v
  | const q => exact depth_constant inputWidth q
  | add p q hp hq =>
      exact Packed.depth_add _ _ (hp.mono (Nat.le_max_left _ _))
        (hq.mono (Nat.le_max_right _ _))
  | sub p q hp hq =>
      exact Packed.depth_sub _ _ (hp.mono (Nat.le_max_left _ _))
        (hq.mono (Nat.le_max_right _ _))
  | mul p q hp hq =>
      exact Packed.depth_mul _ _ (hp.mono (Nat.le_max_left _ _))
        (hq.mono (Nat.le_max_right _ _))

theorem depth_ofValueRef {σ : Vocabulary} {n k : Nat}
    (r : ValueRef σ n (operandWidth k)) : PackedDepthLe (ofValueRef r) 4 := by
  unfold PackedDepthLe ofValueRef ofSignedBits BundleDepthLe WordDepthLe
  constructor
  · intro i
    change (Structured.componentBitCircuit r .positive i).depth ≤ 4
    exact Structured.depth_componentBitCircuit_le r .positive i
  constructor
  · intro i
    change (Structured.componentBitCircuit r .negative i).depth ≤ 4
    exact Structured.depth_componentBitCircuit_le r .negative i
  · intro i
    exact (Structured.depth_refBitCircuit_le r _).trans (by omega)

def atomDepth {V : Type} (variableDepth : V → Nat) : ArithAtom V → Nat
  | .eq p q | .ne p q => 28 + max (polyDepth variableDepth p) (polyDepth variableDepth q)
  | .lt p q | .le p q | .gt p q | .ge p q =>
      30 + max (polyDepth variableDepth p) (polyDepth variableDepth q)

theorem Bundle.depth_comparisonSidesAt
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) {d : Nat}
    (hl : BundleDepthLe left d) (hr : BundleDepthLe right d) :
    WordDepthLe
        (left.comparisonSidesAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).1 (23 + d) ∧
      WordDepthLe
        (left.comparisonSidesAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).2 (23 + d) := by
  rcases hl with ⟨hlp, hln, hld⟩
  rcases hr with ⟨hrp, hrn, hrd⟩
  constructor
  · exact (Word.depth_add _ _ (Word.depth_mulAt k hp₁ hd₂ _ _ hlp hrd)
      (Word.depth_mulAt k hn₂ hd₁ _ _ hrn hld)).mono (by omega)
  · exact (Word.depth_add _ _ (Word.depth_mulAt k hn₁ hd₂ _ _ hln hrd)
      (Word.depth_mulAt k hp₂ hd₁ _ _ hrp hld)).mono (by omega)

theorem Packed.depth_equal {inputWidth : Nat} (left right : Packed inputWidth)
    {d : Nat} (hl : PackedDepthLe left d) (hr : PackedDepthLe right d) :
    (left.equal right).depth ≤ 27 + d := by
  unfold Packed.equal
  let sides := left.bundle.comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 right.bundle
  have hs := Bundle.depth_comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hl hr
  change (sides.1.equal sides.2).depth ≤ _
  exact (Word.depth_equal sides.1 sides.2 hs.1 hs.2).trans (by omega)

theorem Packed.depth_less {inputWidth : Nat} (left right : Packed inputWidth)
    {d : Nat} (hl : PackedDepthLe left d) (hr : PackedDepthLe right d) :
    (left.less right).depth ≤ 29 + d := by
  unfold Packed.less
  let sides := left.bundle.comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 right.bundle
  have hs := Bundle.depth_comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hl hr
  change (sides.1.less sides.2).depth ≤ _
  exact (Word.depth_less sides.1 sides.2 hs.1 hs.2).trans (by omega)

theorem depth_compileAtomConcrete {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableDepth : V → Nat)
    (hvar : ∀ v, PackedDepthLe (variableSource v) (variableDepth v))
    (atom : ArithAtom V) :
    (compileAtomConcrete variableSource atom).depth ≤ atomDepth variableDepth atom := by
  cases atom with
  | eq p q =>
      simp only [compileAtomConcrete, compileAtom, atomDepth]
      exact (Packed.depth_equal _ _
        ((depth_compile variableSource variableDepth hvar p).mono (Nat.le_max_left _ _))
        ((depth_compile variableSource variableDepth hvar q).mono (Nat.le_max_right _ _))).trans
          (by omega)
  | ne p q =>
      change 1 + ((compile variableSource (constant inputWidth) p).equal
        (compile variableSource (constant inputWidth) q)).depth ≤ _
      have h := Packed.depth_equal _ _
        ((depth_compile variableSource variableDepth hvar p).mono (Nat.le_max_left _ _))
        ((depth_compile variableSource variableDepth hvar q).mono (Nat.le_max_right _ _))
      simp only [atomDepth]
      exact (Nat.add_le_add_left h 1).trans (by omega)
  | lt p q =>
      simp only [compileAtomConcrete, compileAtom, atomDepth]
      exact (Packed.depth_less _ _
        ((depth_compile variableSource variableDepth hvar p).mono (Nat.le_max_left _ _))
        ((depth_compile variableSource variableDepth hvar q).mono (Nat.le_max_right _ _))).trans
          (by omega)
  | le p q =>
      change 1 + ((compile variableSource (constant inputWidth) q).less
        (compile variableSource (constant inputWidth) p)).depth ≤ _
      have h := Packed.depth_less _ _
        ((depth_compile variableSource variableDepth hvar q).mono (Nat.le_max_right _ _))
        ((depth_compile variableSource variableDepth hvar p).mono (Nat.le_max_left _ _))
      simp only [atomDepth]
      exact (Nat.add_le_add_left h 1).trans (by omega)
  | gt p q =>
      simp only [compileAtomConcrete, compileAtom, atomDepth]
      exact (Packed.depth_less _ _
        ((depth_compile variableSource variableDepth hvar q).mono (Nat.le_max_right _ _))
        ((depth_compile variableSource variableDepth hvar p).mono (Nat.le_max_left _ _))).trans
          (by omega)
  | ge p q =>
      change 1 + ((compile variableSource (constant inputWidth) p).less
        (compile variableSource (constant inputWidth) q)).depth ≤ _
      have h := Packed.depth_less _ _
        ((depth_compile variableSource variableDepth hvar p).mono (Nat.le_max_left _ _))
        ((depth_compile variableSource variableDepth hvar q).mono (Nat.le_max_right _ _))
      simp only [atomDepth]
      exact (Nat.add_le_add_left h 1).trans (by omega)

theorem depth_compileAtomValueRef {σ : Vocabulary} {n k : Nat}
    (atom : ArithAtom (ValueRef σ n (operandWidth k))) :
    (compileAtomConcrete (fun r => ofValueRef r) atom).depth ≤
      atomDepth (fun _ => 4) atom :=
  depth_compileAtomConcrete (fun r => ofValueRef r) (fun _ => 4)
    depth_ofValueRef atom

/-! ## Explicit formula-size bounds -/

def WordSizeLe {inputWidth width : Nat} (word : Word inputWidth width)
    (bound : Nat) : Prop := ∀ i, (word.bit i).size ≤ bound

def BundleSizeLe {inputWidth p n d : Nat} (bundle : Bundle inputWidth p n d)
    (bound : Nat) : Prop :=
  WordSizeLe bundle.positive bound ∧ WordSizeLe bundle.negative bound ∧
    WordSizeLe bundle.denominator bound

def PackedSizeLe {inputWidth : Nat} (packed : Packed inputWidth)
    (bound : Nat) : Prop := BundleSizeLe packed.bundle bound

theorem PackedSizeLe.mono {inputWidth B C : Nat} {packed : Packed inputWidth}
    (h : PackedSizeLe packed B) (hBC : B ≤ C) : PackedSizeLe packed C :=
  ⟨fun i => (h.1 i).trans hBC, fun i => (h.2.1 i).trans hBC,
    fun i => (h.2.2 i).trans hBC⟩

theorem Word.size_pad {inputWidth width : Nat} (k : Nat)
    (h : width ≤ operandWidth k) (word : Word inputWidth width) {B : Nat}
    (hB : 1 ≤ B) (hw : WordSizeLe word B) : WordSizeLe (word.pad k h) B := by
  intro i
  simp only [Word.pad]
  split
  · exact hw _
  · simpa [ThresholdCircuit.size] using hB

theorem Word.size_mulAt {inputWidth a b : Nat} (k : Nat)
    (ha : a ≤ operandWidth k) (hb : b ≤ operandWidth k)
    (left : Word inputWidth a) (right : Word inputWidth b) {B : Nat}
    (hB : 1 ≤ B) (hl : WordSizeLe left B) (hr : WordSizeLe right B) :
    WordSizeLe (left.mulAt k ha hb right) (uniformSourceBudget k * B) := by
  intro q
  change (subst (SignedRationalSource.multiplierFeed
    (left.pad k ha).bit (right.pad k hb).bit) (uniformBit k q)).size ≤ _
  apply (size_subst_le _ _ B hB ?_).trans
  · exact Nat.mul_le_mul_right B (size_uniformBit_le k q)
  · intro i
    exact Fin.addCases
      (fun j => by simpa only [SignedRationalSource.multiplierFeed, Fin.append_left]
        using Word.size_pad k ha left hB hl j)
      (fun j => by simpa only [SignedRationalSource.multiplierFeed, Fin.append_right]
        using Word.size_pad k hb right hB hr j) i

theorem Word.size_add {inputWidth a b : Nat}
    (left : Word inputWidth a) (right : Word inputWidth b) {B : Nat}
    (hB : 1 ≤ B) (hl : WordSizeLe left B) (hr : WordSizeLe right B) :
    WordSizeLe (left.add right) (additionBudget a b * B) := by
  intro q
  change (subst (Fin.append left.bit right.bit) (additionBit a b q)).size ≤ _
  apply (size_subst_le _ _ B hB ?_).trans
  · exact Nat.mul_le_mul_right B (size_additionBit_le a b q)
  · intro i
    exact Fin.addCases
      (fun j => by simpa only [Fin.append_left] using hl j)
      (fun j => by simpa only [Fin.append_right] using hr j) i

/-- Per-field size multiplier of one rational binary node. -/
def binarySizeFactor (k : Nat) : Nat :=
  additionBudget (outputWidth k) (outputWidth k) * uniformSourceBudget k

theorem one_le_uniformSourceBudget (k : Nat) : 1 ≤ uniformSourceBudget k := by
  unfold uniformSourceBudget outputZeroBudget outputBitBudget localTableBudget
  omega

theorem one_le_additionBudget (a b : Nat) : 1 ≤ additionBudget a b := by
  unfold additionBudget
  omega

theorem Bundle.size_addAt
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) {B : Nat}
    (hB : 1 ≤ B) (hl : BundleSizeLe left B) (hr : BundleSizeLe right B) :
    BundleSizeLe (left.addAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right)
      (binarySizeFactor k * B) := by
  unfold Bundle.addAt
  rcases hl with ⟨hlp, hln, hld⟩
  rcases hr with ⟨hrp, hrn, hrd⟩
  have hmul : 1 ≤ uniformSourceBudget k * B :=
    Nat.mul_pos (one_le_uniformSourceBudget k) hB
  constructor
  · simpa [binarySizeFactor, Nat.mul_assoc] using
      Word.size_add _ _ hmul
        (Word.size_mulAt k hp₁ hd₂ _ _ hB hlp hrd)
        (Word.size_mulAt k hp₂ hd₁ _ _ hB hrp hld)
  constructor
  · simpa [binarySizeFactor, Nat.mul_assoc] using
      Word.size_add _ _ hmul
        (Word.size_mulAt k hn₁ hd₂ _ _ hB hln hrd)
        (Word.size_mulAt k hn₂ hd₁ _ _ hB hrn hld)
  · have hd := Word.size_mulAt k hd₁ hd₂ _ _ hB hld hrd
    intro i
    have hi := hd i
    unfold binarySizeFactor
    have ha := one_le_additionBudget (outputWidth k) (outputWidth k)
    simpa [Nat.mul_assoc] using hi.trans (Nat.le_mul_of_pos_left _ ha)

theorem Bundle.size_mulAt
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) {B : Nat}
    (hB : 1 ≤ B) (hl : BundleSizeLe left B) (hr : BundleSizeLe right B) :
    BundleSizeLe (left.mulAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right)
      (binarySizeFactor k * B) := by
  unfold Bundle.mulAt
  rcases hl with ⟨hlp, hln, hld⟩
  rcases hr with ⟨hrp, hrn, hrd⟩
  have hmul : 1 ≤ uniformSourceBudget k * B :=
    Nat.mul_pos (one_le_uniformSourceBudget k) hB
  constructor
  · simpa [binarySizeFactor, Nat.mul_assoc] using
      Word.size_add _ _ hmul
        (Word.size_mulAt k hp₁ hp₂ _ _ hB hlp hrp)
        (Word.size_mulAt k hn₁ hn₂ _ _ hB hln hrn)
  constructor
  · simpa [binarySizeFactor, Nat.mul_assoc] using
      Word.size_add _ _ hmul
        (Word.size_mulAt k hp₁ hn₂ _ _ hB hlp hrn)
        (Word.size_mulAt k hn₁ hp₂ _ _ hB hln hrp)
  · have hd := Word.size_mulAt k hd₁ hd₂ _ _ hB hld hrd
    intro i
    have hi := hd i
    unfold binarySizeFactor
    have ha := one_le_additionBudget (outputWidth k) (outputWidth k)
    simpa [Nat.mul_assoc] using hi.trans (Nat.le_mul_of_pos_left _ ha)

theorem Packed.size_add {inputWidth : Nat} (left right : Packed inputWidth)
    {B : Nat} (hB : 1 ≤ B) (hl : PackedSizeLe left B)
    (hr : PackedSizeLe right B) :
    PackedSizeLe (left.add right) (binarySizeFactor (binaryExponent left right) * B) := by
  unfold Packed.add PackedSizeLe
  dsimp only
  exact Bundle.size_addAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hB hl hr

theorem Packed.size_mul {inputWidth : Nat} (left right : Packed inputWidth)
    {B : Nat} (hB : 1 ≤ B) (hl : PackedSizeLe left B)
    (hr : PackedSizeLe right B) :
    PackedSizeLe (left.mul right) (binarySizeFactor (binaryExponent left right) * B) := by
  unfold Packed.mul PackedSizeLe
  dsimp only
  exact Bundle.size_mulAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hB hl hr

theorem Packed.size_neg {inputWidth : Nat} (source : Packed inputWidth)
    {B : Nat} (h : PackedSizeLe source B) : PackedSizeLe source.neg B := by
  exact ⟨h.2.1, h.1, h.2.2⟩

theorem Packed.size_sub {inputWidth : Nat} (left right : Packed inputWidth)
    {B : Nat} (hB : 1 ≤ B) (hl : PackedSizeLe left B)
    (hr : PackedSizeLe right B) :
    PackedSizeLe (left.sub right) (binarySizeFactor (binaryExponent left right.neg) * B) :=
  Packed.size_add left right.neg hB hl (Packed.size_neg right hr)

theorem size_constant (inputWidth : Nat) (q : ℚ) :
    PackedSizeLe (constant inputWidth q) 4 := by
  unfold PackedSizeLe constant ofSignedBits Bundle.ofSignedBits BundleSizeLe
    WordSizeLe
  dsimp only [constantBits]
  constructor
  · intro i; simp [size_and2, ThresholdCircuit.size]
  constructor
  · intro i; simp [size_and2, ThresholdCircuit.size]
  · intro i; simp [ThresholdCircuit.size]

theorem size_ofValueRef {σ : Vocabulary} {n k : Nat}
    (r : ValueRef σ n (operandWidth k)) :
    PackedSizeLe (ofValueRef r) (4 + 6 * operandWidth k) := by
  unfold PackedSizeLe ofValueRef ofSignedBits BundleSizeLe WordSizeLe
  constructor
  · intro i
    change (Structured.componentBitCircuit r .positive i).size ≤ _
    exact Structured.size_componentBitCircuit_le r .positive i
  constructor
  · intro i
    change (Structured.componentBitCircuit r .negative i).size ≤ _
    exact Structured.size_componentBitCircuit_le r .negative i
  · intro i
    change (Structured.refBitCircuit r (.inr (.inr i))).size ≤ _
    exact (Structured.size_refBitCircuit_le r (.inr (.inr i))).trans (by omega)

/-- Exact recursive per-field budget.  Its only circuit argument is used to
read the already-verified numeric width descriptor. -/
def polySize {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableSize : V → Nat) :
    Poly V → Nat
  | .var v => variableSize v
  | .const _ => 4
  | .add p q =>
      let left := compile variableSource (constant inputWidth) p
      let right := compile variableSource (constant inputWidth) q
      binarySizeFactor (binaryExponent left right) *
        max (polySize variableSource variableSize p) (polySize variableSource variableSize q)
  | .sub p q =>
      let left := compile variableSource (constant inputWidth) p
      let right := (compile variableSource (constant inputWidth) q).neg
      binarySizeFactor (binaryExponent left right) *
        max (polySize variableSource variableSize p) (polySize variableSource variableSize q)
  | .mul p q =>
      let left := compile variableSource (constant inputWidth) p
      let right := compile variableSource (constant inputWidth) q
      binarySizeFactor (binaryExponent left right) *
        max (polySize variableSource variableSize p) (polySize variableSource variableSize q)

theorem one_le_binarySizeFactor (k : Nat) : 1 ≤ binarySizeFactor k := by
  unfold binarySizeFactor
  exact Nat.mul_pos (one_le_additionBudget _ _) (one_le_uniformSourceBudget k)

theorem one_le_polySize {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableSize : V → Nat)
    (hvar : ∀ v, 1 ≤ variableSize v) (p : Poly V) :
    1 ≤ polySize variableSource variableSize p := by
  induction p with
  | var v => exact hvar v
  | const q => simp [polySize]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
      simp only [polySize]
      exact Nat.mul_pos (one_le_binarySizeFactor _) (le_max_of_le_left hp)

theorem size_compile {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableSize : V → Nat)
    (hvarPos : ∀ v, 1 ≤ variableSize v)
    (hvar : ∀ v, PackedSizeLe (variableSource v) (variableSize v))
    (p : Poly V) :
    PackedSizeLe (compile variableSource (constant inputWidth) p)
      (polySize variableSource variableSize p) := by
  induction p with
  | var v => exact hvar v
  | const q => exact size_constant inputWidth q
  | add p q hp hq =>
      apply Packed.size_add _ _ (by
        exact le_max_of_le_left (one_le_polySize variableSource variableSize hvarPos p))
      · exact hp.mono (Nat.le_max_left _ _)
      · exact hq.mono (Nat.le_max_right _ _)
  | sub p q hp hq =>
      apply Packed.size_sub _ _ (by
        exact le_max_of_le_left (one_le_polySize variableSource variableSize hvarPos p))
      · exact hp.mono (Nat.le_max_left _ _)
      · exact hq.mono (Nat.le_max_right _ _)
  | mul p q hp hq =>
      apply Packed.size_mul _ _ (by
        exact le_max_of_le_left (one_le_polySize variableSource variableSize hvarPos p))
      · exact hp.mono (Nat.le_max_left _ _)
      · exact hq.mono (Nat.le_max_right _ _)

theorem size_circuitEq_le {inputWidth B : Nat}
    (left right : ThresholdCircuit inputWidth)
    (hl : left.size ≤ B) (hr : right.size ≤ B) :
    (SignedRationalSource.circuitEq left right).size ≤ 5 + 6 * B := by
  unfold SignedRationalSource.circuitEq
  simp only [size_or2, size_and2, ThresholdCircuit.size]
  omega

theorem Word.size_equal {inputWidth width : Nat}
    (left right : Word inputWidth width) {B : Nat}
    (hl : WordSizeLe left B) (hr : WordSizeLe right B) :
    (left.equal right).size ≤ 1 + width * (5 + 6 * B) := by
  rw [Word.equal, size_andMany]
  apply Nat.add_le_add_left
  calc
    (∑ i, (SignedRationalSource.circuitEq (left.bit i) (right.bit i)).size) ≤
        ∑ _i : Fin width, (5 + 6 * B) :=
      Finset.sum_le_sum fun i _ => size_circuitEq_le _ _ (hl i) (hr i)
    _ = width * (5 + 6 * B) := by simp

theorem Word.size_less {inputWidth width : Nat}
    (left right : Word inputWidth width) {B : Nat} (hB : 1 ≤ B)
    (hl : WordSizeLe left B) (hr : WordSizeLe right B) :
    (left.less right).size ≤ (1 + width * (6 + 9 * width)) * B := by
  unfold Word.less SignedRationalSource.circuitLT
  apply (size_subst_le _ _ B hB ?_).trans
  · exact Nat.mul_le_mul_right B
      (size_unsignedLT_le (fun i : Fin width => i.castAdd width)
        (fun i : Fin width => i.natAdd width))
  · intro i
    exact Fin.addCases
      (fun j => by simpa only [Fin.append_left] using hl j)
      (fun j => by simpa only [Fin.append_right] using hr j) i

theorem Bundle.size_comparisonSidesAt
    {inputWidth p₁ n₁ d₁ p₂ n₂ d₂ : Nat} (k : Nat)
    (hp₁ : p₁ ≤ operandWidth k) (hn₁ : n₁ ≤ operandWidth k)
    (hd₁ : d₁ ≤ operandWidth k) (hp₂ : p₂ ≤ operandWidth k)
    (hn₂ : n₂ ≤ operandWidth k) (hd₂ : d₂ ≤ operandWidth k)
    (left : Bundle inputWidth p₁ n₁ d₁)
    (right : Bundle inputWidth p₂ n₂ d₂) {B : Nat}
    (hB : 1 ≤ B) (hl : BundleSizeLe left B) (hr : BundleSizeLe right B) :
    WordSizeLe
        (left.comparisonSidesAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).1
        (binarySizeFactor k * B) ∧
      WordSizeLe
        (left.comparisonSidesAt k hp₁ hn₁ hd₁ hp₂ hn₂ hd₂ right).2
        (binarySizeFactor k * B) := by
  unfold Bundle.comparisonSidesAt
  rcases hl with ⟨hlp, hln, hld⟩
  rcases hr with ⟨hrp, hrn, hrd⟩
  have hmul : 1 ≤ uniformSourceBudget k * B :=
    Nat.mul_pos (one_le_uniformSourceBudget k) hB
  constructor
  · simpa [binarySizeFactor, Nat.mul_assoc] using
      Word.size_add _ _ hmul
        (Word.size_mulAt k hp₁ hd₂ _ _ hB hlp hrd)
        (Word.size_mulAt k hn₂ hd₁ _ _ hB hrn hld)
  · simpa [binarySizeFactor, Nat.mul_assoc] using
      Word.size_add _ _ hmul
        (Word.size_mulAt k hn₁ hd₂ _ _ hB hln hrd)
        (Word.size_mulAt k hp₂ hd₁ _ _ hB hrp hld)

def equalitySizeBudget (k B : Nat) : Nat :=
  1 + addNumeratorWidth k * (5 + 6 * (binarySizeFactor k * B))

def lessSizeBudget (k B : Nat) : Nat :=
  (1 + addNumeratorWidth k * (6 + 9 * addNumeratorWidth k)) *
    (binarySizeFactor k * B)

theorem Packed.size_equal {inputWidth : Nat} (left right : Packed inputWidth)
    {B : Nat} (hB : 1 ≤ B) (hl : PackedSizeLe left B)
    (hr : PackedSizeLe right B) :
    (left.equal right).size ≤ equalitySizeBudget (binaryExponent left right) B := by
  unfold Packed.equal
  let sides := left.bundle.comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 right.bundle
  have hs := Bundle.size_comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hB hl hr
  change (sides.1.equal sides.2).size ≤ _
  exact Word.size_equal sides.1 sides.2 hs.1 hs.2

theorem Packed.size_less {inputWidth : Nat} (left right : Packed inputWidth)
    {B : Nat} (hB : 1 ≤ B) (hl : PackedSizeLe left B)
    (hr : PackedSizeLe right B) :
    (left.less right).size ≤ lessSizeBudget (binaryExponent left right) B := by
  unfold Packed.less
  let sides := left.bundle.comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 right.bundle
  have hs := Bundle.size_comparisonSidesAt (binaryExponent left right)
    (field_le_operandWidth_left left right).1
    (field_le_operandWidth_left left right).2.1
    (field_le_operandWidth_left left right).2.2
    (field_le_operandWidth_right left right).1
    (field_le_operandWidth_right left right).2.1
    (field_le_operandWidth_right left right).2.2 left.bundle right.bundle hB hl hr
  have hfactor : 1 ≤ binarySizeFactor (binaryExponent left right) * B :=
    Nat.mul_pos (one_le_binarySizeFactor _) hB
  change (sides.1.less sides.2).size ≤ _
  exact Word.size_less sides.1 sides.2 hfactor hs.1 hs.2

def atomSize {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableSize : V → Nat) :
    ArithAtom V → Nat
  | .eq p q | .ne p q =>
      let left := compile variableSource (constant inputWidth) p
      let right := compile variableSource (constant inputWidth) q
      equalitySizeBudget (binaryExponent left right)
        (max (polySize variableSource variableSize p) (polySize variableSource variableSize q)) + 1
  | .lt p q =>
      let left := compile variableSource (constant inputWidth) p
      let right := compile variableSource (constant inputWidth) q
      lessSizeBudget (binaryExponent left right)
        (max (polySize variableSource variableSize p) (polySize variableSource variableSize q)) + 1
  | .le p q | .gt p q =>
      let left := compile variableSource (constant inputWidth) q
      let right := compile variableSource (constant inputWidth) p
      lessSizeBudget (binaryExponent left right)
        (max (polySize variableSource variableSize p) (polySize variableSource variableSize q)) + 1
  | .ge p q =>
      let left := compile variableSource (constant inputWidth) p
      let right := compile variableSource (constant inputWidth) q
      lessSizeBudget (binaryExponent left right)
        (max (polySize variableSource variableSize p) (polySize variableSource variableSize q)) + 1

theorem size_compileAtomConcrete {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableSize : V → Nat)
    (hvarPos : ∀ v, 1 ≤ variableSize v)
    (hvar : ∀ v, PackedSizeLe (variableSource v) (variableSize v))
    (atom : ArithAtom V) :
    (compileAtomConcrete variableSource atom).size ≤
      atomSize variableSource variableSize atom := by
  cases atom with
  | eq p q | ne p q =>
      let B := max (polySize variableSource variableSize p)
        (polySize variableSource variableSize q)
      have hB : 1 ≤ B := le_max_of_le_left
        (one_le_polySize variableSource variableSize hvarPos p)
      have h := Packed.size_equal _ _ hB
        ((size_compile variableSource variableSize hvarPos hvar p).mono (Nat.le_max_left _ _))
        ((size_compile variableSource variableSize hvarPos hvar q).mono (Nat.le_max_right _ _))
      dsimp only [B] at h
      simp only [compileAtomConcrete, compileAtom, ThresholdCircuit.size, atomSize]
      omega
  | lt p q | ge p q =>
      let B := max (polySize variableSource variableSize p)
        (polySize variableSource variableSize q)
      have hB : 1 ≤ B := le_max_of_le_left
        (one_le_polySize variableSource variableSize hvarPos p)
      have hp : PackedSizeLe (compile variableSource (constant inputWidth) p) B :=
        (size_compile variableSource variableSize hvarPos hvar p).mono
        (Nat.le_max_left _ _)
      have hq : PackedSizeLe (compile variableSource (constant inputWidth) q) B :=
        (size_compile variableSource variableSize hvarPos hvar q).mono
        (Nat.le_max_right _ _)
      have h := Packed.size_less _ _ hB hp hq
      dsimp only [B] at h
      simp only [compileAtomConcrete, compileAtom, ThresholdCircuit.size, atomSize]
      omega
  | le p q | gt p q =>
      let B := max (polySize variableSource variableSize p)
        (polySize variableSource variableSize q)
      have hB : 1 ≤ B := le_max_of_le_left
        (one_le_polySize variableSource variableSize hvarPos p)
      have hp : PackedSizeLe (compile variableSource (constant inputWidth) p) B :=
        (size_compile variableSource variableSize hvarPos hvar p).mono
        (Nat.le_max_left _ _)
      have hq : PackedSizeLe (compile variableSource (constant inputWidth) q) B :=
        (size_compile variableSource variableSize hvarPos hvar q).mono
        (Nat.le_max_right _ _)
      have h := Packed.size_less _ _ hB hq hp
      dsimp only [B] at h
      simp only [compileAtomConcrete, compileAtom, ThresholdCircuit.size, atomSize]
      omega

theorem size_compileAtomValueRef {σ : Vocabulary} {n k : Nat}
    (atom : ArithAtom (ValueRef σ n (operandWidth k))) :
    (compileAtomConcrete (fun r => ofValueRef r) atom).size ≤
      atomSize (fun r => ofValueRef r) (fun _ => 4 + 6 * operandWidth k) atom :=
  size_compileAtomConcrete (fun r => ofValueRef r)
    (fun _ => 4 + 6 * operandWidth k) (fun _ => by omega)
    size_ofValueRef atom


end
end RV.Extensions.UniformTC0.Routes.Arithmetic.PolynomialSource
