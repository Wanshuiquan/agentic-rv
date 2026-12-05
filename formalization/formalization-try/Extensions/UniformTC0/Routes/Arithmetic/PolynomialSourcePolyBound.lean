module

public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourceBounds

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.PolynomialSource

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.Structured.Arithmetic
open DyadicExplicitMultiplication
open DyadicExplicitUniformIndexed
open RationalBundle

noncomputable section

set_option maxRecDepth 4000

namespace PolyBound

theorem max {f g : Nat → Nat} (hf : Arithmetic.PolyBound f)
    (hg : Arithmetic.PolyBound g) :
    Arithmetic.PolyBound (fun N => max (f N) (g N)) :=
  Arithmetic.PolyBound.mono (fun N => by omega)
    (Arithmetic.PolyBound.add hf hg)

theorem pow {f : Nat → Nat} (hf : Arithmetic.PolyBound f) (e : Nat) :
    Arithmetic.PolyBound (fun N => (f N) ^ e) := by
  induction e with
  | zero => simpa using Arithmetic.PolyBound.const 1
  | succ e ih =>
      simpa [pow_succ] using Arithmetic.PolyBound.mul ih hf

theorem affine (a b : Nat) {f : Nat → Nat} (hf : Arithmetic.PolyBound f) :
    Arithmetic.PolyBound (fun N => a * f N + b) :=
  Arithmetic.PolyBound.add (Arithmetic.PolyBound.scale a hf)
    (Arithmetic.PolyBound.const b)

set_option maxHeartbeats 800000 in
theorem uniformSourcePolynomial_comp {f : Nat → Nat}
    (hf : Arithmetic.PolyBound f) :
    Arithmetic.PolyBound (fun N => uniformSourcePolynomial (f N)) := by
  unfold uniformSourcePolynomial
  dsimp only
  repeat'
    first
    | apply Arithmetic.PolyBound.add
    | apply Arithmetic.PolyBound.mul
    | apply Arithmetic.PolyBound.const
    | apply pow hf
    | exact hf

set_option maxHeartbeats 800000 in
theorem additionBudget_comp {f g : Nat → Nat}
    (hf : Arithmetic.PolyBound f) (hg : Arithmetic.PolyBound g) :
    Arithmetic.PolyBound (fun N => additionBudget (f N) (g N)) := by
  unfold additionBudget
  repeat'
    first
    | apply Arithmetic.PolyBound.add
    | apply Arithmetic.PolyBound.mul
    | apply Arithmetic.PolyBound.const
    | exact hf
    | exact hg

end PolyBound

theorem operand_le_twice_maxWidth_succ (left right : Shape) :
    left.operand right ≤ 2 * (max left.maxWidth right.maxWidth + 1) := by
  let M := max left.maxWidth right.maxWidth
  have h := Nat.log2_self_le (n := M + 1) (by omega)
  change 2 ^ ((M + 1).log2 + 1) ≤ 2 * (M + 1)
  rw [pow_succ]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 h

theorem outputWidth_le_operandPolynomial (k : Nat) :
    outputWidth k ≤
      (2 * operandWidth k + 1) * (4 * operandWidth k + 4) := by
  have hk : k ≤ operandWidth k := Nat.lt_two_pow_self.le
  have hb := bitSlots_le k
  have hslots : bitSlots k ≤ 4 * operandWidth k + 4 := by omega
  unfold outputWidth columnSlots
  gcongr <;> omega

def uniformShape {V : Type} (N : Nat) (_ : V) : Shape :=
  ⟨N, N, N⟩

def uniformCompileShape {V : Type} (p : Poly V) (N : Nat) : Shape :=
  shapeCompile (uniformShape N) constantShape p

theorem uniformCompileShape_fields_poly {V : Type} (p : Poly V) :
    Arithmetic.PolyBound (fun N => (uniformCompileShape p N).positiveWidth) ∧
    Arithmetic.PolyBound (fun N => (uniformCompileShape p N).negativeWidth) ∧
    Arithmetic.PolyBound (fun N => (uniformCompileShape p N).denominatorWidth) := by
  induction p with
  | var v =>
      exact ⟨Arithmetic.PolyBound.id, Arithmetic.PolyBound.id,
        Arithmetic.PolyBound.id⟩
  | const q =>
      exact ⟨Arithmetic.PolyBound.const _, Arithmetic.PolyBound.const _,
        Arithmetic.PolyBound.const _⟩
  | add p q hp hq | mul p q hp hq =>
      have hmaxP : Arithmetic.PolyBound
          (fun N => (uniformCompileShape p N).maxWidth) := by
        unfold Shape.maxWidth
        exact PolyBound.max (PolyBound.max hp.1 hp.2.1) hp.2.2
      have hmaxQ : Arithmetic.PolyBound
          (fun N => (uniformCompileShape q N).maxWidth) := by
        unfold Shape.maxWidth
        exact PolyBound.max (PolyBound.max hq.1 hq.2.1) hq.2.2
      have hoperand : Arithmetic.PolyBound (fun N =>
          (uniformCompileShape p N).operand (uniformCompileShape q N)) := by
        apply Arithmetic.PolyBound.mono
          (fun N => operand_le_twice_maxWidth_succ
            (uniformCompileShape p N) (uniformCompileShape q N))
        exact PolyBound.affine 2 2 (PolyBound.max hmaxP hmaxQ)
      have hout : Arithmetic.PolyBound (fun N =>
          outputWidth ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N))) := by
        apply Arithmetic.PolyBound.mono
          (fun N => outputWidth_le_operandPolynomial
            ((uniformCompileShape p N).binaryExponent (uniformCompileShape q N)))
        exact Arithmetic.PolyBound.mul
          (PolyBound.affine 2 1 hoperand) (PolyBound.affine 4 4 hoperand)
      have hnum : Arithmetic.PolyBound (fun N =>
          additionWidth
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N)))
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N)))) := by
        simp only [additionWidth_eq]
        convert PolyBound.affine 4 2 hout using 1
        funext N
        omega
      all_goals
        simpa only [uniformCompileShape, shapeCompile, Shape.add, Shape.mul]
          using And.intro hnum (And.intro hnum hout)
  | sub p q hp hq =>
      have hmaxP : Arithmetic.PolyBound
          (fun N => (uniformCompileShape p N).maxWidth) := by
        unfold Shape.maxWidth
        exact PolyBound.max (PolyBound.max hp.1 hp.2.1) hp.2.2
      have hmaxQNeg : Arithmetic.PolyBound
          (fun N => (uniformCompileShape q N).neg.maxWidth) := by
        unfold Shape.neg Shape.maxWidth
        exact PolyBound.max (PolyBound.max hq.2.1 hq.1) hq.2.2
      have hoperand : Arithmetic.PolyBound (fun N =>
          (uniformCompileShape p N).operand (uniformCompileShape q N).neg) := by
        apply Arithmetic.PolyBound.mono
          (fun N => operand_le_twice_maxWidth_succ
            (uniformCompileShape p N) (uniformCompileShape q N).neg)
        exact PolyBound.affine 2 2 (PolyBound.max hmaxP hmaxQNeg)
      have hout : Arithmetic.PolyBound (fun N =>
          outputWidth ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N).neg)) := by
        apply Arithmetic.PolyBound.mono
          (fun N => outputWidth_le_operandPolynomial
            ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N).neg))
        exact Arithmetic.PolyBound.mul
          (PolyBound.affine 2 1 hoperand) (PolyBound.affine 4 4 hoperand)
      have hnum : Arithmetic.PolyBound (fun N =>
          additionWidth
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N).neg))
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N).neg))) := by
        simp only [additionWidth_eq]
        convert PolyBound.affine 4 2 hout using 1
        funext N
        omega
      simpa only [uniformCompileShape, shapeCompile, Shape.sub, Shape.add]
        using And.intro hnum (And.intro hnum hout)

def shapePolySize {V : Type} (variableShape : V → Shape)
    (variableSize : V → Nat) : Poly V → Nat
  | .var v => variableSize v
  | .const _ => 4
  | .add p q | .mul p q =>
      binarySizeFactor ((shapeCompile variableShape constantShape p).binaryExponent
        (shapeCompile variableShape constantShape q)) *
      max (shapePolySize variableShape variableSize p)
        (shapePolySize variableShape variableSize q)
  | .sub p q =>
      binarySizeFactor ((shapeCompile variableShape constantShape p).binaryExponent
        (shapeCompile variableShape constantShape q).neg) *
      max (shapePolySize variableShape variableSize p)
        (shapePolySize variableShape variableSize q)

theorem polySize_eq_shape {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableSize : V → Nat)
    (p : Poly V) :
    polySize variableSource variableSize p =
      shapePolySize (fun v => (variableSource v).shape) variableSize p := by
  induction p with
  | var v | const v => rfl
  | add p q hp hq | mul p q hp hq =>
      simp only [polySize, shapePolySize, hp, hq]
      rw [← shape_binaryExponent, shape_compileConcrete, shape_compileConcrete]
  | sub p q hp hq =>
      simp only [polySize, shapePolySize, hp, hq]
      rw [← shape_binaryExponent, shape_compileConcrete, shape_neg,
        shape_compileConcrete]

def uniformPolySize {V : Type} (p : Poly V) (N : Nat) : Nat :=
  shapePolySize (uniformShape N) (fun _ => 4 + 6 * N) p

theorem uniformPolySize_poly {V : Type} (p : Poly V) :
    Arithmetic.PolyBound (uniformPolySize p) := by
  induction p with
  | var v =>
      change Arithmetic.PolyBound (fun N => 4 + 6 * N)
      convert PolyBound.affine 6 4 Arithmetic.PolyBound.id using 1
      funext N
      omega
  | const q => exact Arithmetic.PolyBound.const 4
  | add p q hp hq | mul p q hp hq =>
      have hsP := uniformCompileShape_fields_poly p
      have hsQ := uniformCompileShape_fields_poly q
      have hmaxP : Arithmetic.PolyBound
          (fun N => (uniformCompileShape p N).maxWidth) := by
        unfold Shape.maxWidth
        exact PolyBound.max (PolyBound.max hsP.1 hsP.2.1) hsP.2.2
      have hmaxQ : Arithmetic.PolyBound
          (fun N => (uniformCompileShape q N).maxWidth) := by
        unfold Shape.maxWidth
        exact PolyBound.max (PolyBound.max hsQ.1 hsQ.2.1) hsQ.2.2
      have hop : Arithmetic.PolyBound (fun N =>
          (uniformCompileShape p N).operand (uniformCompileShape q N)) := by
        apply Arithmetic.PolyBound.mono
          (fun N => operand_le_twice_maxWidth_succ _ _)
        exact PolyBound.affine 2 2 (PolyBound.max hmaxP hmaxQ)
      have hout : Arithmetic.PolyBound (fun N =>
          outputWidth ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N))) := by
        apply Arithmetic.PolyBound.mono (fun N => outputWidth_le_operandPolynomial _)
        exact Arithmetic.PolyBound.mul
          (PolyBound.affine 2 1 hop) (PolyBound.affine 4 4 hop)
      have hu : Arithmetic.PolyBound (fun N =>
          uniformSourceBudget ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N))) :=
        Arithmetic.PolyBound.mono
          (fun N => uniformSourceBudget_le_polynomial _) 
          (PolyBound.uniformSourcePolynomial_comp hop)
      have ha : Arithmetic.PolyBound (fun N =>
          additionBudget
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N)))
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N)))) :=
        PolyBound.additionBudget_comp hout hout
      have hfactor : Arithmetic.PolyBound (fun N =>
          binarySizeFactor ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N))) := by
        exact Arithmetic.PolyBound.mul ha hu
      unfold uniformPolySize at hp hq ⊢
      simp only [shapePolySize]
      exact Arithmetic.PolyBound.mul hfactor (PolyBound.max hp hq)
  | sub p q hp hq =>
      have hsP := uniformCompileShape_fields_poly p
      have hsQ := uniformCompileShape_fields_poly q
      have hmaxP : Arithmetic.PolyBound
          (fun N => (uniformCompileShape p N).maxWidth) := by
        unfold Shape.maxWidth
        exact PolyBound.max (PolyBound.max hsP.1 hsP.2.1) hsP.2.2
      have hmaxQNeg : Arithmetic.PolyBound
          (fun N => (uniformCompileShape q N).neg.maxWidth) := by
        unfold Shape.neg Shape.maxWidth
        exact PolyBound.max (PolyBound.max hsQ.2.1 hsQ.1) hsQ.2.2
      have hop : Arithmetic.PolyBound (fun N =>
          (uniformCompileShape p N).operand (uniformCompileShape q N).neg) := by
        apply Arithmetic.PolyBound.mono
          (fun N => operand_le_twice_maxWidth_succ _ _)
        exact PolyBound.affine 2 2 (PolyBound.max hmaxP hmaxQNeg)
      have hout : Arithmetic.PolyBound (fun N =>
          outputWidth ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N).neg)) := by
        apply Arithmetic.PolyBound.mono (fun N => outputWidth_le_operandPolynomial _)
        exact Arithmetic.PolyBound.mul
          (PolyBound.affine 2 1 hop) (PolyBound.affine 4 4 hop)
      have hu : Arithmetic.PolyBound (fun N =>
          uniformSourceBudget ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N).neg)) :=
        Arithmetic.PolyBound.mono
          (fun N => uniformSourceBudget_le_polynomial _)
          (PolyBound.uniformSourcePolynomial_comp hop)
      have ha : Arithmetic.PolyBound (fun N =>
          additionBudget
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N).neg))
            (outputWidth ((uniformCompileShape p N).binaryExponent
              (uniformCompileShape q N).neg))) :=
        PolyBound.additionBudget_comp hout hout
      have hfactor : Arithmetic.PolyBound (fun N =>
          binarySizeFactor ((uniformCompileShape p N).binaryExponent
            (uniformCompileShape q N).neg)) := by
        exact Arithmetic.PolyBound.mul ha hu
      unfold uniformPolySize at hp hq ⊢
      simp only [shapePolySize]
      exact Arithmetic.PolyBound.mul hfactor (PolyBound.max hp hq)

def shapeAtomSize {V : Type} (variableShape : V → Shape)
    (variableSize : V → Nat) : ArithAtom V → Nat
  | .eq p q | .ne p q =>
      let left := shapeCompile variableShape constantShape p
      let right := shapeCompile variableShape constantShape q
      equalitySizeBudget (left.binaryExponent right)
        (max (shapePolySize variableShape variableSize p)
          (shapePolySize variableShape variableSize q)) + 1
  | .lt p q | .ge p q =>
      let left := shapeCompile variableShape constantShape p
      let right := shapeCompile variableShape constantShape q
      lessSizeBudget (left.binaryExponent right)
        (max (shapePolySize variableShape variableSize p)
          (shapePolySize variableShape variableSize q)) + 1
  | .le p q | .gt p q =>
      let left := shapeCompile variableShape constantShape q
      let right := shapeCompile variableShape constantShape p
      lessSizeBudget (left.binaryExponent right)
        (max (shapePolySize variableShape variableSize p)
          (shapePolySize variableShape variableSize q)) + 1

theorem atomSize_eq_shape {V : Type} {inputWidth : Nat}
    (variableSource : V → Packed inputWidth) (variableSize : V → Nat)
    (atom : ArithAtom V) :
    atomSize variableSource variableSize atom =
      shapeAtomSize (fun v => (variableSource v).shape) variableSize atom := by
  cases atom with
  | eq p q | ne p q | lt p q | ge p q =>
      simp only [atomSize, shapeAtomSize, polySize_eq_shape]
      rw [← shape_binaryExponent, shape_compileConcrete, shape_compileConcrete]
  | le p q | gt p q =>
      simp only [atomSize, shapeAtomSize, polySize_eq_shape]
      rw [← shape_binaryExponent, shape_compileConcrete, shape_compileConcrete]

def uniformAtomSize {V : Type} (atom : ArithAtom V) (N : Nat) : Nat :=
  shapeAtomSize (uniformShape N) (fun _ => 4 + 6 * N) atom

theorem atomSize_ofValueRef_eq_uniform {σ : Vocabulary} {n k : Nat}
    (atom : ArithAtom (ValueRef σ n (operandWidth k))) :
    atomSize (fun r => ofValueRef r) (fun _ => 4 + 6 * operandWidth k) atom =
      uniformAtomSize atom (operandWidth k) := by
  rw [atomSize_eq_shape]
  congr 1

theorem uniformBinaryData_poly {V : Type} (p q : Poly V) :
    Arithmetic.PolyBound (fun N =>
      (uniformCompileShape p N).binaryExponent (uniformCompileShape q N)) ∧
    Arithmetic.PolyBound (fun N =>
      addNumeratorWidth
        ((uniformCompileShape p N).binaryExponent (uniformCompileShape q N))) ∧
    Arithmetic.PolyBound (fun N =>
      binarySizeFactor
        ((uniformCompileShape p N).binaryExponent (uniformCompileShape q N))) := by
  have hsP := uniformCompileShape_fields_poly p
  have hsQ := uniformCompileShape_fields_poly q
  have hmaxP : Arithmetic.PolyBound
      (fun N => (uniformCompileShape p N).maxWidth) := by
    unfold Shape.maxWidth
    exact PolyBound.max (PolyBound.max hsP.1 hsP.2.1) hsP.2.2
  have hmaxQ : Arithmetic.PolyBound
      (fun N => (uniformCompileShape q N).maxWidth) := by
    unfold Shape.maxWidth
    exact PolyBound.max (PolyBound.max hsQ.1 hsQ.2.1) hsQ.2.2
  have hop : Arithmetic.PolyBound (fun N =>
      (uniformCompileShape p N).operand (uniformCompileShape q N)) := by
    apply Arithmetic.PolyBound.mono
      (fun N => operand_le_twice_maxWidth_succ _ _)
    exact PolyBound.affine 2 2 (PolyBound.max hmaxP hmaxQ)
  have hk : Arithmetic.PolyBound (fun N =>
      (uniformCompileShape p N).binaryExponent (uniformCompileShape q N)) := by
    apply Arithmetic.PolyBound.mono
    · intro N
      exact Nat.lt_two_pow_self.le
    · exact hop
  have hout : Arithmetic.PolyBound (fun N =>
      outputWidth ((uniformCompileShape p N).binaryExponent
        (uniformCompileShape q N))) := by
    apply Arithmetic.PolyBound.mono (fun N => outputWidth_le_operandPolynomial _)
    exact Arithmetic.PolyBound.mul
      (PolyBound.affine 2 1 hop) (PolyBound.affine 4 4 hop)
  have hnum : Arithmetic.PolyBound (fun N =>
      addNumeratorWidth
        ((uniformCompileShape p N).binaryExponent (uniformCompileShape q N))) := by
    unfold addNumeratorWidth
    simp only [additionWidth_eq]
    convert PolyBound.affine 4 2 hout using 1
    funext N
    omega
  have hu : Arithmetic.PolyBound (fun N =>
      uniformSourceBudget ((uniformCompileShape p N).binaryExponent
        (uniformCompileShape q N))) :=
    Arithmetic.PolyBound.mono
      (fun N => uniformSourceBudget_le_polynomial _)
      (PolyBound.uniformSourcePolynomial_comp hop)
  have ha : Arithmetic.PolyBound (fun N =>
      additionBudget
        (outputWidth ((uniformCompileShape p N).binaryExponent
          (uniformCompileShape q N)))
        (outputWidth ((uniformCompileShape p N).binaryExponent
          (uniformCompileShape q N)))) :=
    PolyBound.additionBudget_comp hout hout
  have hfactor : Arithmetic.PolyBound (fun N =>
      binarySizeFactor
        ((uniformCompileShape p N).binaryExponent (uniformCompileShape q N))) := by
    exact Arithmetic.PolyBound.mul ha hu
  exact ⟨hk, hnum, hfactor⟩

theorem uniformAtomSize_poly {V : Type} (atom : ArithAtom V) :
    Arithmetic.PolyBound (uniformAtomSize atom) := by
  cases atom with
  | eq p q | ne p q =>
      have hd := uniformBinaryData_poly p q
      have hB := PolyBound.max (uniformPolySize_poly p) (uniformPolySize_poly q)
      unfold uniformAtomSize shapeAtomSize equalitySizeBudget
      exact Arithmetic.PolyBound.succ <|
        Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 1) <|
          Arithmetic.PolyBound.mul hd.2.1 <|
            Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 5) <|
              Arithmetic.PolyBound.scale 6 <|
                Arithmetic.PolyBound.mul hd.2.2 hB
  | lt p q | ge p q =>
      have hd := uniformBinaryData_poly p q
      have hB := PolyBound.max (uniformPolySize_poly p) (uniformPolySize_poly q)
      unfold uniformAtomSize shapeAtomSize lessSizeBudget
      exact Arithmetic.PolyBound.succ <|
        Arithmetic.PolyBound.mul
          (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 1) <|
            Arithmetic.PolyBound.mul hd.2.1 <|
              Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 6) <|
                Arithmetic.PolyBound.scale 9 hd.2.1)
          (Arithmetic.PolyBound.mul hd.2.2 hB)
  | le p q | gt p q =>
      have hd := uniformBinaryData_poly q p
      have hB := PolyBound.max (uniformPolySize_poly p) (uniformPolySize_poly q)
      unfold uniformAtomSize shapeAtomSize lessSizeBudget
      exact Arithmetic.PolyBound.succ <|
        Arithmetic.PolyBound.mul
          (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 1) <|
            Arithmetic.PolyBound.mul hd.2.1 <|
              Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 6) <|
                Arithmetic.PolyBound.scale 9 hd.2.1)
          (Arithmetic.PolyBound.mul hd.2.2 hB)

@[simp] theorem shapeCompile_uniform_rename {V W : Type} (f : V → W)
    (p : Poly V) (N : Nat) :
    shapeCompile (uniformShape N) constantShape (Poly.rename f p) =
      shapeCompile (uniformShape N) constantShape p := by
  induction p <;> simp_all [shapeCompile, Poly.rename, uniformShape]

@[simp] theorem uniformCompileShape_rename {V W : Type} (f : V → W)
    (p : Poly V) (N : Nat) :
    uniformCompileShape (Poly.rename f p) N = uniformCompileShape p N := by
  exact shapeCompile_uniform_rename f p N

@[simp] theorem shapePolySize_uniform_rename {V W : Type} (f : V → W)
    (p : Poly V) (N : Nat) :
    shapePolySize (uniformShape N) (fun _ => 4 + 6 * N) (Poly.rename f p) =
      shapePolySize (uniformShape N) (fun _ => 4 + 6 * N) p := by
  induction p <;>
    simp_all [shapePolySize, Poly.rename, shapeCompile_uniform_rename]

@[simp] theorem uniformPolySize_rename {V W : Type} (f : V → W)
    (p : Poly V) (N : Nat) :
    uniformPolySize (Poly.rename f p) N = uniformPolySize p N := by
  exact shapePolySize_uniform_rename f p N

@[simp] theorem uniformAtomSize_rename {V W : Type} (f : V → W)
    (atom : ArithAtom V) (N : Nat) :
    uniformAtomSize (ArithAtom.rename f atom) N = uniformAtomSize atom N := by
  cases atom <;>
    simp [uniformAtomSize, shapeAtomSize, ArithAtom.rename,
      shapeCompile_uniform_rename, shapePolySize_uniform_rename]
end
end RV.Extensions.UniformTC0.Routes.Arithmetic.PolynomialSource
