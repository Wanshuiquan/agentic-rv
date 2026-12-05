module
public import Extensions.UniformTC0.Routes.Formula.RefEnvironmentMachine
public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourceBounds
public import Extensions.UniformTC0.Routes.Machines.LengthCountComplete
public import Extensions.UniformTC0.Routes.Machines.LengthMask
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialRootMachine
open RV.Extensions Structured Machines Arithmetic.PolynomialSource
open Arithmetic.DyadicExplicitMultiplication Arithmetic.RationalBundle
open RefEnvironmentMachine
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} {ix : X → List Bool}

def literal (ix : X → List Bool) (n : Nat) :
    WordLinearWitness ix Computability.encodeNat (fun _ => n) :=
  (WordConstant.witness ix (Computability.encodeNat n)).outputCongr
    Computability.encodeNat (fun _ => n) (by intro x; rfl)

def maximum {f g : X → Nat}
    (F : WordLinearWitness ix Computability.encodeNat f)
    (G : WordLinearWitness ix Computability.encodeNat g) :
    WordLinearWitness ix Computability.encodeNat (fun x => max (f x) (g x)) :=
  (WordLinearWitness.ite (NumericAdapter.less F G) G F).outputCongr
    Computability.encodeNat (fun x => max (f x) (g x)) (by
      intro x
      by_cases h : f x < g x
      · simp [h,max_eq_right (Nat.le_of_lt h)]
      · simp [h,max_eq_left (Nat.le_of_not_gt h)])

/-- Three actual numeric transducers for the exact intermediate widths. -/
structure ShapeWitness (ix : X → List Bool) (shape : X → Shape) where
  positive : WordLinearWitness ix Computability.encodeNat (fun x => (shape x).positiveWidth)
  negative : WordLinearWitness ix Computability.encodeNat (fun x => (shape x).negativeWidth)
  denominator : WordLinearWitness ix Computability.encodeNat (fun x => (shape x).denominatorWidth)

def maxWidth {s : X → Shape} (W : ShapeWitness ix s) :
    WordLinearWitness ix Computability.encodeNat (fun x => (s x).maxWidth) :=
  maximum (maximum W.positive W.negative) W.denominator

/-- The log in the mathematical width rule is implemented by writing a power
whose exponent is the length of a computed binary word. -/
def operand {s t : X → Shape} (S : ShapeWitness ix s) (T : ShapeWitness ix t) :
    WordLinearWitness ix Computability.encodeNat (fun x => (s x).operand (t x)) :=
  ((NumericAdapter.add (maximum (maxWidth S) (maxWidth T)) (literal ix 1)).comp
    LengthMask.witness).outputCongr Computability.encodeNat
      (fun x => (s x).operand (t x)) (by
        intro x
        simp only [Function.comp_apply,Shape.operand,Shape.binaryExponent,operandWidth]
        rw [LengthMask.size_eq_log2_add_one _ (by omega)])

/-- Compute the actual multiplier's padded output width from its one-hot
operand width. The logarithmic block radix is derived by a timed length count. -/
def productWidth {e : X → Nat}
    (W : WordLinearWitness ix Computability.encodeNat (fun x => 2^(e x))) :
    WordLinearWitness ix Computability.encodeNat (fun x => outputWidth (e x)) := by
  let L := W.comp (LengthCount.witness.reindex Computability.encodeNat Computability.encodeNat
    (by intro m; rfl))
  have L' : WordLinearWitness ix Computability.encodeNat (fun x => e x+1) :=
    L.outputCongr Computability.encodeNat (fun x => e x+1) (by
      intro x
      simp [Model.Timed.encodeNat_pow_two])
  let B := (NumericAdapter.add L' L').comp LengthMask.witness
  have B' : WordLinearWitness ix Computability.encodeNat (fun x => 2^bitSlotExponent (e x)) :=
    B.outputCongr Computability.encodeNat (fun x => 2^bitSlotExponent (e x)) (by
      intro x
      simp only [Function.comp_apply]
      rw [LengthMask.size_eq_log2_add_one _ (by omega)]
      congr 1
      unfold bitSlotExponent
      rw [show e x+1+(e x+1) = 2*e x+2 by omega])
  exact (NumericAdapter.shift B' (NumericAdapter.add (NumericAdapter.add W W) (literal ix 1))).outputCongr
    Computability.encodeNat (fun x => outputWidth (e x)) (by intro x; rfl)

def add {s t : X → Shape} (S : ShapeWitness ix s) (T : ShapeWitness ix t) :
    ShapeWitness ix (fun x => (s x).add (t x)) := by
  let O := productWidth (operand S T)
  let N := NumericAdapter.shift (exponent := fun _ : X => 1) (literal ix 2)
    (NumericAdapter.add (NumericAdapter.add O O) (literal ix 1))
  refine ⟨?_,?_,O⟩
  · exact N.outputCongr Computability.encodeNat _ (by
      intro x
      simp [Shape.add,addNumeratorWidth,Structured.Arithmetic.additionWidth,Structured.Arithmetic.binaryBlockWidth])
  · exact N.outputCongr Computability.encodeNat _ (by
      intro x
      simp [Shape.add,addNumeratorWidth,Structured.Arithmetic.additionWidth,Structured.Arithmetic.binaryBlockWidth])

def mul {s t : X → Shape} (S : ShapeWitness ix s) (T : ShapeWitness ix t) :
    ShapeWitness ix (fun x => (s x).mul (t x)) := add S T

def neg {s : X → Shape} (S : ShapeWitness ix s) :
    ShapeWitness ix (fun x => (s x).neg) := ⟨S.negative,S.positive,S.denominator⟩

def sub {s t : X → Shape} (S : ShapeWitness ix s) (T : ShapeWitness ix t) :
    ShapeWitness ix (fun x => (s x).sub (t x)) := add S (neg T)

variable {σ : Vocabulary} {n v : Nat} {V : Type}

def shape (p : Poly V) (s : Env σ n V) : Shape :=
  shapeCompile (fun _ => valueRefShape s.level) constantShape p

/-- Fixed-syntax recursion constructs every operand-width/root-width machine.
The input contains only the original capacity and runtime reference addresses. -/
def shapeWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    (p : Poly V) → ShapeWitness (encoding (n := n) order vars) (shape p)
  | .var x =>
      let W := (fieldWitness (n := n) order vars 0).outputCongr Computability.encodeNat
        (fun s : Env σ n V => 2^s.level) (by intro s; simp)
      ⟨W,W,W⟩
  | .const q =>
      let W := literal (encoding (n := n) order vars) (2^constantExponent q)
      ⟨W,W,W⟩
  | .add p q => add (shapeWitness order vars p) (shapeWitness order vars q)
  | .sub p q => sub (shapeWitness order vars p) (shapeWitness order vars q)
  | .mul p q => mul (shapeWitness order vars p) (shapeWitness order vars q)

/-- Exact agreement with the existing arithmetic source compiler, so these
computed widths can be passed directly to addition/multiplication root APIs. -/
theorem shape_eq_compile (p : Poly V) (s : Env σ n V) :
    (Arithmetic.PolynomialSource.compile (fun x => ofValueRef (s.value x))
      (constant _) p).shape = shape p s := by
  rw [shape_compile]
  simp only [shape_ofValueRef,shape_constant,shape]

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialRootMachine
