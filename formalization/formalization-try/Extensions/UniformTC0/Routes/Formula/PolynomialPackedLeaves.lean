module
public import Extensions.UniformTC0.Routes.Formula.PolynomialPackedValues
public import Extensions.UniformTC0.Routes.Formula.PolynomialLeafCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
open RV.Extensions Structured Machines RefEnvironmentMachine Arithmetic RationalBundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def variableWord (a b : Nat) (x : V) (part : Fin 3) :
    BoundedWordFamily.Word (n := n) order vars (fun s => 2^s.level) where
  bits := BoundedBitFamily.variableBit order vars a b x part
  widthWitness := (fieldWitness order vars 0).outputCongr Computability.encodeNat
    (fun s : Env σ n V => 2^s.level) (by intro s; simp)
  widthBudget N := N
  widthPolynomial := Arithmetic.PolyBound.id
  width_le s := le_rfl

def constantWord (a b : Nat) (r : ℚ) (part : Fin 3) :
    BoundedWordFamily.Word (n := n) order vars (fun _ => 2^PolynomialSource.constantExponent r) where
  bits := BoundedBitFamily.constantBit order vars a b r part
  widthWitness := PolynomialRootMachine.literal _ _
  widthBudget _ := 2^PolynomialSource.constantExponent r
  widthPolynomial := Arithmetic.PolyBound.const _
  width_le s := le_rfl

def varLeaf (a b : Nat) (x : V) : Packed (n := n) order vars :=
  ⟨fun s => ⟨2^s.level,2^s.level,2^s.level⟩,
    variableWord order vars a b x 0,variableWord order vars a b x 1,variableWord order vars a b x 2⟩
def constant (a b : Nat) (r : ℚ) : Packed (n := n) order vars :=
  ⟨fun _ => ⟨2^PolynomialSource.constantExponent r,2^PolynomialSource.constantExponent r,
      2^PolynomialSource.constantExponent r⟩,
    constantWord order vars a b r 0,constantWord order vars a b r 1,constantWord order vars a b r 2⟩

 theorem variable_values (a b : Nat) (x : V) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    values (toPacked order vars (varLeaf order vars a b x) s) bits =
      values (PolynomialSource.ofValueRef (s.value x)) (Layout.project order bits) := by
  have h (part : Fin 3) (i : Fin (2^s.level)) :=
    PolynomialLeafFamily.variableBit_eval order vars a b x part (s,i.val) bits
  apply Values.ext
  all_goals dsimp only [values,toPacked,varLeaf,variableWord,BoundedWordFamily.Word.toWord,Word.value]
  all_goals apply congrArg Structured.Arithmetic.binaryValue; funext i
  · simpa [BoundedBitFamily.variableBit,PolynomialLeafFamily.component,
      PolynomialSource.ofValueRef,PolynomialSource.ofSignedBits,DyadicExplicitMultiplication.operandWidth,i.isLt] using h 0 i
  · simpa [BoundedBitFamily.variableBit,PolynomialLeafFamily.component,
      PolynomialSource.ofValueRef,PolynomialSource.ofSignedBits,DyadicExplicitMultiplication.operandWidth,i.isLt] using h 1 i
  · simpa [BoundedBitFamily.variableBit,PolynomialLeafFamily.component,
      PolynomialSource.ofValueRef,PolynomialSource.ofSignedBits,DyadicExplicitMultiplication.operandWidth,i.isLt] using h 2 i

 theorem constant_values (a b : Nat) (r : ℚ) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) {w : Nat} (other : Fin w → Bool) :
    values (toPacked order vars (constant order vars a b r) s) bits =
      values (PolynomialSource.constant w r) other := by
  have h (part : Fin 3) (i : Fin (2^PolynomialSource.constantExponent r)) :=
    PolynomialLeafFamily.constantBit_eval order vars a b r part (s,i.val) bits
  apply Values.ext
  all_goals dsimp only [values,toPacked,constant,constantWord,BoundedWordFamily.Word.toWord,Word.value]
  all_goals apply congrArg Structured.Arithmetic.binaryValue; funext i
  all_goals simp only [BoundedBitFamily.constantBit,h]
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp [ThresholdCircuit.eval_and2,PolynomialLeafFamily.component,PolynomialSource.constant,
    PolynomialSource.ofSignedBits,PolynomialSource.constantBits,Bundle.ofSignedBits,
    DyadicExplicitMultiplication.operandWidth,i.isLt,ThresholdCircuit.eval]
end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
