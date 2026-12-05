module
public import Extensions.UniformTC0.Routes.Leaves.ValidatorFamily
public import Extensions.UniformTC0.Routes.LIA.FormulaEndpoint
public import Extensions.UniformTC0.LIA.IntegerValidation

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.DenominatorOneFamily
open RV.Extensions Structured Layout Machines NumericExpression
open Formula DescriptorFamily DescriptorQueryMachine
open Leaves.ValidatorDescriptorPaddingQuery Leaves.ValidatorFamily
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- Select exactly physical denominator bits, excluding all padding. -/
def denominatorPredicate (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Leaves.ValidatorDescriptorPaddingMachine.P :=
  .and (Leaves.ValidatorDescriptorPaddingMachine.usedPredicate (n := n) order)
    (.equal Leaves.ValidatorDescriptorPaddingMachine.ratPart (.literal 2))

def zeroBitPredicate : Leaves.ValidatorDescriptorPaddingMachine.P :=
  .equal Leaves.ValidatorDescriptorPaddingMachine.bit (.literal 0)

def denominatorBit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (s : BaseState) (i : Nat) : Bool :=
  (Leaves.ValidatorDescriptorPaddingMachine.environment σ n).evaluatePredicate
    (denominatorPredicate (n := n) order) ⟨s.level,i⟩

def zeroBit (σ : Vocabulary) (n : Nat) (s : BaseState) (i : Nat) : Bool :=
  (Leaves.ValidatorDescriptorPaddingMachine.environment σ n).evaluatePredicate
    zeroBitPredicate ⟨s.level,i⟩

def rootLeaf (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (s : BaseState) (i : Nat) : LeafState :=
  if denominatorBit (n := n) order s i then
    if zeroBit σ n s i then ⟨s.level,0,i⟩ else ⟨s.level,2,i⟩
  else ⟨s.level,1,0⟩

def inputRecord : Fin 3 → Expr 3 1 := ![.field 0,.literal 0,.field 2]

def rootMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness baseChildEncoding leafEncoding
      (fun q => rootLeaf (n := n) order q.1 q.2) := by
  let D := (dropWidth (σ := σ) (n := n)).thenBool
    ((Leaves.ValidatorDescriptorPaddingMachine.environment σ n).compilePredicate
      (denominatorPredicate (n := n) order))
  let Z := (dropWidth (σ := σ) (n := n)).thenBool
    ((Leaves.ValidatorDescriptorPaddingMachine.environment σ n).compilePredicate zeroBitPredicate)
  let I := rootEnv.compileRecord 3 inputRecord
  let N := rootEnv.compileRecord 3 negRecord
  let T := rootEnv.compileRecord 3 trueRecord
  exact (WordLinearWitness.ite D (WordLinearWitness.ite Z I N) T).outputCongr leafEncoding
    (fun q => rootLeaf (n := n) order q.1 q.2) (by
      intro q
      apply congrArg RecordProjection.encodeRecord
      funext i
      cases hd : denominatorBit (n := n) order q.1 q.2 <;>
        cases hz : zeroBit σ n q.1 q.2 <;>
        fin_cases i <;>
        simp only [denominatorBit,zeroBit] at hd hz <;>
        simp only [Function.comp_apply,rootLeaf,denominatorBit,zeroBit,hd,hz,Bool.false_eq_true,ite_false,ite_true]
      all_goals rfl)

def descriptor (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :=
  DescriptorFanout.descriptor (baseDescriptor σ n) (leafDescriptor σ n)
    (rootLeaf (n := n) order) (rootMachine (n := n) order)

def contract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :=
  DescriptorFanout.contract (baseDescriptor σ n) (leafDescriptor σ n)
    (rootLeaf (n := n) order) (rootMachine (n := n) order) (leafContract σ n k)

def leaf (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Fin (width σ n k)) :
    LeafNode (width σ n k) :=
  if denominatorBit (n := n) order (paddingBaseRoot σ n k) i then
    if zeroBit σ n (paddingBaseRoot σ n k) i then .input i else .negInput i
  else .truth

def circuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    ThresholdCircuit (width σ n k) :=
  ThresholdCircuit.andMany (fun i => (leaf (n := n) order i).realize)

theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (contract (n := n) order k).Related (circuit (n := n) order k)
      ⟨paddingBaseRoot σ n k,rootLeaf (n := n) order (paddingBaseRoot σ n k) 0,0⟩ := by
  left
  refine ⟨rfl,fun i => (leaf (n := n) order i).realize,?_,rfl⟩
  intro i
  refine ⟨leaf (n := n) order i,rfl,?_⟩
  change rootLeaf (n := n) order (paddingBaseRoot σ n k) i.val =
    leafOfNode k (leaf (n := n) order i)
  cases hd : denominatorBit (n := n) order (paddingBaseRoot σ n k) i <;>
    cases hz : zeroBit σ n (paddingBaseRoot σ n k) i <;>
    simp only [rootLeaf,leaf,hd,hz,Bool.false_eq_true,ite_false,ite_true,leafOfNode] <;> rfl

def family (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Family (inputEncoding σ n) (width σ n) id where
  State := DescriptorBinary.State BaseState LeafState
  fieldCount := 2+(3+1)
  descriptor := descriptor order
  root k := ⟨paddingBaseRoot σ n k,rootLeaf (n := n) order (paddingBaseRoot σ n k) 0,0⟩
  rootMachine := DescriptorFanout.rootWitness (baseDescriptor σ n) (leafDescriptor σ n)
    (rootLeaf (n := n) order) (rootMachine (n := n) order) (paddingBaseRootMachine σ n)
  source := circuit order
  contract := contract order
  related := related order

theorem denominatorBit_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) :
    denominatorBit (n := n) order (paddingBaseRoot σ n k) i = true ↔
      Used order (unrank i) ∧ (unrank i).ratPart.val = 2 := by
  change ((Leaves.ValidatorDescriptorPaddingMachine.environment σ n).evaluatePredicate
    (Leaves.ValidatorDescriptorPaddingMachine.usedPredicate (n := n) order) ⟨k,i.val⟩ &&
    decide ((Leaves.ValidatorDescriptorPaddingMachine.environment σ n).evaluate
      Leaves.ValidatorDescriptorPaddingMachine.ratPart ⟨k,i.val⟩ = 2)) = true ↔ _
  rw [Bool.and_eq_true,Leaves.ValidatorDescriptorPaddingMachine.evaluate_usedPredicate,
    Leaves.explicitUsed_iff_used]
  apply and_congr Iff.rfl
  change decide ((Leaves.ValidatorDescriptorPaddingMachine.environment σ n).evaluate
    Leaves.ValidatorDescriptorPaddingMachine.ratPart ⟨k,i.val⟩ = 2) = true ↔ _
  rw [decide_eq_true_eq,Leaves.ValidatorDescriptorPaddingMachine.evaluate_ratPart]

theorem zeroBit_iff (i : Fin (width σ n k)) :
    zeroBit σ n (paddingBaseRoot σ n k) i = true ↔ (unrank i).bit.val = 0 := by
  change decide ((Leaves.ValidatorDescriptorPaddingMachine.environment σ n).evaluate
    Leaves.ValidatorDescriptorPaddingMachine.bit ⟨k,i.val⟩ = 0) = true ↔ _
  rw [decide_eq_true_eq,Leaves.ValidatorDescriptorPaddingMachine.evaluate_bit]

theorem eval_circuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (circuit (n := n) order k).eval bits = true ↔
      ∀ i, Used order (unrank i) → (unrank i).ratPart.val = 2 →
        bits i = decide ((unrank i).bit.val = 0) := by
  rw [circuit,ThresholdCircuit.eval_andMany]
  apply forall_congr'
  intro i
  have hd := denominatorBit_iff order i
  have hz := zeroBit_iff i
  cases hD : denominatorBit (n := n) order (paddingBaseRoot σ n k) i <;>
    cases hZ : zeroBit σ n (paddingBaseRoot σ n k) i <;>
    simp_all [leaf,LeafNode.realize,ThresholdCircuit.eval]

end
end RV.Extensions.UniformTC0.Routes.LIA.DenominatorOneFamily
