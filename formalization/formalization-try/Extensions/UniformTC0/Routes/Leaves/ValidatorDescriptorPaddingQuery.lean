module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorPaddingMachine
public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorQuery
public import Extensions.UniformTC0.Routes.Formula.DescriptorFanout

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorPaddingQuery

open Structured Layout Machines Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

structure BaseState where
  level : Nat
  widthValue : Nat

def baseFields (s : BaseState) : Fin 2 → Nat := ![2^s.level,s.widthValue]
abbrev baseEncoding := nodeEncoding baseFields
abbrev baseChildEncoding := childEncoding baseFields

def baseField (i : Fin 2) :
    WordLinearWitness baseEncoding Computability.encodeNat (fun s => baseFields s i) :=
  (RecordProjection.witness i).reindex baseEncoding baseFields (by intro s; rfl)

def baseChild (s : BaseState) (_ : Nat) := s

def baseChildMachine : WordLinearWitness baseChildEncoding baseEncoding
    (fun q => baseChild q.1 q.2) := by
  let f := fun i (q : BaseState × Nat) => baseFields q.1 i
  have W : ∀ i, WordLinearWitness baseChildEncoding Computability.encodeNat (f i) :=
    fun i => ((RecordProjection.witness (i.castAdd 1)).reindex baseChildEncoding
      (fun q => Fin.append (baseFields q.1) ![q.2]) (by intro q; rfl)).outputCongr
        Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record 2 f W).outputCongr baseEncoding
    (fun q => baseChild q.1 q.2) (by intro q; rfl)

def basePowerMachine (σ : Vocabulary) (n d : Nat) :
    WordLinearWitness baseEncoding Computability.encodeNat
      (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) := by
  let P := (baseField 0).outputCongr (fun j => Computability.encodeNat (2^j))
    BaseState.level (by intro s; simp [baseFields])
  let e := (ValidatorQueryDescriptor.sizeBounds σ n).exponent
  let b := ValidatorQueryNumeric.exponentOffset σ n
  let A := (Machines.PowerAffine.witness 0 0 (d*e) (d*b)).reindex
    (fun j => Computability.encodeNat (2^j)) id (by intro j; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) (by
      intro s
      apply congrArg Computability.encodeNat
      apply congrArg (fun x => 2^x)
      dsimp [e,b]
      unfold ValidatorQueryNumeric.exponentOffset ValidatorQueryDescriptor.radixExponent
      ring)

def baseDescriptor (σ : Vocabulary) (n : Nat) : Descriptor BaseState 2 where
  fields := baseFields
  tag _ := 3
  arity := BaseState.widthValue
  cutoff := BaseState.widthValue
  inputIndex _ := 0
  constantBit _ := 0
  child := baseChild
  exponent s := ValidatorQueryDescriptor.radixExponent σ n s.level
  tagMachine := (WordConstant.witness baseEncoding (Computability.encodeNat 3)).outputCongr
    Computability.encodeNat (fun _ : BaseState => 3) (by intro s; rfl)
  arityMachine := baseField 1
  cutoffMachine := baseField 1
  inputMachine := (WordConstant.witness baseEncoding (Computability.encodeNat 0)).outputCongr
    Computability.encodeNat (fun _ : BaseState => 0) (by intro s; rfl)
  constantMachine := (WordConstant.witness baseEncoding (Computability.encodeNat 0)).outputCongr
    Computability.encodeNat (fun _ : BaseState => 0) (by intro s; rfl)
  childMachine := baseChildMachine
  powerMachine := basePowerMachine σ n

inductive LeafNode (w : Nat) where
  | truth
  | negInput (i : Fin w)
  | input (i : Fin w)

def LeafNode.realize {w : Nat} : LeafNode w → ThresholdCircuit w
  | .truth => .const true
  | .negInput i => .neg (.input i)
  | .input i => .input i

structure LeafState where
  level : Nat
  code : Nat
  rank : Nat

def leafFields (s : LeafState) : Fin 3 → Nat := ![2^s.level,s.code,s.rank]
abbrev leafEncoding := nodeEncoding leafFields
abbrev leafChildEncoding := childEncoding leafFields

def leafEnv : Environment leafEncoding 3 1 where
  value := fun i s => leafFields s i
  exponent := fun _ s => s.level
  valueMachine := fun i => (RecordProjection.witness i).reindex leafEncoding leafFields
    (by intro s; rfl)
  powerMachine := fun _ => ((RecordProjection.witness (0 : Fin 3)).reindex
    leafEncoding leafFields (by intro s; rfl)).outputCongr Computability.encodeNat
      (fun s : LeafState => 2^s.level) (by intro s; simp [leafFields])

def leafChildEnv : Environment leafChildEncoding 4 1 where
  value := fun i q => Fin.append (leafFields q.1) ![q.2] i
  exponent := fun _ q => q.1.level
  valueMachine := fun i => (RecordProjection.witness i).reindex leafChildEncoding
    (fun q => Fin.append (leafFields q.1) ![q.2]) (by intro q; rfl)
  powerMachine := fun _ => ((RecordProjection.witness (0 : Fin 4)).reindex
    leafChildEncoding (fun q => Fin.append (leafFields q.1) ![q.2])
      (by intro q; rfl)).outputCongr Computability.encodeNat
        (fun q : LeafState × Nat => 2^q.1.level) (by intro q; change Computability.encodeNat (leafFields q.1 0) = _; simp [leafFields])

def leafArity : Expr 3 1 := .ifEqual (.field 1) (.literal 2) (.literal 1) (.literal 0)
def leafConstant : Expr 3 1 := .ifEqual (.field 1) (.literal 1) (.literal 1) (.literal 0)
def leafNextCode : Expr 4 1 := .ifEqual (.field 1) (.literal 2)
  (.ifEqual (.field 3) (.literal 0) (.literal 0) (.field 1)) (.field 1)
def leafNextRecord : Fin 3 → Expr 4 1 := ![.field 0,leafNextCode,.field 2]

def leafChild (s : LeafState) (slot : Nat) : LeafState :=
  ⟨s.level,leafChildEnv.evaluate leafNextCode (s,slot),s.rank⟩

def leafChildMachine : WordLinearWitness leafChildEncoding leafEncoding
    (fun q => leafChild q.1 q.2) :=
  (leafChildEnv.compileRecord 3 leafNextRecord).outputCongr leafEncoding
    (fun q => leafChild q.1 q.2) (by intro q; rfl)

def leafPowerMachine (σ : Vocabulary) (n d : Nat) :
    WordLinearWitness leafEncoding Computability.encodeNat
      (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) := by
  let P := ((RecordProjection.witness (0 : Fin 3)).reindex leafEncoding leafFields
    (by intro s; rfl)).outputCongr (fun j => Computability.encodeNat (2^j))
      LeafState.level (by intro s; simp [leafFields])
  let e := (ValidatorQueryDescriptor.sizeBounds σ n).exponent
  let b := ValidatorQueryNumeric.exponentOffset σ n
  let A := (Machines.PowerAffine.witness 0 0 (d*e) (d*b)).reindex
    (fun j => Computability.encodeNat (2^j)) id (by intro j; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) (by
      intro s
      apply congrArg Computability.encodeNat
      apply congrArg (fun x => 2^x)
      dsimp [e,b]
      unfold ValidatorQueryNumeric.exponentOffset ValidatorQueryDescriptor.radixExponent
      ring)

def leafDescriptor (σ : Vocabulary) (n : Nat) : Descriptor LeafState 3 where
  fields := leafFields
  tag := LeafState.code
  arity s := leafEnv.evaluate leafArity s
  cutoff _ := 0
  inputIndex := LeafState.rank
  constantBit s := leafEnv.evaluate leafConstant s
  child := leafChild
  exponent s := ValidatorQueryDescriptor.radixExponent σ n s.level
  tagMachine := leafEnv.compile (.field 1)
  arityMachine := leafEnv.compile leafArity
  cutoffMachine := leafEnv.compile (.literal 0)
  inputMachine := leafEnv.compile (.field 2)
  constantMachine := leafEnv.compile leafConstant
  childMachine := leafChildMachine
  powerMachine := leafPowerMachine σ n

def leafOfNode {w : Nat} (level : Nat) : LeafNode w → LeafState
  | .truth => ⟨level,1,0⟩
  | .negInput i => ⟨level,2,i.val⟩
  | .input i => ⟨level,0,i.val⟩

@[simp] theorem leafChild_ofNode {w : Nat} (level : Nat) (d : LeafNode w)
    (i : Fin (Arithmetic.ArithmeticSourceDescriptor.arity d.realize)) :
    leafChild (leafOfNode level d) i.val =
      match d with
      | .negInput j => leafOfNode level (.input j)
      | _ => leafOfNode level d := by
  cases d with
  | truth | input => exact Fin.elim0 i
  | negInput j => fin_cases i; rfl

def leafContract (σ : Vocabulary) (n k : Nat) :
    SourceContract (leafDescriptor σ n) (width σ n k) where
  Related C s := ∃ d : LeafNode (width σ n k), C = d.realize ∧ s = leafOfNode k d
  tag := by rintro C s ⟨d,rfl,rfl⟩; cases d <;> rfl
  arity := by rintro C s ⟨d,rfl,rfl⟩; cases d <;> rfl
  cutoff := by rintro C s ⟨d,rfl,rfl⟩; cases d <;> rfl
  input := by rintro i s ⟨d,hd,rfl⟩; cases d <;> cases hd; rfl
  constant := by rintro b s ⟨d,hd,rfl⟩; cases d <;> cases hd; rfl
  child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    cases d with
    | truth | input => exact Fin.elim0 i
    | negInput j =>
      refine ⟨.input j,rfl,?_⟩
      fin_cases i
      rfl
  exponent_child := by rintro C s ⟨d,rfl,rfl⟩ i; cases d <;> rfl

/-- The root leaf is true on semantic coordinates and `¬input` on padding. -/
def rootLeaf (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : BaseState) (slot : Nat) : LeafState :=
  if (ValidatorDescriptorPaddingMachine.environment σ n).evaluatePredicate
      (ValidatorDescriptorPaddingMachine.usedPredicate (n := n) order) ⟨s.level,slot⟩
  then ⟨s.level,1,0⟩ else ⟨s.level,2,slot⟩

def dropWidth : WordLinearWitness baseChildEncoding
    ValidatorDescriptorPaddingMachine.encoding (fun q =>
      (⟨q.1.level,q.2⟩ : ValidatorDescriptorPaddingMachine.Query σ n)) := by
  let f : Fin 2 → BaseState × Nat → Nat := ![fun q => 2^q.1.level,Prod.snd]
  have W : ∀ i, WordLinearWitness baseChildEncoding Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) i
    · exact ((RecordProjection.witness (0 : Fin 3)).reindex baseChildEncoding
        (fun q => Fin.append (baseFields q.1) ![q.2]) (by intro q; rfl)).outputCongr
          Computability.encodeNat (f 0) (by intro q; change Computability.encodeNat (baseFields q.1 0) = _; simp [f,baseFields])
    · exact ((RecordProjection.witness (2 : Fin 3)).reindex baseChildEncoding
        (fun q => Fin.append (baseFields q.1) ![q.2]) (by intro q; rfl)).outputCongr
          Computability.encodeNat (f 1) (by intro q; change Computability.encodeNat q.2 = Computability.encodeNat q.2; rfl)
  exact (WordLinearWitness.record 2 f W).outputCongr
    ValidatorDescriptorPaddingMachine.encoding
    (fun q => (⟨q.1.level,q.2⟩ : ValidatorDescriptorPaddingMachine.Query σ n))
    (by intro q; rfl)

def rootEnv : Environment baseChildEncoding 3 1 where
  value := fun i q => Fin.append (baseFields q.1) ![q.2] i
  exponent := fun _ q => q.1.level
  valueMachine := fun i => (RecordProjection.witness i).reindex baseChildEncoding
    (fun q => Fin.append (baseFields q.1) ![q.2]) (by intro q; rfl)
  powerMachine := fun _ => ((RecordProjection.witness (0 : Fin 3)).reindex
    baseChildEncoding (fun q => Fin.append (baseFields q.1) ![q.2])
      (by intro q; rfl)).outputCongr Computability.encodeNat
        (fun q : BaseState × Nat => 2^q.1.level) (by intro q; change Computability.encodeNat (baseFields q.1 0) = _; simp [baseFields])

def trueRecord : Fin 3 → Expr 3 1 := ![.field 0,.literal 1,.literal 0]
def negRecord : Fin 3 → Expr 3 1 := ![.field 0,.literal 2,.field 2]

def rootMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness baseChildEncoding leafEncoding
      (fun q => rootLeaf (n := n) order q.1 q.2) := by
  let B := (dropWidth (σ := σ) (n := n)).thenBool
    (ValidatorDescriptorPaddingMachine.usedWitness (n := n) order)
  let T := rootEnv.compileRecord 3 trueRecord
  let F := rootEnv.compileRecord 3 negRecord
  exact (WordLinearWitness.ite B T F).outputCongr leafEncoding
    (fun q => rootLeaf (n := n) order q.1 q.2) (by
      intro q
      apply congrArg RecordProjection.encodeRecord
      funext i
      by_cases h : (ValidatorDescriptorPaddingMachine.environment σ n).evaluatePredicate
        (ValidatorDescriptorPaddingMachine.usedPredicate (n := n) order) ⟨q.1.level,q.2⟩ = true
      · fin_cases i <;> simp [h,rootLeaf,rootEnv,trueRecord,negRecord,baseFields,
          NumericExpression.Environment.evaluate,NumericExpression.Expr.eval] <;> rfl
      · fin_cases i <;> simp [h,rootLeaf,rootEnv,trueRecord,negRecord,baseFields,
          NumericExpression.Environment.evaluate,NumericExpression.Expr.eval] <;> rfl)

def paddingDescriptor (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :=
  Formula.DescriptorFanout.descriptor (baseDescriptor σ n) (leafDescriptor σ n)
    (rootLeaf (n := n) order) (rootMachine (n := n) order)

def paddingContract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :=
  Formula.DescriptorFanout.contract (baseDescriptor σ n) (leafDescriptor σ n)
    (rootLeaf (n := n) order) (rootMachine (n := n) order) (leafContract σ n k)

theorem padding_related_root (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (paddingContract (σ := σ) (n := n) order k).Related (paddingCircuit order)
      ⟨⟨k,width σ n k⟩,rootLeaf (n := n) order ⟨k,width σ n k⟩ 0,0⟩ := by
  classical
  left
  refine ⟨rfl, fun i => if Used order (unrank i) then .const true else .neg (.input i), ?_, rfl⟩
  intro i
  by_cases hu : Used order (unrank i)
  · refine ⟨.truth, by simp [hu, LeafNode.realize], ?_⟩
    unfold rootLeaf
    rw [← explicitUsed_iff_used order (unrank i)] at hu
    have hp := ValidatorDescriptorPaddingMachine.evaluate_usedPredicate
      (σ := σ) (n := n) order i
    rw [hp.mpr hu]
    rfl
  · refine ⟨.negInput i, by simp [hu, LeafNode.realize], ?_⟩
    unfold rootLeaf
    have hne : ¬ ExplicitUsed order (unrank i) := by
      rwa [explicitUsed_iff_used order (unrank i)]
    have hp := ValidatorDescriptorPaddingMachine.evaluate_usedPredicate
      (σ := σ) (n := n) order i
    have hb : (ValidatorDescriptorPaddingMachine.environment σ n).evaluatePredicate
        (ValidatorDescriptorPaddingMachine.usedPredicate (n := n) order) ⟨k,i.val⟩ = false := by
      cases hq : (ValidatorDescriptorPaddingMachine.environment σ n).evaluatePredicate
        (ValidatorDescriptorPaddingMachine.usedPredicate (n := n) order) ⟨k,i.val⟩
      · rfl
      · exact (hne (hp.mp hq)).elim
    rw [hb]
    rfl

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorPaddingQuery
