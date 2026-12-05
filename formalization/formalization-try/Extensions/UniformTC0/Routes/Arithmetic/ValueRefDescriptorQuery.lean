module
public import Extensions.UniformTC0.Routes.Arithmetic.ValueRefDescriptor
public import Extensions.UniformTC0.Routes.Leaves.ValidatorWireAddressExpr
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ValueRefDescriptorQuery
open RV.Extensions Structured Machines Machines.NumericExpression
open Formula.DescriptorQueryMachine ValueRefDescriptor
noncomputable section

@[ext] structure State where
  level : Nat
  stage : Nat
  physical : Nat
  part : Nat
  bit : Nat
  time : Nat

def fields (s : State) : Fin 6 → Nat :=
  ![2^s.level,s.stage,s.physical,s.part,s.bit,s.time]
abbrev encoding := nodeEncoding fields
abbrev childEnc := childEncoding fields

def bitPart {N : Nat} : RatWire N → Nat
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2

def bitIndex {N : Nat} : RatWire N → Nat
  | .inl _ => 0 | .inr (.inl i) => i.val | .inr (.inr i) => i.val

def ofNode {σ : Vocabulary} {n k : Nat} : Node σ n k → State
  | .input i => ⟨k,0,i.val,0,0,0⟩
  | .query b => ⟨k,1,0,bitPart b,bitIndex b,0⟩
  | .selected b i => ⟨k,2,0,bitPart b,bitIndex b,i.val⟩
  | .selector i => ⟨k,3,0,0,0,i.val⟩
  | .timestamp b i => ⟨k,4,0,bitPart b,bitIndex b,i.val⟩

def fieldW (i : Fin 6) : WordLinearWitness encoding Computability.encodeNat
    (fun s => fields s i) :=
  (RecordProjection.witness i).reindex encoding fields (by intro s; rfl)

def env : Environment encoding 6 1 where
  value := fun i s => fields s i
  exponent := fun _ s => s.level
  valueMachine := fieldW
  powerMachine := fun _ => fieldW 0

def childEnv : Environment childEnc 7 1 where
  value := fun i q => Fin.append (fields q.1) ![q.2] i
  exponent := fun _ q => q.1.level
  valueMachine := fun i => (RecordProjection.witness i).reindex childEnc
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)
  powerMachine := fun _ => (RecordProjection.witness (0 : Fin 7)).reindex childEnc
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)

abbrev E := Expr 6 1
abbrev CE := Expr 7 1

def kindExpr : E := .ifEqual (.field 1) (.literal 1) (.literal 3)
  (.ifEqual (.field 1) (.literal 2) (.literal 3) (.literal 0))
def arityExpr : E := .ifEqual (.field 1) (.literal 1) (.power 0)
  (.ifEqual (.field 1) (.literal 2) (.literal 2) (.literal 0))
def cutoffExpr : E := .ifEqual (.field 1) (.literal 1) (.literal 1)
  (.ifEqual (.field 1) (.literal 2) (.literal 2) (.literal 0))

def inputExpr (σ : Vocabulary) (n : Nat) : E :=
  let rank := Leaves.ValidatorWireAddressExpr.rank (Layout.relationSlots σ)
    (Layout.argumentSlots σ) (Layout.variableSlots n) 0
  .ifEqual (.field 1) (.literal 0) (.field 2)
    (.ifEqual (.field 1) (.literal 3)
      (rank (.literal 4) (.field 5) (.literal 0) (.literal 0) (.literal 0)
        (.literal 0) (.literal 0) (.literal 0))
      (.ifEqual (.field 1) (.literal 4)
        (rank (.literal 1) (.field 5) (.literal 0) (.literal 0) (.literal 0)
          (.field 3) (.field 4) (.literal 0)) (.literal 0)))

def childStage : CE := .ifEqual (.field 1) (.literal 1) (.literal 2)
  (.ifEqual (.field 1) (.literal 2)
    (.ifEqual (.field 6) (.literal 0) (.literal 3) (.literal 4)) (.field 1))
def childPart : CE := .ifEqual (.field 1) (.literal 2)
  (.ifEqual (.field 6) (.literal 0) (.literal 0) (.field 3)) (.field 3)
def childBit : CE := .ifEqual (.field 1) (.literal 2)
  (.ifEqual (.field 6) (.literal 0) (.literal 0) (.field 4)) (.field 4)
def childTime : CE := .ifEqual (.field 1) (.literal 1) (.field 6) (.field 5)

def child (s : State) (i : Nat) : State :=
  ⟨s.level, childEnv.evaluate childStage (s,i), s.physical,
    childEnv.evaluate childPart (s,i), childEnv.evaluate childBit (s,i),
    childEnv.evaluate childTime (s,i)⟩

def childRecord : Fin 6 → CE :=
  ![.field 0,childStage,.field 2,childPart,childBit,childTime]

def childMachine : WordLinearWitness childEnc encoding (fun q => child q.1 q.2) :=
  (childEnv.compileRecord 6 childRecord).outputCongr encoding
    (fun q => child q.1 q.2) (by intro q; rfl)

def powerMachine (a b d : Nat) : WordLinearWitness encoding Computability.encodeNat
    (fun s => 2^((a+b*s.level)*d)) := by
  let P := (fieldW 0).outputCongr (fun k => Computability.encodeNat (2^k))
    State.level (by intro s; rfl)
  let A := (PowerAffine.witness 0 0 (b*d) (a*d)).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^((a+b*s.level)*d)) (by intro s; simp only [Function.comp_apply, id_eq]; congr 2 <;> ring)

def descriptor (σ : Vocabulary) (n a b : Nat) : Descriptor State 6 where
  fields := fields
  tag := env.evaluate kindExpr
  arity := env.evaluate arityExpr
  cutoff := env.evaluate cutoffExpr
  inputIndex := env.evaluate (inputExpr σ n)
  constantBit := fun _ => 0
  child := child
  exponent s := a+b*s.level
  tagMachine := env.compile kindExpr
  arityMachine := env.compile arityExpr
  cutoffMachine := env.compile cutoffExpr
  inputMachine := env.compile (inputExpr σ n)
  constantMachine := env.compile (.literal 0)
  childMachine := childMachine
  powerMachine := powerMachine a b

@[simp] theorem child_ofNode {σ : Vocabulary} {n k : Nat}
    (d : Node σ n k) (i : Fin (arity d)) :
    child (ofNode d) i.val = ofNode (children d i) := by
  cases d with
  | input _ | selector _ | timestamp _ _ => exact Fin.elim0 i
  | query b => rfl
  | selected b j =>
    fin_cases i <;> rfl

@[simp] theorem kind_ofNode {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (d : Node σ n k) :
    env.evaluate kindExpr (ofNode d) = sourceTag (realize order d) := by
  cases d <;> rfl
@[simp] theorem arity_ofNode {σ : Vocabulary} {n k : Nat} (d : Node σ n k) :
    env.evaluate arityExpr (ofNode d) = arity d := by cases d <;> rfl
@[simp] theorem cutoff_ofNode {σ : Vocabulary} {n k : Nat} (d : Node σ n k) :
    env.evaluate cutoffExpr (ofNode d) = cutoff d := by cases d <;> rfl

set_option maxHeartbeats 500000 in
theorem input_ofNode {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (d : Node σ n k)
    (i : Fin (Layout.width σ n k)) (h : realize order d = .input i) :
    env.evaluate (inputExpr σ n) (ofNode d) = i.val := by
  cases d with
  | input j => cases h; rfl
  | query b => cases h
  | selected b j => cases h
  | selector j =>
    cases h
    simp [env, Environment.evaluate, Expr.eval, inputExpr, ofNode, fields,
      Leaves.ValidatorWireAddressExpr.eval_rank,
      Layout.rank_val, Layout.wireAddress, Layout.baseAddress,
      Layout.zCapacity, Layout.zRelation, Layout.zArgument, Layout.zVariable,
      Layout.capacity]
  | timestamp b j =>
    cases h
    rcases b with u | (i | i)
    all_goals simp [env, Environment.evaluate, Expr.eval, inputExpr, ofNode, fields,
      bitPart, bitIndex, Leaves.ValidatorWireAddressExpr.eval_rank,
      Layout.rank_val, Layout.wireAddress, Layout.cellAddress, Layout.ratAddress,
      Layout.baseAddress, Layout.zCapacity, Layout.zRelation, Layout.zArgument,
      Layout.zVariable, Layout.capacity]

def contract (σ : Vocabulary) (n k a b : Nat)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    SourceContract (descriptor σ n a b) (Layout.width σ n k) where
  Related C s := ∃ d : Node σ n k, C = realize order d ∧ s = ofNode d
  tag := by rintro C s ⟨d,rfl,rfl⟩; exact kind_ofNode order d
  arity := by
    rintro C s ⟨d,rfl,rfl⟩
    simpa [descriptor] using (arity_realize order d).symm
  cutoff := by
    rintro C s ⟨d,rfl,rfl⟩
    simpa [descriptor] using (cutoff_realize order d).symm
  input := by
    rintro i s ⟨d,hd,rfl⟩
    exact input_ofNode order d i hd.symm
  constant := by
    rintro c s ⟨d,hd,rfl⟩
    cases d <;> cases hd
  child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    let j : Fin (arity d) := Fin.cast (arity_realize order d) i
    refine ⟨children d j, ?_, ?_⟩
    · exact child_realize order d j
    · exact child_ofNode d j
  exponent_child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    rfl

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.ValueRefDescriptorQuery
