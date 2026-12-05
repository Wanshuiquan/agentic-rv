module
public import Extensions.UniformTC0.Routes.Formula.ActivityDescriptor
public import Extensions.UniformTC0.Routes.Machines.FiniteLookupExpression

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.ActivityDescriptorQuery
open RV.Extensions Structured Machines Machines.NumericExpression DescriptorQueryMachine
open ActivityDescriptor
noncomputable section

@[ext] structure State where
  level : Nat
  stage : Nat
  relation : Nat
  time : Nat
  row : Nat

def fields (s : State) : Fin 5 → Nat := ![2^s.level,s.stage,s.relation,s.time,s.row]
abbrev encoding := nodeEncoding fields
abbrev childEnc := childEncoding fields

def ofNode {σ : Vocabulary} {k : Nat} : Node σ k → State
  | .falsity => ⟨k,0,0,0,0⟩
  | .time i => ⟨k,1,0,i.val,0⟩
  | .both r i j => ⟨k,2,r.val,i.val,j.val⟩
  | .row r i j => ⟨k,3,r.val,i.val,j.val⟩

def fieldW (i : Fin 5) : WordLinearWitness encoding Computability.encodeNat
    (fun s => fields s i) :=
  (RecordProjection.witness i).reindex encoding fields (by intro s; rfl)

def env : Environment encoding 5 1 where
  value := fun i s => fields s i
  exponent := fun _ s => s.level
  valueMachine := fieldW
  powerMachine := fun _ => fieldW 0

def childEnv : Environment childEnc 6 1 where
  value := fun i q => Fin.append (fields q.1) ![q.2] i
  exponent := fun _ q => q.1.level
  valueMachine := fun i => (RecordProjection.witness i).reindex childEnc
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)
  powerMachine := fun _ => (RecordProjection.witness (0 : Fin 6)).reindex childEnc
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)

abbrev E := Expr 5 1
abbrev CE := Expr 6 1

def kindExpr : E := .ifEqual (.field 1) (.literal 0) (.literal 1)
  (.ifEqual (.field 1) (.literal 2) (.literal 3) (.literal 0))
def arityExpr : E := .ifEqual (.field 1) (.literal 2) (.literal 2) (.literal 0)

def inputExpr (σ : Vocabulary) (n : Nat) : E :=
  let rank := Leaves.ValidatorWireAddressExpr.rank (Layout.relationSlots σ)
    (Layout.argumentSlots σ) (Layout.variableSlots n) 0
  .ifEqual (.field 1) (.literal 1)
    (rank (.literal 0) (.field 3) (.literal 0) (.literal 0) (.literal 0)
      (.literal 0) (.literal 0) (.literal 0))
    (rank (.literal 2) (.field 3) (.field 2) (.field 4) (.literal 0)
      (.literal 0) (.literal 0) (.literal 0))

def childStage : CE := .ifEqual (.field 5) (.literal 0) (.literal 1) (.literal 3)
def childRelation : CE := .ifEqual (.field 5) (.literal 0) (.literal 0) (.field 2)
def childRow : CE := .ifEqual (.field 5) (.literal 0) (.literal 0) (.field 4)
def child (s : State) (i : Nat) : State :=
  ⟨s.level,childEnv.evaluate childStage (s,i),childEnv.evaluate childRelation (s,i),
    s.time,childEnv.evaluate childRow (s,i)⟩
def childRecord : Fin 5 → CE := ![.field 0,childStage,childRelation,.field 3,childRow]
def childMachine : WordLinearWitness childEnc encoding (fun q => child q.1 q.2) :=
  (childEnv.compileRecord 5 childRecord).outputCongr encoding
    (fun q => child q.1 q.2) (by intro q; rfl)

def powerMachine (a b d : Nat) : WordLinearWitness encoding Computability.encodeNat
    (fun s => 2^((a+b*s.level)*d)) := by
  let P := (fieldW 0).outputCongr (fun k => Computability.encodeNat (2^k))
    State.level (by intro s; rfl)
  let A := (PowerAffine.witness 0 0 (b*d) (a*d)).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^((a+b*s.level)*d))
    (by intro s; simp only [Function.comp_apply, id_eq]; congr 2 <;> ring)

def descriptor (σ : Vocabulary) (n a b : Nat) : Descriptor State 5 where
  fields := fields
  tag := env.evaluate kindExpr
  arity := env.evaluate arityExpr
  cutoff := env.evaluate arityExpr
  inputIndex := env.evaluate (inputExpr σ n)
  constantBit := fun _ => 0
  child := child
  exponent s := a+b*s.level
  tagMachine := env.compile kindExpr
  arityMachine := env.compile arityExpr
  cutoffMachine := env.compile arityExpr
  inputMachine := env.compile (inputExpr σ n)
  constantMachine := env.compile (.literal 0)
  childMachine := childMachine
  powerMachine := powerMachine a b

@[simp] theorem child_ofNode {σ : Vocabulary} {k : Nat}
    (d : Node σ k) (i : Fin (arity d)) :
    child (ofNode d) i.val = ofNode (children d i) := by
  cases d with
  | falsity | time _ | row _ _ _ => exact Fin.elim0 i
  | both r j l => fin_cases i <;> rfl

set_option maxHeartbeats 500000 in
theorem input_ofNode {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (d : Node σ k)
    (i : Fin (Layout.width σ n k)) (h : realize order d = .input i) :
    env.evaluate (inputExpr σ n) (ofNode d) = i.val := by
  cases d with
  | falsity | both _ _ _ => cases h
  | time j =>
    cases h
    simp [env, Environment.evaluate, Expr.eval, inputExpr, ofNode, fields,
      Leaves.ValidatorWireAddressExpr.eval_rank, Layout.rank_val, Layout.wireAddress,
      Layout.baseAddress, Layout.zCapacity, Layout.zRelation, Layout.zArgument,
      Layout.zVariable, Layout.capacity]
  | row r j l =>
    cases h
    simp [env, Environment.evaluate, Expr.eval, inputExpr, ofNode, fields,
      Leaves.ValidatorWireAddressExpr.eval_rank, Layout.rank_val, Layout.wireAddress,
      Layout.baseAddress, Layout.relationIndex, Layout.zCapacity, Layout.zRelation,
      Layout.zArgument, Layout.zVariable, Layout.capacity]

def contract (σ : Vocabulary) (n k a b : Nat)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    SourceContract (descriptor σ n a b) (Layout.width σ n k) where
  Related C s := ∃ d : Node σ k, C = realize order d ∧ s = ofNode d
  tag := by rintro C s ⟨d,rfl,rfl⟩; cases d <;> rfl
  arity := by rintro C s ⟨d,rfl,rfl⟩; cases d <;> rfl
  cutoff := by rintro C s ⟨d,rfl,rfl⟩; cases d <;> rfl
  input := by rintro i s ⟨d,hd,rfl⟩; exact input_ofNode order d i hd.symm
  constant := by
    rintro c s ⟨d,hd,rfl⟩
    cases d <;> cases hd
    rfl
  child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    let j : Fin (arity d) := Fin.cast (arity_realize order d) i
    exact ⟨children d j,child_realize order d j,child_ofNode d j⟩
  exponent_child := by rintro C s ⟨d,rfl,rfl⟩ i; rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.ActivityDescriptorQuery
