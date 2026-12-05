module
public import Extensions.UniformTC0.Routes.Arithmetic.ValueRefDescriptorQuery

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ValueRefRootMachine
open RV.Extensions Structured Machines Machines.NumericExpression
open ValueRefDescriptorQuery
noncomputable section

/-- Numeric reference coordinates. Neither a bit value nor a parsed answer
is included: these are addresses of physical input fields. -/
structure Query where
  level : Nat
  referenceTag : Nat
  relation : Nat
  time : Nat
  row : Nat
  coordinate : Nat
  part : Nat
  bit : Nat

def fields (q : Query) : Fin 8 → Nat :=
  ![2^q.level,q.referenceTag,q.relation,q.time,q.row,q.coordinate,q.part,q.bit]
def encoding (q : Query) : List Bool := RecordProjection.encodeRecord (fields q)

def ofRef {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (Layout.capacity k)) (b : RatWire (Layout.capacity k)) : Query :=
  let part := bitPart b
  let bit := bitIndex b
  match r with
  | .inl (.inl i) => ⟨k,0,0,i.val,0,0,part,bit⟩
  | .inl (.inr (.inl ⟨r,i,j,a⟩)) => ⟨k,1,(order.symm r).val,i.val,j.val,a.val,part,bit⟩
  | .inl (.inr (.inr v)) => ⟨k,2,0,0,0,v.val,part,bit⟩
  | .inr _ => ⟨k,3,0,0,0,0,part,bit⟩

def env : Environment encoding 8 1 where
  value := fun i q => fields q i
  exponent := fun _ q => q.level
  valueMachine := fun i => (RecordProjection.witness i).reindex encoding fields
    (by intro q; rfl)
  powerMachine := fun _ => (RecordProjection.witness (0 : Fin 8)).reindex encoding fields
    (by intro q; rfl)

abbrev E := Expr 8 1

def physicalRank (σ : Vocabulary) (n : Nat) : E :=
  let tag : E := .ifEqual (.field 1) (.literal 0) (.literal 1)
    (.ifEqual (.field 1) (.literal 1) (.literal 3) (.literal 5))
  let arg : E := .ifEqual (.field 1) (.literal 1) (.field 5) (.literal 0)
  let free : E := .ifEqual (.field 1) (.literal 2) (.field 5) (.literal 0)
  Leaves.ValidatorWireAddressExpr.rank (Layout.relationSlots σ) (Layout.argumentSlots σ)
    (Layout.variableSlots n) 0 tag (.field 3) (.field 2) (.field 4) arg
      (.field 6) (.field 7) free

def root (σ : Vocabulary) (n : Nat) (q : Query) : ValueRefDescriptorQuery.State :=
  if q.referenceTag = 3 then ⟨q.level,1,0,q.part,q.bit,0⟩
  else ⟨q.level,0,env.evaluate (physicalRank σ n) q,0,0,0⟩

def rootRecord (σ : Vocabulary) (n : Nat) : Fin 6 → E :=
  ![.field 0,
    .ifEqual (.field 1) (.literal 3) (.literal 1) (.literal 0),
    .ifEqual (.field 1) (.literal 3) (.literal 0) (physicalRank σ n),
    .ifEqual (.field 1) (.literal 3) (.field 6) (.literal 0),
    .ifEqual (.field 1) (.literal 3) (.field 7) (.literal 0), .literal 0]

def witness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness encoding ValueRefDescriptorQuery.encoding (root σ n) :=
  (env.compileRecord 6 (rootRecord σ n)).outputCongr ValueRefDescriptorQuery.encoding
    (root σ n) (by
      intro q
      by_cases h : q.referenceTag = 3 <;>
        simp [root, h, ValueRefDescriptorQuery.encoding, Formula.DescriptorQueryMachine.nodeEncoding,
          ValueRefDescriptorQuery.fields, env, Environment.evaluate, rootRecord, Expr.eval,
          fields])

set_option maxHeartbeats 500000 in
theorem root_ofRef {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (Layout.capacity k)) (b : RatWire (Layout.capacity k)) :
    root σ n (ofRef order r b) =
      ValueRefDescriptorQuery.ofNode (ValueRefDescriptor.root order r b) := by
  rcases r with (i | (⟨r,i,j,a⟩ | v)) | u
  all_goals rcases b with u' | (bi | bi)
  all_goals simp [root, ofRef, ValueRefDescriptor.root, ValueRefDescriptorQuery.ofNode,
    bitPart, bitIndex, physicalRank, env, Environment.evaluate, Expr.eval, fields,
    Leaves.ValidatorWireAddressExpr.eval_rank, Layout.rank_val, Layout.wireAddress,
    Layout.cellAddress, Layout.ratAddress, Layout.baseAddress, Layout.relationIndex,
    Layout.argumentIndex, Layout.variableIndex, Layout.zCapacity, Layout.zRelation,
    Layout.zArgument, Layout.zVariable, Layout.capacity]

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.ValueRefRootMachine
