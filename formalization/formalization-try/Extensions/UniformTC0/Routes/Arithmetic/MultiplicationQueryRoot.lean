module
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryDescriptor
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryAddressMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryRoot
open RV.Extensions Machines Formula.DescriptorQueryMachine
open DyadicExplicitMultiplication DyadicMultiplicationNumeric
open MultiplicationQuery MultiplicationQueryAddress MultiplicationQueryDescriptor
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- A total numeric root decoder.  Legal output ports decode to the semantic
multiplication root; larger ports still produce a bounded descriptor state. -/
def rawNode (k port : Nat) : Node k :=
  if port < bitSlots k then .truth1 (.zero port)
  else .select (port / bitSlots k - 1) (port % bitSlots k)

theorem rawNode_bounded (k port : Nat) : NodeBounded (rawNode k port) := by
  by_cases h : port < bitSlots k
  · simp only [rawNode, h, if_pos, NodeBounded, TableBounded]
  · simp only [rawNode, h, if_neg, NodeBounded]
    exact Nat.mod_lt _ (by simp [bitSlots])

def rawRoot (k port : Nat) : MultiplicationQueryDescriptor.State :=
  ⟨k,rawNode k port,rawNode_bounded k port⟩

theorem encode_rawNode (k port : Nat) :
    encodeNode (rawNode k port) = decodedRootCode k port := by
  by_cases h : port < bitSlots k
  · simp [rawNode,decodedRootCode,h,encodeNode,encodeTable,Nat.mod_eq_of_lt h]
  · simp [rawNode,decodedRootCode,h,encodeNode]

theorem decodedRootFields_eq_record (k port : Nat) :
    decodedRootFields k port = nodeRecord (encodeNode (rawNode k port)) := by
  rw [encode_rawNode]
  by_cases h : port < bitSlots k <;> funext i <;> fin_cases i <;>
    simp [decodedRootFields,decodedRootCode,nodeRecord,h,
      MultiplicationQuery.nodeTagCode,MultiplicationQuery.tableTagCode,
      MultiplicationQuery.flagCode,MultiplicationQueryAddress.nodeTagCode]

theorem fields_rawRoot (k port : Nat) :
    MultiplicationQueryDescriptor.fields σ n (rawRoot k port) =
      Fin.cons (Layout.width σ n k) (decodedRootFields k port) := by
  funext i
  refine Fin.cases (by rfl) (fun j => ?_) i
  change nodeRecord (encodeNode (rawNode k port)) j = decodedRootFields k port j
  rw [decodedRootFields_eq_record]

theorem rawNode_eq_root (k : Nat) (q : Fin (outputWidth k)) :
    rawNode k q.val = root k q := by
  rw [← decodeNode_encodeNode (rawNode k q.val),
    ← decodeNode_encodeNode (root k q),encode_rawNode,
    decodedRootCode_eq_root k q.val q.isLt]

theorem rawRoot_related (k : Nat) (q : Fin (outputWidth k)) :
    (MultiplicationQueryDescriptor.sourceContract σ n k).Related
      (uniformBit k q) (rawRoot k q.val) := by
  refine ⟨rfl,?_⟩
  apply heq_of_eq
  change uniformBit k q = realize (rawNode k q.val)
  rw [rawNode_eq_root,realize_root]

/-- Charged construction of the exact descriptor root from a serialized
three-field multiplication query `[width,0,port]`. -/
def witness {X : Type} {ix : X → List Bool}
    (level port : X → Nat)
    (Q : WordLinearWitness ix (MultiplicationQueryAddress.encoding σ n)
      (fun x => (level x,0,port x))) :
    WordLinearWitness ix (MultiplicationQueryDescriptor.stateEncoding σ n)
      (fun x => rawRoot (level x) (port x)) := by
  let N := Q.comp (rootNodeWitness σ n)
  let W := Q.comp (fieldWitness σ n 0)
  let f : Fin 8 → X → Nat := fun i x =>
    MultiplicationQueryDescriptor.fields σ n (rawRoot (level x) (port x)) i
  have F : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact W.outputCongr Computability.encodeNat (f 0) (by intro x; rfl)
    · exact (N.comp ((RecordProjection.witness j).reindex
        RecordProjection.encodeRecord id (by intro r; rfl))).outputCongr
          Computability.encodeNat (f j.succ) (by
            intro x
            apply congrArg Computability.encodeNat
            change ((fun i => (environment σ n).evaluate (Expr.rootNode i)
              (level x,0,port x)) j) =
                nodeRecord (encodeNode (rawNode (level x) (port x))) j
            calc
              _ = decodedRootFields (level x) (port x) j :=
                congrFun (rootNode_exact σ n (level x,0,port x)) j
              _ = _ := congrFun (decodedRootFields_eq_record (level x) (port x)) j)
  exact (WordLinearWitness.record 8 f F).outputCongr
    (MultiplicationQueryDescriptor.stateEncoding σ n)
    (fun x => rawRoot (level x) (port x)) (by intro x; rfl)

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryRoot
