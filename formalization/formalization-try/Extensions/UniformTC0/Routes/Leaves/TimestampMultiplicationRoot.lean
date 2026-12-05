module
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryDescriptor
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryAddressMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampMultiplicationRoot
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
open RV.Extensions.UniformTC0.Routes.Arithmetic
open Arithmetic.DyadicExplicitMultiplication
open Arithmetic.DyadicMultiplicationNumeric
open Arithmetic.MultiplicationQuery
open Arithmetic.MultiplicationQueryAddress
open Arithmetic.MultiplicationQueryDescriptor
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- Total numeric output-port decoder.  On malformed large ports it still
produces a bounded descriptor node, while every legal port is the semantic
multiplication output root. -/
def rawNode (k port : Nat) : Node k :=
  if port < bitSlots k then .truth1 (.zero port)
  else .select (port / bitSlots k - 1) (port % bitSlots k)

@[simp] theorem rawNode_bounded (k port : Nat) : NodeBounded (rawNode k port) := by
  by_cases h : port < bitSlots k
  · simp [rawNode,h,NodeBounded,TableBounded,h]
  · rw [rawNode,if_neg h]
    exact Nat.mod_lt _ (by simp [bitSlots])

def rawRoot (k port : Nat) : MultiplicationQueryDescriptor.State :=
  ⟨k,rawNode k port,rawNode_bounded k port⟩

@[simp] theorem encode_rawNode (k port : Nat) :
    encodeNode (rawNode k port) = decodedRootCode k port := by
  by_cases h : port < bitSlots k
  · simp [rawNode,decodedRootCode,h,encodeNode,encodeTable,Nat.mod_eq_of_lt h]
  · simp [rawNode,decodedRootCode,h,MultiplicationQuery.encodeNode]

@[simp] theorem fields_rawRoot (k port : Nat) :
    MultiplicationQueryDescriptor.fields σ n (rawRoot k port) =
      Fin.cons (Layout.width σ n k) (decodedRootFields k port) := by
  funext i
  refine Fin.cases (by rfl) (fun j => ?_) i
  rw [show MultiplicationQueryDescriptor.fields σ n (rawRoot k port) j.succ =
    nodeRecord (encodeNode (rawNode k port)) j by rfl,encode_rawNode]
  by_cases h : port < bitSlots k <;>
    fin_cases j <;>
    simp [nodeRecord,decodedRootFields,decodedRootCode,h,
      MultiplicationQuery.nodeTagCode,MultiplicationQuery.tableTagCode,
      MultiplicationQuery.flagCode] <;> rfl

@[simp] theorem rawNode_eq_root (k : Nat) (q : Fin (outputWidth k)) :
    rawNode k q.val = root k q := by
  rw [← decodeNode_encodeNode (rawNode k q.val),
    ← decodeNode_encodeNode (root k q),encode_rawNode,
    decodedRootCode_eq_root k q.val q.isLt]

@[simp] theorem rawRoot_eq_root (k : Nat) (q : Fin (outputWidth k)) :
    rawRoot k q.val =
      ⟨k,root k q,by rw [← rawNode_eq_root k q]; exact rawNode_bounded k q.val⟩ := by
  simp [rawRoot]

/-- Generic charged multiplication-root constructor.  The caller supplies the
actual three-field multiplication query `[width, gate, port]`; the gate field
is ignored by the root decoder but is still read and charged. -/
def witness {X : Type} {ix : X → List Bool}
    (level port : X → Nat)
    (Q : WordLinearWitness ix (Arithmetic.MultiplicationQueryAddress.encoding σ n)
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
            change Computability.encodeNat
              ((fun i => (environment σ n).evaluate (Expr.rootNode i)
                (level x,0,port x)) j) = _
            have hroot := congrFun (rootNode_exact σ n (level x,0,port x)) j
            have hfields := congrFun
              (fields_rawRoot (σ := σ) (n := n) (level x) (port x)) j.succ
            exact (congrArg Computability.encodeNat hroot).trans
              (congrArg Computability.encodeNat hfields.symm))
  exact (WordLinearWitness.record 8 f F).outputCongr
    (MultiplicationQueryDescriptor.stateEncoding σ n)
    (fun x => rawRoot (level x) (port x)) (by intro x; rfl)

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampMultiplicationRoot
