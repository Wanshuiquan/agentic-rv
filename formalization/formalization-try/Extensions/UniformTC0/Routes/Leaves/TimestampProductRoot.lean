module
public import Extensions.UniformTC0.Routes.Leaves.TimestampProductDescriptor
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryRoot

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductRoot
open Structured Layout Machines Machines.NumericExpression
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open Arithmetic
open Arithmetic.DyadicExplicitMultiplication Arithmetic.DyadicMultiplicationNumeric
open Arithmetic.MultiplicationQueryDescriptor
open TimestampPairFanout
open TimestampProductDescriptor
noncomputable section
variable {σ : Vocabulary} {n : Nat}

def multiplicationQuery (q : TimestampProductFeed.Query) :
    Arithmetic.MultiplicationQueryAddress.Query := (q.1.level,0,q.2.2.2)

def multiplicationQueryWitness :
    WordLinearWitness TimestampProductFeed.encoding
      (Arithmetic.MultiplicationQueryAddress.encoding σ n)
      multiplicationQuery := by
  let P := (TimestampProductFeed.fieldWitness 0).outputCongr
    (fun k => Computability.encodeNat (2^k))
    (fun q : TimestampProductFeed.Query => q.1.level) (by intro q; rfl)
  let A := (PowerAffine.witness 0 0 3 (Model.Timed.widthOffset σ n)).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  let K := P.comp A
  let W := K.outputCongr Computability.encodeNat
    (fun q : TimestampProductFeed.Query => Layout.width σ n q.1.level) (by
      intro q
      simp only [Function.comp_apply,id_eq]
      rw [Model.Timed.width_eq_pow]
      congr 2
      omega)
  let f : Fin 3 → TimestampProductFeed.Query → Nat := fun i q =>
    Arithmetic.MultiplicationQueryAddress.fields σ n (multiplicationQuery q) i
  have F : ∀ i, WordLinearWitness TimestampProductFeed.encoding
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
      (fun j => Fin.elim0 j) i) i) i
    · exact W.outputCongr Computability.encodeNat (f 0) (by intro q; rfl)
    · exact (DescriptorBinary.literal _ 0).outputCongr
        Computability.encodeNat (f 1) (by intro q; rfl)
    · exact (TimestampProductFeed.fieldWitness 4).outputCongr
        Computability.encodeNat (f 2) (by intro q; rfl)
  exact (WordLinearWitness.record 3 f F).outputCongr
    (Arithmetic.MultiplicationQueryAddress.encoding σ n) multiplicationQuery (by
      intro q
      exact Arithmetic.MultiplicationQueryAddress.encode_fields σ n (multiplicationQuery q))

def multiplicationRoot (q : TimestampProductFeed.Query) :
    MultiplicationQueryDescriptor.State :=
  TimestampMultiplicationRoot.rawRoot q.1.level q.2.2.2

def multiplicationRootWitness :
    WordLinearWitness TimestampProductFeed.encoding
      (MultiplicationQueryDescriptor.stateEncoding σ n) multiplicationRoot :=
  TimestampMultiplicationRoot.witness
    (fun q : TimestampProductFeed.Query => q.1.level)
    (fun q : TimestampProductFeed.Query => q.2.2.2)
    multiplicationQueryWitness

def contextRoot (q : TimestampProductFeed.Query) : Ctx :=
  ⟨2^q.1.level,q.2.1,q.2.2.1,multiplicationRoot q⟩

def contextRootWitness :
    WordLinearWitness TimestampProductFeed.encoding
      (TimestampFamilyContext.ctxEncoding (MD σ n)) contextRoot := by
  exact TimestampFamilyContext.rootWitness (MD σ n)
    (fun q => 2^q.1.level) (fun q => q.2.1) (fun q => q.2.2.1) multiplicationRoot
    (TimestampProductFeed.fieldWitness 0)
    (TimestampProductFeed.fieldWitness 2)
    (TimestampProductFeed.fieldWitness 3)
    multiplicationRootWitness

def root (σ : Vocabulary) (n : Nat) (product : TimestampProductFeed.Product)
    (q : TimestampProductFeed.Query) :
    DescriptorBinary.State Ctx DescriptorTerminal.State :=
  ⟨contextRoot q,TimestampProductDescriptor.terminalRoot (σ := σ) (n := n) product (contextRoot q),0⟩

def rootWitness (product : TimestampProductFeed.Product) :
    WordLinearWitness TimestampProductFeed.encoding
      (nodeEncoding (TimestampProductDescriptor.descriptor (σ := σ) (n := n) product).fields)
      (root (σ := σ) (n := n) product) :=
  DescriptorSubstitution.rootWitness (CD σ n) TD
    (TimestampProductDescriptor.terminalRoot (σ := σ) (n := n) product)
    (TimestampProductDescriptor.terminalRootWitness product) contextRootWitness

def physicalFeed (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) {k : Nat}
    (i j : Fin (capacity k)) (q : Fin (columnSlots k)) :
    ThresholdCircuit (Layout.width σ n k) :=
  .input ⟨TimestampProductFeed.value (σ := σ) (n := n) product
    (TimestampPairFanout.root σ n k,i.val,j.val,q.val),
    TimestampProductFeed.value_lt_width (σ := σ) (n := n) order product i j q⟩

def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) {k : Nat}
    (i j : Fin (capacity k)) (q : Fin (outputWidth k)) :
    ThresholdCircuit (Layout.width σ n k) :=
  subst (physicalFeed (σ := σ) (n := n) order product i j)
    (uniformBit k q)

theorem context_related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    {k : Nat} (i j : Fin (capacity k)) (q : Fin (outputWidth k)) :
    (TimestampProductDescriptor.contextContract (σ := σ) (n := n) order k).Related
      (uniformBit k q)
      (contextRoot (TimestampPairFanout.root σ n k,i.val,j.val,q.val)) := by
  change (TimestampProductDescriptor.contextContract (σ := σ) (n := n) order k).Related
    (uniformBit k q) ⟨2^k,i.val,j.val,TimestampMultiplicationRoot.rawRoot k q.val⟩
  exact ⟨Arithmetic.MultiplicationQueryRoot.rawRoot_related k q,
    rfl,i.isLt,j.isLt⟩

theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) {k : Nat}
    (i j : Fin (capacity k)) (q : Fin (outputWidth k)) :
    (TimestampProductDescriptor.contract (σ := σ) (n := n) order product k).Related
      (source order product i j q)
      (root σ n product (TimestampPairFanout.root σ n k,i.val,j.val,q.val)) := by
  left
  refine ⟨rfl,uniformBit k q,?_,?_⟩
  · simpa [root] using context_related (σ := σ) (n := n) order i j q
  apply congrArg (fun f => subst f (uniformBit k q))
  funext x
  have hlt := TimestampProductFeed.value_lt_width (σ := σ) (n := n)
    order product i j x
  have hlt' : TimestampProductFeed.value (σ := σ) (n := n) product
      (⟨k,Layout.width σ n k⟩,i.val,j.val,x.val) < Layout.width σ n k := by
    simpa [TimestampPairFanout.root] using hlt
  simp [TimestampProductDescriptor.feed,TimestampProductDescriptor.feedRank,
    physicalFeed,root,contextRoot,multiplicationRoot,
    TimestampMultiplicationRoot.rawRoot,TimestampPairFanout.root,hlt,hlt']

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductRoot
