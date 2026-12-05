module
public import Extensions.UniformTC0.Routes.Leaves.TimestampMultiplicationRoot
public import Extensions.UniformTC0.Routes.Leaves.TimestampProductFeed
public import Extensions.UniformTC0.Routes.Leaves.TimestampFamilyContext
public import Extensions.UniformTC0.Routes.Formula.DescriptorDynamicSubstitution
public import Extensions.UniformTC0.Routes.Formula.DescriptorTerminal

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductDescriptor
open Structured Layout Machines
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open Arithmetic
open Arithmetic.DyadicExplicitMultiplication Arithmetic.DyadicMultiplicationNumeric
open Arithmetic.MultiplicationQueryDescriptor
open TimestampPairFanout
noncomputable section
variable {σ : Vocabulary} {n : Nat}

def MD (σ : Vocabulary) (n : Nat) := MultiplicationQueryDescriptor.descriptor (σ := σ) (n := n)
@[simp] theorem MD_child_level (s : MultiplicationQueryDescriptor.State) (slot : Nat) :
    ((MD σ n).child s slot).level = s.level := rfl
abbrev Ctx := TimestampFamilyContext.State MultiplicationQueryDescriptor.State
def CD (σ : Vocabulary) (n : Nat) := TimestampFamilyContext.descriptor (MD σ n)
def TD := DescriptorTerminal.descriptor 0 0

def query (s : Ctx) : TimestampProductFeed.Query :=
  (TimestampPairFanout.root σ n s.node.level,s.left,s.right,
    (MD σ n).inputIndex s.node)

def queryWitness :
    WordLinearWitness (TimestampFamilyContext.ctxEncoding (MD σ n))
      TimestampProductFeed.encoding (query (σ := σ) (n := n)) := by
  let D := MD σ n
  let f : Fin 5 → Ctx → Nat := fun i s => TimestampProductFeed.fields5 (query (σ := σ) (n := n) s) i
  have W : ∀ i, WordLinearWitness (TimestampFamilyContext.ctxEncoding D)
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
      (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j) j) i
    · let L := (TimestampFamilyContext.ctxFieldWitness D 3).outputCongr
          (fun k => Computability.encodeNat (Layout.width σ n k))
          (fun s : Ctx => s.node.level) (by intro s; rfl)
      exact (L.comp (LayoutMask.operandWidth σ n)).outputCongr
        Computability.encodeNat (f 0) (by intro s; rfl)
    · exact (TimestampFamilyContext.ctxFieldWitness D 3).outputCongr
        Computability.encodeNat (f 1) (by intro s; rfl)
    · exact (TimestampFamilyContext.ctxFieldWitness D 1).outputCongr
        Computability.encodeNat (f 2) (by intro s; rfl)
    · exact (TimestampFamilyContext.ctxFieldWitness D 2).outputCongr
        Computability.encodeNat (f 3) (by intro s; rfl)
    · exact ((TimestampFamilyContext.nodeWitness D).comp D.inputMachine).outputCongr
        Computability.encodeNat (f 4) (by intro s; rfl)
  exact (WordLinearWitness.record 5 f W).outputCongr
    TimestampProductFeed.encoding (query (σ := σ) (n := n)) (by intro s; rfl)

def rank (product : TimestampProductFeed.Product) (s : Ctx) : Nat :=
  TimestampProductFeed.value (σ := σ) (n := n) product (query (σ := σ) (n := n) s)

def rankWitness (product : TimestampProductFeed.Product) :
    WordLinearWitness (TimestampFamilyContext.ctxEncoding (MD σ n))
      Computability.encodeNat (rank (σ := σ) (n := n) product) :=
  queryWitness.comp (TimestampProductFeed.witness product)

def terminalRoot (product : TimestampProductFeed.Product) (s : Ctx) :
    DescriptorTerminal.State := ⟨0,true,rank (σ := σ) (n := n) product s⟩

def terminalRootWitness (product : TimestampProductFeed.Product) :
    WordLinearWitness (TimestampFamilyContext.ctxEncoding (MD σ n))
      DescriptorTerminal.encoding (terminalRoot (σ := σ) (n := n) product) :=
  DescriptorTerminal.rootWitness true (DescriptorBinary.literal _ 1) (rankWitness product)

def descriptor (product : TimestampProductFeed.Product) :=
  DescriptorSubstitution.descriptor (CD σ n) TD
    (terminalRoot (σ := σ) (n := n) product) (terminalRootWitness product)

def contextContract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    SourceContract (CD σ n) (columnSlots k) where
  Related C s := (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).Related C s.node ∧
    s.capacity = capacity k ∧ s.left < capacity k ∧ s.right < capacity k
  tag h := (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).tag h.1
  arity h := (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).arity h.1
  cutoff h := (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).cutoff h.1
  input h := (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).input h.1
  constant h := (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).constant h.1
  child := by
    intro C s h i
    refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩
    simpa only [CD,MD,TimestampFamilyContext.descriptor,TimestampFamilyContext.child]
      using (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).child h.1 i
  exponent_child := by
    intro C s h i
    simpa only [CD,MD,TimestampFamilyContext.descriptor,TimestampFamilyContext.child]
      using (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).exponent_child h.1 i

def feedRank (product : TimestampProductFeed.Product)
    (s : Ctx) (q : Fin (columnSlots k)) : Nat :=
  TimestampProductFeed.value (σ := σ) (n := n) product
    (TimestampPairFanout.root σ n s.node.level,s.left,s.right,q.val)

def feed (product : TimestampProductFeed.Product)
    (s : Ctx) (q : Fin (columnSlots k)) : ThresholdCircuit (Layout.width σ n k) :=
  if h : feedRank (σ := σ) (n := n) product s q < Layout.width σ n k
  then .input ⟨feedRank (σ := σ) (n := n) product s q,h⟩
  else .const false

set_option maxHeartbeats 1000000 in
theorem rank_lt_of_related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) {k : Nat} {q : Fin (columnSlots k)} {s : Ctx}
    (h : (contextContract (σ := σ) (n := n) order k).Related (.input q) s) :
    rank (σ := σ) (n := n) product s < Layout.width σ n k := by
  change (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).Related
    (.input q) s.node ∧ s.capacity = capacity k ∧ s.left < capacity k ∧
      s.right < capacity k at h
  have hk : s.node.level = k := h.1.1
  let i : Fin (capacity k) := ⟨s.left,h.2.2.1⟩
  let j : Fin (capacity k) := ⟨s.right,h.2.2.2⟩
  have hq : (MD σ n).inputIndex s.node = q.val :=
    (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).input h.1
  have he := TimestampProductFeed.value_eq (σ := σ) (n := n) order product i j q
  have hs : query (σ := σ) (n := n) s =
      (TimestampPairFanout.root σ n k,i.val,j.val,q.val) := by
    apply Prod.ext
    · simpa [query,hk]
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> simp [query,i,j,hq]
  rw [rank,hs]
  exact TimestampProductFeed.value_lt_width (σ := σ) (n := n) order product i j q

def contract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (product : TimestampProductFeed.Product) (k : Nat) :
    SourceContract (descriptor (σ := σ) (n := n) product) (Layout.width σ n k) := by
  let H := contextContract (σ := σ) (n := n) order k
  let K := DescriptorTerminal.contract (Layout.width σ n k) 0 0
  apply DescriptorDynamicSubstitution.contract (CD σ n) TD
    (terminalRoot (σ := σ) (n := n) product) (terminalRootWitness product)
    H K (feed (σ := σ) (n := n) product)
  · intro C s h i
    change (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).Related
      C s.node ∧ s.capacity = capacity k ∧ s.left < capacity k ∧ s.right < capacity k at h
    funext q
    simp only [feed,feedRank,CD,MD,TimestampFamilyContext.descriptor,
      TimestampFamilyContext.child,MultiplicationQueryDescriptor.descriptor,
      MultiplicationQueryDescriptor.child]
    by_cases hx : TimestampProductFeed.value (σ := σ) (n := n) product
        (TimestampPairFanout.root σ n s.node.level,s.left,s.right,q.val) < Layout.width σ n k
    · simp [hx]
    · simp [hx]
  · intro q s h
    change (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).Related
      (.input q) s.node ∧ s.capacity = capacity k ∧ s.left < capacity k ∧ s.right < capacity k at h
    have hlt := rank_lt_of_related (σ := σ) (n := n) order product h
    have hi := (MultiplicationQueryDescriptor.sourceContract (σ := σ) (n := n) k).input h.1
    have heq : feedRank (σ := σ) (n := n) product s q =
        rank (σ := σ) (n := n) product s := by
      simp only [feedRank,rank,query]
      change (MD σ n).inputIndex s.node = q.val at hi
      rw [hi]
    rw [← heq] at hlt
    left
    refine ⟨⟨feedRank (σ := σ) (n := n) product s q,hlt⟩,?_,rfl,?_⟩
    · simp [feed,hlt]
    · simp [terminalRoot,heq]

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampProductDescriptor
