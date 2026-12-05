module
public import Extensions.UniformTC0.Routes.Leaves.ValidatorFamily
public import Extensions.UniformTC0.Routes.Formula.DescriptorFanout

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout
open Structured Layout Machines Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
noncomputable section
variable {σ : Vocabulary} {n : Nat}

structure BaseState where
  level : Nat
  widthValue : Nat

def fields (s : BaseState) : Fin 2 → Nat := ![2^s.level,s.widthValue]
abbrev encoding := nodeEncoding fields
abbrev childEncoding := Formula.DescriptorQueryMachine.childEncoding fields

def env : Environment encoding 2 1 where
  value := fun i s => fields s i
  exponent := fun _ s => s.level
  valueMachine := fun i => (RecordProjection.witness i).reindex encoding fields (by intro s; rfl)
  powerMachine := fun _ => ((RecordProjection.witness (0 : Fin 2)).reindex encoding fields
    (by intro s; rfl)).outputCongr Computability.encodeNat (fun s => 2^s.level)
      (by intro s; simp [fields])

def childEnv : Environment childEncoding 3 1 where
  value := fun i q => Fin.append (fields q.1) ![q.2] i
  exponent := fun _ q => q.1.level
  valueMachine := fun i => (RecordProjection.witness i).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)
  powerMachine := fun _ => ((RecordProjection.witness (0 : Fin 3)).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (fun q => 2^q.1.level) (by intro q; change Computability.encodeNat (fields q.1 0) = _; simp [fields])

def pairCount : Expr 2 1 := .shift 0 (.field 0)
def leftIndex : Expr 3 1 := .high 0 (.field 2)
def rightIndex : Expr 3 1 := .low 0 (.field 2)

def arity (s : BaseState) : Nat := 2^s.level * 2^s.level

def arityMachine : WordLinearWitness encoding Computability.encodeNat arity :=
  (env.compile pairCount).outputCongr Computability.encodeNat arity (by
    intro s
    simp [env, pairCount, Environment.evaluate, Expr.eval, arity, fields])

def child (s : BaseState) (_ : Nat) := s

def childMachine : WordLinearWitness childEncoding encoding (fun q => child q.1 q.2) := by
  let f := fun i (q : BaseState × Nat) => fields q.1 i
  have W : ∀ i, WordLinearWitness childEncoding Computability.encodeNat (f i) := fun i =>
    ((RecordProjection.witness (i.castAdd 1)).reindex childEncoding
      (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
        Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record 2 f W).outputCongr encoding
    (fun q => child q.1 q.2) (by intro q; rfl)

def powerMachine (d : Nat) : WordLinearWitness encoding Computability.encodeNat
    (fun s => 2^(s.level*d)) := by
  let P := ((RecordProjection.witness (0 : Fin 2)).reindex encoding fields
    (by intro s; rfl)).outputCongr (fun k => Computability.encodeNat (2^k))
      BaseState.level (by intro s; simp [fields])
  let A := (PowerAffine.witness 0 0 d 0).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat (fun s => 2^(s.level*d))
    (by intro s; simp [Nat.mul_comm])

def descriptor : Descriptor BaseState 2 where
  fields := fields
  tag _ := 3
  arity := arity
  cutoff := arity
  inputIndex _ := 0
  constantBit _ := 0
  child := child
  exponent := BaseState.level
  tagMachine := Formula.DescriptorBinary.literal _ 3
  arityMachine := arityMachine
  cutoffMachine := arityMachine
  inputMachine := Formula.DescriptorBinary.literal _ 0
  constantMachine := Formula.DescriptorBinary.literal _ 0
  childMachine := childMachine
  powerMachine := powerMachine

def leftWitness : WordLinearWitness childEncoding Computability.encodeNat
    (fun q => q.2 / 2^q.1.level) :=
  (childEnv.compile leftIndex).outputCongr Computability.encodeNat
    (fun q => q.2 / 2^q.1.level) (by
      intro q
      simp only [childEnv,leftIndex,Environment.evaluate,Expr.eval]
      change Computability.encodeNat (q.2 / 2^q.1.level) = _
      rfl)

def rightWitness : WordLinearWitness childEncoding Computability.encodeNat
    (fun q => q.2 % 2^q.1.level) :=
  (childEnv.compile rightIndex).outputCongr Computability.encodeNat
    (fun q => q.2 % 2^q.1.level) (by
      intro q
      simp only [childEnv,rightIndex,Environment.evaluate,Expr.eval]
      change Computability.encodeNat (q.2 % 2^q.1.level) = _
      rfl)

def root (σ : Vocabulary) (n k : Nat) : BaseState := ⟨k,Layout.width σ n k⟩

def rootMachine (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (ValidatorFamily.inputEncoding σ n) encoding (root σ n) := by
  let f : Fin 2 → Nat → Nat := ![fun k => 2^k,fun k => Layout.width σ n k]
  have W : ∀ i, WordLinearWitness (ValidatorFamily.inputEncoding σ n)
      Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases (ValidatorFamily.capacityMachine σ n)
      (fun j => Fin.cases (ValidatorFamily.widthMachine σ n) (fun z => Fin.elim0 z) j) i
  exact (WordLinearWitness.record 2 f W).outputCongr encoding (root σ n) (by intro k; rfl)

@[simp] theorem arity_root (k : Nat) : descriptor.arity (root σ n k) =
    Layout.capacity k * Layout.capacity k := by simp [descriptor,arity,root,Layout.capacity]

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout
open Structured Layout Machines
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine Formula.DescriptorFamily
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- Interface supplied by one concrete timestamp-pair equality descriptor.
It includes its actual selector from the N² fanout record and the exact source
circuit selected for every legal pair slot. -/
structure PairLeaf (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) where
  State : Type
  fieldCount : Nat
  descriptor : Descriptor State fieldCount
  pairRoot : BaseState → Nat → State
  pairRootMachine : WordLinearWitness childEncoding
    (nodeEncoding descriptor.fields) (fun q => pairRoot q.1 q.2)
  contract : (k : Nat) → SourceContract descriptor (Layout.width σ n k)
  source : (k : Nat) → Fin (Layout.capacity k * Layout.capacity k) →
    ThresholdCircuit (Layout.width σ n k)
  related : ∀ k (s : Fin (Layout.capacity k * Layout.capacity k)),
    (contract k).Related (source k s) (pairRoot (root σ n k) s.val)
  source_eq : ∀ k,
    (ThresholdCircuit.threshold
      (Layout.capacity k * Layout.capacity k)
      (Layout.capacity k * Layout.capacity k) (source k)) =
      PolynomialValidator.timestampsDistinct (n := n) (k := k) order

def pairDescriptor (L : PairLeaf (σ := σ) (n := n) order) :=
  DescriptorFanout.descriptor descriptor L.descriptor L.pairRoot L.pairRootMachine

def pairContract (L : PairLeaf (σ := σ) (n := n) order) (k : Nat) :=
  DescriptorFanout.contract descriptor L.descriptor L.pairRoot L.pairRootMachine
    (L.contract k)

def pairRootMachine (L : PairLeaf (σ := σ) (n := n) order) :
    WordLinearWitness (ValidatorFamily.inputEncoding σ n)
      (nodeEncoding (pairDescriptor L).fields)
      (fun k => ⟨root σ n k,L.pairRoot (root σ n k) 0,0⟩) :=
  DescriptorFanout.rootWitness descriptor L.descriptor L.pairRoot
    L.pairRootMachine (rootMachine σ n)

def family (L : PairLeaf (σ := σ) (n := n) order) :
    Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id where
  State := Formula.DescriptorBinary.State BaseState L.State
  fieldCount := 2+(L.fieldCount+1)
  descriptor := pairDescriptor L
  root k := ⟨root σ n k,L.pairRoot (root σ n k) 0,0⟩
  rootMachine := pairRootMachine L
  source k := ThresholdCircuit.threshold
    (Layout.capacity k * Layout.capacity k)
    (Layout.capacity k * Layout.capacity k) (L.source k)
  contract := pairContract L
  related k := by
    refine Or.inl ⟨rfl,L.source k,?_,rfl⟩
    intro i
    simpa [root, descriptor, arity, Layout.capacity] using L.related k i

@[simp] theorem family_source (L : PairLeaf (σ := σ) (n := n) order) (k : Nat) :
    (family L).source k = PolynomialValidator.timestampsDistinct order := by
  change ThresholdCircuit.threshold (Layout.capacity k * Layout.capacity k)
    (Layout.capacity k * Layout.capacity k) (L.source k) = _
  exact L.source_eq k

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout
open Structured Layout Machines
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine Formula.DescriptorFamily
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- Concrete pair leaf with semantic equivalence and explicit resource bounds.
This is the interface used by a direct sign/zero/cross-product implementation,
whose tree need not be definitionally the polynomial reference tree. -/
structure SemanticPairLeaf (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) where
  State : Type
  fieldCount : Nat
  descriptor : Descriptor State fieldCount
  pairRoot : BaseState → Nat → State
  pairRootMachine : WordLinearWitness childEncoding
    (nodeEncoding descriptor.fields) (fun q => pairRoot q.1 q.2)
  contract : (k : Nat) → SourceContract descriptor (Layout.width σ n k)
  source : (k : Nat) → Fin (Layout.capacity k * Layout.capacity k) →
    ThresholdCircuit (Layout.width σ n k)
  related : ∀ k (s : Fin (Layout.capacity k * Layout.capacity k)),
    (contract k).Related (source k s) (pairRoot (root σ n k) s.val)
  eval_eq : ∀ k bits,
    (andMany (source k)).eval bits = true ↔
      (PolynomialValidator.timestampsDistinct (n := n) (k := k) order).eval bits = true
  leafDepth : Nat
  depth_le : ∀ k s, (source k s).depth ≤ leafDepth
  leafBudget : Nat → Nat
  size_le : ∀ k s, (source k s).size ≤ leafBudget (Layout.capacity k)
  polynomial : Arithmetic.PolyBound leafBudget

def semanticFamily (L : SemanticPairLeaf (σ := σ) (n := n) order) :
    Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id where
  State := Formula.DescriptorBinary.State BaseState L.State
  fieldCount := 2+(L.fieldCount+1)
  descriptor := DescriptorFanout.descriptor descriptor L.descriptor L.pairRoot L.pairRootMachine
  root k := ⟨root σ n k,L.pairRoot (root σ n k) 0,0⟩
  rootMachine := DescriptorFanout.rootWitness descriptor L.descriptor L.pairRoot
    L.pairRootMachine (rootMachine σ n)
  source k := andMany (L.source k)
  contract k := DescriptorFanout.contract descriptor L.descriptor L.pairRoot
    L.pairRootMachine (L.contract k)
  related k := by
    refine Or.inl ⟨rfl,L.source k,?_,rfl⟩
    intro i
    simpa [root, descriptor, arity, Layout.capacity] using L.related k i

def semanticBudget (L : SemanticPairLeaf (σ := σ) (n := n) order) (N : Nat) : Nat :=
  1 + N*N*L.leafBudget N

theorem semanticBudget_poly (L : SemanticPairLeaf (σ := σ) (n := n) order) :
    Arithmetic.PolyBound (semanticBudget L) := by
  have hN : Arithmetic.PolyBound (fun N => N) := Arithmetic.PolyBound.id
  unfold semanticBudget
  exact Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul (Arithmetic.PolyBound.mul hN hN) L.polynomial)

theorem semanticFamily_eval (L : SemanticPairLeaf (σ := σ) (n := n) order)
    (k : Nat) (bits : Fin (Layout.width σ n k) → Bool) :
    ((semanticFamily L).source k).eval bits = true ↔
      (PolynomialValidator.timestampsDistinct order).eval bits = true := L.eval_eq k bits

theorem semanticFamily_depth_le (L : SemanticPairLeaf (σ := σ) (n := n) order)
    (k : Nat) : ((semanticFamily L).source k).depth ≤ 1+L.leafDepth := by
  change (andMany (L.source k)).depth ≤ _
  rw [depth_andMany]
  exact Nat.add_le_add_left (Finset.sup_le fun i _ => L.depth_le k i) 1

theorem semanticFamily_size_le (L : SemanticPairLeaf (σ := σ) (n := n) order)
    (k : Nat) : ((semanticFamily L).source k).size ≤
      semanticBudget L (Layout.capacity k) := by
  change (andMany (L.source k)).size ≤ _
  rw [size_andMany]
  apply Nat.add_le_add_left
  calc
    (∑ i, (L.source k i).size) ≤
        ∑ _i : Fin (Layout.capacity k * Layout.capacity k),
          L.leafBudget (Layout.capacity k) := Finset.sum_le_sum fun i _ => L.size_le k i
    _ = Layout.capacity k * Layout.capacity k * L.leafBudget (Layout.capacity k) := by simp

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampPairFanout
