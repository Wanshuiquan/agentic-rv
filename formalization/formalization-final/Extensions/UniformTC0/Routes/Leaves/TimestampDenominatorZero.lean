module
public import Extensions.UniformTC0.Routes.Leaves.TimestampSignEquality
public import Extensions.UniformTC0.Routes.Formula.DescriptorFanout

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampDenominatorZero
open Structured Layout Machines Machines.NumericExpression
open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorQueryMachine
open TimestampPairFanout TimestampWireRank
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- A retained timestamp pair whose children enumerate the denominator bits. -/
structure Base where
  pair : BaseState
  pairSlot : Nat

def fields (s : Base) : Fin 3 → Nat := ![2^s.pair.level,s.pair.widthValue,s.pairSlot]
abbrev encoding := nodeEncoding fields
abbrev childEncoding := Formula.DescriptorQueryMachine.childEncoding fields

def fieldWitness (i : Fin 3) : WordLinearWitness encoding Computability.encodeNat
    (fun s => fields s i) :=
  (RecordProjection.witness i).reindex encoding fields (by intro s; rfl)

def arity (s : Base) : Nat := 2^s.pair.level
def child (s : Base) (_ : Nat) := s

def childMachine : WordLinearWitness childEncoding encoding (fun q => child q.1 q.2) := by
  let f := fun i (q : Base × Nat) => fields q.1 i
  have W : ∀ i, WordLinearWitness childEncoding Computability.encodeNat (f i) := fun i =>
    ((RecordProjection.witness (i.castAdd 1)).reindex childEncoding
      (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
        Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record 3 f W).outputCongr encoding
    (fun q => child q.1 q.2) (by intro q; rfl)

def powerMachine (d : Nat) : WordLinearWitness encoding Computability.encodeNat
    (fun s => 2^(s.pair.level*d)) := by
  let P := (fieldWitness 0).outputCongr (fun k => Computability.encodeNat (2^k))
    (fun s => s.pair.level) (by intro s; rfl)
  let A := (PowerAffine.witness 0 0 d 0).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^(s.pair.level*d)) (by intro s; simp [Nat.mul_comm])

def baseDescriptor : Descriptor Base 3 where
  fields := fields
  tag _ := 3
  arity := arity
  cutoff := arity
  inputIndex _ := 0
  constantBit _ := 0
  child := child
  exponent s := s.pair.level
  tagMachine := DescriptorBinary.literal _ 3
  arityMachine := (fieldWitness 0).outputCongr Computability.encodeNat arity
    (by intro s; rfl)
  cutoffMachine := (fieldWitness 0).outputCongr Computability.encodeNat arity
    (by intro s; rfl)
  inputMachine := DescriptorBinary.literal _ 0
  constantMachine := DescriptorBinary.literal _ 0
  childMachine := childMachine
  powerMachine := powerMachine

abbrev T := DescriptorTerminal.State
def TD := DescriptorTerminal.descriptor 64 64
abbrev N := DescriptorBinary.State T T
def ND := DescriptorNeg.descriptor TD TD

def childFields (q : Base × Nat) : Fin 4 → Nat :=
  ![2^q.1.pair.level,q.1.pair.widthValue,q.1.pairSlot,q.2]
def childEnv : Environment childEncoding 4 1 where
  value := fun i q => childFields q i
  exponent := fun _ q => q.1.pair.level
  valueMachine := fun i => ((RecordProjection.witness i).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (fun q => childFields q i) (by intro q; fin_cases i <;> rfl)
  powerMachine := fun _ => ((RecordProjection.witness (0 : Fin 4)).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (fun q => 2^q.1.pair.level) (by intro q; rfl)

def timeExpr (side : Side) : Expr 4 1 :=
  match side with
  | .left => .high 0 (.field 2)
  | .right => .low 0 (.field 2)

def rankExpr (side : Side) : Expr 4 1 :=
  ValidatorWireAddressExpr.rank (Layout.relationSlots σ) (Layout.argumentSlots σ)
    (Layout.variableSlots n) 0 (.literal 1) (timeExpr side) (.literal 0)
    (.literal 0) (.literal 0) (.literal 2) (.field 3) (.literal 0)

def rank (side : Side) (q : Base × Nat) : Nat :=
  childEnv.evaluate (rankExpr (σ := σ) (n := n) side) q

def rankWitness (side : Side) : WordLinearWitness childEncoding Computability.encodeNat
    (rank (σ := σ) (n := n) side) := childEnv.compile (rankExpr side)

def terminal (side : Side) (q : Base × Nat) : T :=
  ⟨q.1.pair.level,true,rank (σ := σ) (n := n) side q⟩

def capacityWitness : WordLinearWitness childEncoding Computability.encodeNat
    (fun q : Base × Nat => 2^q.1.pair.level) :=
  ((RecordProjection.witness (0 : Fin 4)).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (fun q => 2^q.1.pair.level) (by intro q; rfl)

def terminalWitness (side : Side) : WordLinearWitness childEncoding
    (nodeEncoding TD.fields) (terminal (σ := σ) (n := n) side) :=
  DescriptorTerminal.rootWitness true capacityWitness (rankWitness side)

def negRoot (side : Side) (q : Base × Nat) : N :=
  ⟨terminal (σ := σ) (n := n) side q,terminal (σ := σ) (n := n) side q,0⟩

def negRootWitness (side : Side) : WordLinearWitness childEncoding
    (nodeEncoding ND.fields) (negRoot (σ := σ) (n := n) side) :=
  DescriptorBinary.assemble TD TD (terminalWitness side) (terminalWitness side)
    (DescriptorBinary.literal _ 0)

abbrev State := DescriptorBinary.State Base N
def negRootC (side : Side) (b : Base) (slot : Nat) : N :=
  negRoot (σ := σ) (n := n) side (b,slot)
def descriptor (σ : Vocabulary) (n : Nat) (side : Side) :=
  DescriptorFanout.descriptor baseDescriptor ND (negRootC (σ := σ) (n := n) side)
    (negRootWitness side)

def root (side : Side) (q : BaseState × Nat) : State :=
  let b : Base := ⟨q.1,q.2⟩
  ⟨b,negRoot (σ := σ) (n := n) side (b,0),0⟩

def baseRootWitness : WordLinearWitness TimestampPairFanout.childEncoding encoding
    (fun q : BaseState × Nat => ⟨q.1,q.2⟩) := by
  let f := fun i (q : BaseState × Nat) => fields ⟨q.1,q.2⟩ i
  have W : ∀ i, WordLinearWitness TimestampPairFanout.childEncoding Computability.encodeNat (f i) := by
    intro i
    exact ((RecordProjection.witness i).reindex TimestampPairFanout.childEncoding
      (fun q => Fin.append (TimestampPairFanout.fields q.1) ![q.2]) (by intro q; rfl)).outputCongr
        Computability.encodeNat (f i) (by intro q; fin_cases i <;> rfl)
  exact (WordLinearWitness.record 3 f W).outputCongr encoding
    (fun q : BaseState × Nat => ⟨q.1,q.2⟩) (by intro q; rfl)

def rootWitness (side : Side) : WordLinearWitness TimestampPairFanout.childEncoding
    (nodeEncoding (descriptor (σ := σ) (n := n) side).fields)
    (root (σ := σ) (n := n) side) :=
  DescriptorFanout.rootWitness baseDescriptor ND (negRootC side) (negRootWitness side)
    baseRootWitness

def selected {k : Nat} (side : Side) (i j : Fin (capacity k)) : Fin (capacity k) :=
  match side with | .left => i | .right => j

def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (side : Side) (i j : Fin (capacity k)) : ThresholdCircuit (Layout.width σ n k) :=
  andMany fun b : Fin (capacity k) => .neg (.input
    (Layout.rank (Layout.wireAddress order (.inr (.inl
      ((.inl (selected side i j) : RatCell σ n (capacity k)),
        .inr (.inr b)))))))

def contract (side : Side) (k : Nat) : SourceContract
    (descriptor (σ := σ) (n := n) side) (Layout.width σ n k) :=
  let H := DescriptorTerminal.contract (Layout.width σ n k) 64 64
  let G := DescriptorNeg.contract TD TD H H
  DescriptorFanout.contract baseDescriptor ND (negRootC side) (negRootWitness side) G

theorem rank_eq {k : Nat} (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (side : Side) (i j : Fin (capacity k)) (b : Fin (capacity k)) :
    rank (σ := σ) (n := n) side
      (⟨TimestampPairFanout.root σ n k,i.val * capacity k + j.val⟩,b.val) =
    (Layout.rank (Layout.wireAddress order (.inr (.inl
      ((.inl (selected side i j) : RatCell σ n (capacity k)),
        .inr (.inr b)))))).val := by
  have hN : 0 < 2^k := pow_pos (by omega) _
  have hdiv : (i.val * 2^k + j.val) / 2^k = i.val := by
    rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_div_left,Nat.div_eq_of_lt]
    · simp
    · simpa [capacity] using j.isLt
    · exact hN
  have hmod : (i.val * 2^k + j.val) % 2^k = j.val := by
    rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    simpa [capacity] using j.isLt
  change childEnv.evaluate (rankExpr (σ := σ) (n := n) side)
    (⟨TimestampPairFanout.root σ n k,i.val * capacity k + j.val⟩,b.val) = _
  cases side <;>
    simp [childEnv,rankExpr,timeExpr,Environment.evaluate,Expr.eval,childFields,
      fields,TimestampPairFanout.root,ValidatorWireAddressExpr.eval_rank,Layout.rank_val,
      Layout.wireAddress,Layout.cellAddress,Layout.ratAddress,Layout.baseAddress,capacity,
      Layout.zRelation,Layout.zCapacity,Layout.zArgument,Layout.zVariable,selected,hdiv,hmod]

theorem related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (side : Side) (i j : Fin (capacity k)) :
    (contract (σ := σ) (n := n) side k).Related (source order side i j)
      (root (σ := σ) (n := n) side
        (TimestampPairFanout.root σ n k,i.val * capacity k + j.val)) := by
  let H := DescriptorTerminal.contract (Layout.width σ n k) 64 64
  let G := DescriptorNeg.contract TD TD H H
  let b : Base := ⟨TimestampPairFanout.root σ n k,i.val * capacity k + j.val⟩
  change (contract (σ := σ) (n := n) side k).Related (source order side i j)
    ⟨b,negRoot (σ := σ) (n := n) side (b,0),0⟩
  refine Or.inl ⟨rfl,fun t : Fin (baseDescriptor.arity b) =>
    .neg (.input (Layout.rank (Layout.wireAddress order (.inr (.inl
      ((.inl (selected side i j) : RatCell σ n (capacity k)),
        .inr (.inr ⟨t.val,by simpa [baseDescriptor,arity,b,TimestampPairFanout.root,capacity] using t.isLt⟩))))))),?_,?_⟩
  · intro t
    have ht : t.val < capacity k := by
      simpa [baseDescriptor,arity,b,TimestampPairFanout.root,capacity] using t.isLt
    let bt : Fin (capacity k) := ⟨t.val,ht⟩
    have hT : H.Related (.input (Layout.rank (Layout.wireAddress order (.inr (.inl
        ((.inl (selected side i j) : RatCell σ n (capacity k)),
          .inr (.inr bt)))))))
        (terminal (σ := σ) (n := n) side (b,t.val)) := by
      refine Or.inl ⟨_,rfl,rfl,?_⟩
      simpa [terminal,b,bt] using rank_eq (n := n) order side i j bt
    simpa [negRootC,negRoot,TD,ND,G,bt] using DescriptorNeg.related_root TD TD H H hT hT
  · simp [source,andMany,b,baseDescriptor,arity,TimestampPairFanout.root,capacity]

@[simp] theorem eval_source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (side : Side) (i j : Fin (capacity k)) (bits : Fin (Layout.width σ n k) → Bool) :
    (source order side i j).eval bits = true ↔
      ∀ b : Fin (capacity k), bits (Layout.rank (Layout.wireAddress order (.inr (.inl
        ((.inl (selected side i j) : RatCell σ n (capacity k)),
          .inr (.inr b)))))) = false := by
  simp only [source,eval_andMany,ThresholdCircuit.eval]
  constructor
  · intro h b
    have hb := h b
    generalize bits (Layout.rank (Layout.wireAddress order (.inr (.inl
      ((.inl (selected side i j) : RatCell σ n (capacity k)),.inr (.inr b)))))) = x at hb ⊢
    cases x <;> simp_all
  · intro h b
    have hb := h b
    generalize bits (Layout.rank (Layout.wireAddress order (.inr (.inl
      ((.inl (selected side i j) : RatCell σ n (capacity k)),.inr (.inr b)))))) = x at hb ⊢
    cases x <;> simp_all


def value (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (side : Side) (i j : Fin (capacity k))
    (bits : Fin (Layout.width σ n k) → Bool) : Nat :=
  Structured.Arithmetic.binaryValue fun b : Fin (capacity k) =>
    bits (Layout.rank (Layout.wireAddress order (.inr (.inl
      ((.inl (selected side i j) : RatCell σ n (capacity k)),.inr (.inr b))))))

@[simp] theorem eval_source_iff_value_zero
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (side : Side) (i j : Fin (capacity k))
    (bits : Fin (Layout.width σ n k) → Bool) :
    (source order side i j).eval bits = true ↔ value order side i j bits = 0 := by
  rw [eval_source,value,NRA.binaryValue_eq_zero_iff]

 theorem depth_source_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (side : Side) (i j : Fin (capacity k)) :
    (source (n := n) order side i j).depth ≤ 2 := by
  rw [source,depth_andMany]
  have hs : (Finset.univ.sup fun b : Fin (capacity k) =>
      (ThresholdCircuit.neg (ThresholdCircuit.input (Layout.rank
        (Layout.wireAddress order (.inr (.inl
          ((.inl (selected side i j) : RatCell σ n (capacity k)),
            .inr (.inr b)))))))).depth) ≤ 1 := by
    apply Finset.sup_le
    intro b _
    simp [ThresholdCircuit.depth]
  omega

def sourceBudget (N : Nat) : Nat := 1 + 2*N

 theorem size_source_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) {k : Nat}
    (side : Side) (i j : Fin (capacity k)) :
    (source (n := n) order side i j).size ≤ sourceBudget (capacity k) := by
  rw [source,size_andMany]
  simp [ThresholdCircuit.size,sourceBudget,Nat.mul_comm]

 theorem sourceBudget_poly : Arithmetic.PolyBound sourceBudget :=
  Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul (Arithmetic.PolyBound.const 2) Arithmetic.PolyBound.id)

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampDenominatorZero
