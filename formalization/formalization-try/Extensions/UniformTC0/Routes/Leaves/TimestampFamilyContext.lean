module
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampFamilyContext
open RV.Extensions Machines
open Formula.DescriptorQueryMachine
noncomputable section
variable {S X : Type} {m u : Nat}

/-- Two timestamp coordinates and their common dyadic capacity, retained at
every node of an arithmetic descriptor. -/
structure State (S : Type) where
  capacity : Nat
  left : Nat
  right : Nat
  node : S

def fields (D : Descriptor S m) (s : State S) : Fin (3+m) → Nat :=
  Fin.addCases (m := 3) (n := m) ![s.capacity,s.left,s.right] (D.fields s.node)

abbrev ctxEncoding (D : Descriptor S m) := nodeEncoding (fields D)
abbrev ctxChildEncoding (D : Descriptor S m) := childEncoding (fields D)

def ctxFieldWitness (D : Descriptor S m) (i : Fin (3+m)) :
    WordLinearWitness (ctxEncoding D) Computability.encodeNat (fun s => fields D s i) :=
  (RecordProjection.witness i).reindex (ctxEncoding D) (fields D) (by intro s; rfl)

def nodeWitness (D : Descriptor S m) :
    WordLinearWitness (ctxEncoding D) (Formula.DescriptorQueryMachine.nodeEncoding D.fields) State.node := by
  let f : Fin m → State S → Nat := fun i s => D.fields s.node i
  have W : ∀ i, WordLinearWitness (ctxEncoding D) Computability.encodeNat (f i) := by
    intro i
    exact (ctxFieldWitness D (Fin.natAdd 3 i)).outputCongr
      Computability.encodeNat (f i) (by intro s; simp [fields, f])
  exact (WordLinearWitness.record m f W).outputCongr
    (Formula.DescriptorQueryMachine.nodeEncoding D.fields) State.node (by intro s; rfl)

def ctxChildFieldWitness (D : Descriptor S m) (i : Fin ((3+m)+1)) :
    WordLinearWitness (ctxChildEncoding D) Computability.encodeNat
      (fun q => Fin.append (fields D q.1) ![q.2] i) :=
  (RecordProjection.witness i).reindex (ctxChildEncoding D)
    (fun q => Fin.append (fields D q.1) ![q.2]) (by intro q; rfl)

def parentNodeWitness (D : Descriptor S m) :
    WordLinearWitness (ctxChildEncoding D) (Formula.DescriptorQueryMachine.nodeEncoding D.fields) (fun q => q.1.node) := by
  let f : Fin m → (State S × Nat) → Nat := fun i q => D.fields q.1.node i
  have W : ∀ i, WordLinearWitness (ctxChildEncoding D) Computability.encodeNat (f i) := by
    intro i
    exact (ctxChildFieldWitness D ((Fin.natAdd 3 i).castAdd 1)).outputCongr
      Computability.encodeNat (f i) (by intro q; simp [fields, f])
  exact (WordLinearWitness.record m f W).outputCongr
    (Formula.DescriptorQueryMachine.nodeEncoding D.fields) (fun q => q.1.node) (by intro q; rfl)

def slotWitness (D : Descriptor S m) :
    WordLinearWitness (ctxChildEncoding D) Computability.encodeNat Prod.snd := by
  exact (ctxChildFieldWitness D (Fin.natAdd (3+m) 0)).outputCongr
    Computability.encodeNat Prod.snd (by intro q; simp)

def child (D : Descriptor S m) (s : State S) (slot : Nat) : State S :=
  ⟨s.capacity,s.left,s.right,D.child s.node slot⟩

def childMachine (D : Descriptor S m) :
    WordLinearWitness (ctxChildEncoding D) (ctxEncoding D) (fun q => child D q.1 q.2) := by
  let N := selectChild D (parentNodeWitness D) (slotWitness D)
  let f : Fin (3+m) → (State S × Nat) → Nat := fun i q => fields D (child D q.1 q.2) i
  have W : ∀ i, WordLinearWitness (ctxChildEncoding D) Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (m := 3) (n := m) (fun j => ?_) (fun j => ?_) i
    · exact (ctxChildFieldWitness D ((j.castAdd m).castAdd 1)).outputCongr
        Computability.encodeNat (f (j.castAdd m)) (by
          intro q
          fin_cases j <;> simp [f, fields, child])
    · exact (N.comp ((RecordProjection.witness j).reindex
        (Formula.DescriptorQueryMachine.nodeEncoding D.fields) D.fields
        (by intro s; rfl))).outputCongr
          Computability.encodeNat (f (Fin.natAdd 3 j)) (by intro q; simp [f, fields, child])
  exact (WordLinearWitness.record (3+m) f W).outputCongr
    (ctxEncoding D) (fun q => child D q.1 q.2) (by intro q; rfl)

def descriptor (D : Descriptor S m) : Descriptor (State S) (3+m) where
  fields := fields D
  tag s := D.tag s.node
  arity s := D.arity s.node
  cutoff s := D.cutoff s.node
  inputIndex s := D.inputIndex s.node
  constantBit s := D.constantBit s.node
  child := child D
  exponent s := D.exponent s.node
  tagMachine := (nodeWitness D).comp D.tagMachine
  arityMachine := (nodeWitness D).comp D.arityMachine
  cutoffMachine := (nodeWitness D).comp D.cutoffMachine
  inputMachine := (nodeWitness D).comp D.inputMachine
  constantMachine := (nodeWitness D).comp D.constantMachine
  childMachine := childMachine D
  powerMachine d := (nodeWitness D).comp (D.powerMachine d)

def contract (D : Descriptor S m) (H : SourceContract D u) :
    SourceContract (descriptor D) u where
  Related C s := H.Related C s.node
  tag := H.tag
  arity := H.arity
  cutoff := H.cutoff
  input := H.input
  constant := H.constant
  child := by
    intro C s h i
    simpa [descriptor, child] using H.child h i
  exponent_child := by
    intro C s h i
    simpa [descriptor, child] using H.exponent_child h i

/-- Charged construction of a context-retaining root. -/
def rootWitness (D : Descriptor S m) {ix : X → List Bool}
    (capacity left right : X → Nat) (node : X → S)
    (C : WordLinearWitness ix Computability.encodeNat capacity)
    (L : WordLinearWitness ix Computability.encodeNat left)
    (R : WordLinearWitness ix Computability.encodeNat right)
    (N : WordLinearWitness ix (Formula.DescriptorQueryMachine.nodeEncoding D.fields) node) :
    WordLinearWitness ix (ctxEncoding D)
      (fun x => ⟨capacity x,left x,right x,node x⟩) := by
  let f : Fin (3+m) → X → Nat := fun i x => fields D ⟨capacity x,left x,right x,node x⟩ i
  have W : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (m := 3) (n := m) (fun j => ?_) (fun j => ?_) i
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun z => Fin.elim0 z))) j
      · exact C.outputCongr Computability.encodeNat (f ((0 : Fin 3).castAdd m))
          (by intro x; simp [f, fields])
      · exact L.outputCongr Computability.encodeNat (f ((1 : Fin 3).castAdd m))
          (by intro x; simp [f, fields])
      · exact R.outputCongr Computability.encodeNat (f ((2 : Fin 3).castAdd m))
          (by intro x; simp [f, fields])
    · exact (N.comp ((RecordProjection.witness j).reindex
        (Formula.DescriptorQueryMachine.nodeEncoding D.fields) D.fields
        (by intro s; rfl))).outputCongr
          Computability.encodeNat (f (Fin.natAdd 3 j)) (by intro x; simp [f, fields])
  exact (WordLinearWitness.record (3+m) f W).outputCongr
    (ctxEncoding D) (fun x => ⟨capacity x,left x,right x,node x⟩) (by intro x; rfl)

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampFamilyContext
