module
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorContext
open RV.Extensions Machines DescriptorQueryMachine
noncomputable section
variable {C S X : Type} {c m w : Nat}

structure State (C S : Type) where
  context : C
  node : S

def fields (cf : C → Fin c → Nat) (D : Descriptor S m) (s : State C S) : Fin (c+m) → Nat :=
  Fin.append (cf s.context) (D.fields s.node)
abbrev encoding (cf : C → Fin c → Nat) (D : Descriptor S m) := nodeEncoding (fields cf D)
abbrev childEnc (cf : C → Fin c → Nat) (D : Descriptor S m) := childEncoding (fields cf D)

def fieldWitness (cf : C → Fin c → Nat) (D : Descriptor S m) (i : Fin (c+m)) :
    WordLinearWitness (encoding cf D) Computability.encodeNat (fun s => fields cf D s i) :=
  (RecordProjection.witness i).reindex (encoding cf D) (fields cf D) (by intro s; rfl)

def contextWitness (cf : C → Fin c → Nat) (D : Descriptor S m) :
    WordLinearWitness (encoding cf D) (nodeEncoding cf) State.context := by
  let f := fun i (s : State C S) => cf s.context i
  have F : ∀ i, WordLinearWitness (encoding cf D) Computability.encodeNat (f i) :=
    fun i => (fieldWitness cf D (i.castAdd m)).outputCongr Computability.encodeNat (f i)
      (by intro s; simp [f,fields])
  exact (WordLinearWitness.record c f F).outputCongr (nodeEncoding cf) State.context
    (by intro s; rfl)

def nodeWitness (cf : C → Fin c → Nat) (D : Descriptor S m) :
    WordLinearWitness (encoding cf D) (nodeEncoding D.fields) State.node := by
  let f := fun i (s : State C S) => D.fields s.node i
  have F : ∀ i, WordLinearWitness (encoding cf D) Computability.encodeNat (f i) :=
    fun i => (fieldWitness cf D (Fin.natAdd c i)).outputCongr Computability.encodeNat (f i)
      (by intro s; simp [f,fields])
  exact (WordLinearWitness.record m f F).outputCongr (nodeEncoding D.fields) State.node
    (by intro s; rfl)

def rootWitness (cf : C → Fin c → Nat) (D : Descriptor S m) {ix : X → List Bool}
    {context : X → C} {node : X → S}
    (CW : WordLinearWitness ix (nodeEncoding cf) context)
    (NW : WordLinearWitness ix (nodeEncoding D.fields) node) :
    WordLinearWitness ix (encoding cf D) (fun x => ⟨context x,node x⟩) := by
  let f := fun i x => fields cf D ⟨context x,node x⟩ i
  have F : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (CW.comp ((RecordProjection.witness j).reindex (nodeEncoding cf) cf
        (by intro x; rfl))).outputCongr Computability.encodeNat (f (j.castAdd m))
        (by intro x; simp [f,fields])
    · exact (NW.comp ((RecordProjection.witness j).reindex (nodeEncoding D.fields) D.fields
        (by intro x; rfl))).outputCongr Computability.encodeNat (f (Fin.natAdd c j))
        (by intro x; simp [f,fields])
  exact (WordLinearWitness.record (c+m) f F).outputCongr (encoding cf D)
    (fun x => ⟨context x,node x⟩) (by intro x; rfl)

def parentWitness (cf : C → Fin c → Nat) (D : Descriptor S m) :
    WordLinearWitness (childEnc cf D) (encoding cf D) Prod.fst := by
  let f := fun i (q : State C S × Nat) => fields cf D q.1 i
  have F : ∀ i, WordLinearWitness (childEnc cf D) Computability.encodeNat (f i) := by
    intro i
    exact ((RecordProjection.witness (i.castAdd 1)).reindex (childEnc cf D)
      (fun q => Fin.append (fields cf D q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record (c+m) f F).outputCongr (encoding cf D) Prod.fst
    (by intro q; rfl)

def slotWitness (cf : C → Fin c → Nat) (D : Descriptor S m) :
    WordLinearWitness (childEnc cf D) Computability.encodeNat Prod.snd :=
  ((RecordProjection.witness (Fin.natAdd (c+m) 0)).reindex (childEnc cf D)
    (fun q => Fin.append (fields cf D q.1) ![q.2]) (by intro q; rfl)).outputCongr
    Computability.encodeNat Prod.snd (by intro q; simp)

def child (D : Descriptor S m) (s : State C S) (i : Nat) : State C S :=
  ⟨s.context,D.child s.node i⟩

def childWitness (cf : C → Fin c → Nat) (D : Descriptor S m) :
    WordLinearWitness (childEnc cf D) (encoding cf D) (fun q => child D q.1 q.2) :=
  rootWitness cf D ((parentWitness cf D).comp (contextWitness cf D))
    (selectChild D ((parentWitness cf D).comp (nodeWitness cf D)) (slotWitness cf D))

def descriptor (cf : C → Fin c → Nat) (D : Descriptor S m) : Descriptor (State C S) (c+m) where
  fields := fields cf D
  tag s := D.tag s.node
  arity s := D.arity s.node
  cutoff s := D.cutoff s.node
  inputIndex s := D.inputIndex s.node
  constantBit s := D.constantBit s.node
  child := child D
  exponent s := D.exponent s.node
  tagMachine := (nodeWitness cf D).comp D.tagMachine
  arityMachine := (nodeWitness cf D).comp D.arityMachine
  cutoffMachine := (nodeWitness cf D).comp D.cutoffMachine
  inputMachine := (nodeWitness cf D).comp D.inputMachine
  constantMachine := (nodeWitness cf D).comp D.constantMachine
  childMachine := childWitness cf D
  powerMachine d := (nodeWitness cf D).comp (D.powerMachine d)

/-- Fixing the context in the relation makes substitutions sound even when
operand source circuits depend on the complete environment. -/
def contract (cf : C → Fin c → Nat) (D : Descriptor S m)
    (H : SourceContract D w) (context : C) : SourceContract (descriptor cf D) w where
  Related A s := s.context = context ∧ H.Related A s.node
  tag h := H.tag h.2
  arity h := H.arity h.2
  cutoff h := H.cutoff h.2
  input h := H.input h.2
  constant h := H.constant h.2
  child := by
    intro A s h i
    exact ⟨h.1,H.child h.2 i⟩
  exponent_child := by
    intro A s h i
    exact H.exponent_child h.2 i

/-- A union of sound source relations remains a source contract. This allows
an environment-dependent source to share one physical input width. -/
def unionContract {J : Type} (D : Descriptor S m) (H : J → SourceContract D w) :
    SourceContract D w where
  Related A s := ∃ j, (H j).Related A s
  tag := by rintro A s ⟨j,h⟩; exact (H j).tag h
  arity := by rintro A s ⟨j,h⟩; exact (H j).arity h
  cutoff := by rintro A s ⟨j,h⟩; exact (H j).cutoff h
  input := by rintro i s ⟨j,h⟩; exact (H j).input h
  constant := by rintro b s ⟨j,h⟩; exact (H j).constant h
  child := by rintro A s ⟨j,h⟩ i; exact ⟨j,(H j).child h i⟩
  exponent_child := by rintro A s ⟨j,h⟩ i; exact (H j).exponent_child h i

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorContext
