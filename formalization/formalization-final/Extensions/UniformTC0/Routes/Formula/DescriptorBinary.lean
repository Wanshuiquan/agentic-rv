module

public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorBinary
open RV.Extensions Machines DescriptorQueryMachine
noncomputable section
variable {S T X : Type} {m p w : Nat}

/-- Both component states remain in the record. Only the selected component
moves, so no machine needs to fabricate or recover an inactive state. -/
structure State (S T : Type) where
  left : S
  right : T
  stage : Fin 3

def fields (D : Descriptor S m) (E : Descriptor T p) (s : State S T) : Fin (m+(p+1)) → Nat :=
  Fin.append (D.fields s.left) (Fin.append (E.fields s.right) ![s.stage.val])

def recordField {Y : Type} {q : Nat} (f : Y → Fin q → Nat) (i : Fin q) :
    WordLinearWitness (nodeEncoding f) Computability.encodeNat (fun y => f y i) :=
  (RecordProjection.witness i).reindex (nodeEncoding f) f (by intro y; rfl)

def leftWitness (D : Descriptor S m) (E : Descriptor T p) :
    WordLinearWitness (nodeEncoding (fields D E)) (nodeEncoding D.fields)
      (State.left : State S T → S) := by
  let f := fun i (s : State S T) => D.fields s.left i
  have W : ∀ i, WordLinearWitness (nodeEncoding (fields D E)) Computability.encodeNat (f i) :=
    fun i => (recordField (fields D E) (i.castAdd (p+1))).outputCongr
      Computability.encodeNat (f i) (by intro s; simp [fields, f])
  exact (WordLinearWitness.record m f W).outputCongr (nodeEncoding D.fields) State.left
    (by intro s; rfl)

def rightWitness (D : Descriptor S m) (E : Descriptor T p) :
    WordLinearWitness (nodeEncoding (fields D E)) (nodeEncoding E.fields)
      (State.right : State S T → T) := by
  let f := fun i (s : State S T) => E.fields s.right i
  have W : ∀ i, WordLinearWitness (nodeEncoding (fields D E)) Computability.encodeNat (f i) :=
    fun i => (recordField (fields D E) (Fin.natAdd m (i.castAdd 1))).outputCongr
      Computability.encodeNat (f i) (by intro s; simp [fields, f, Fin.append_right])
  exact (WordLinearWitness.record p f W).outputCongr (nodeEncoding E.fields) State.right
    (by intro s; rfl)

def stageWitness (D : Descriptor S m) (E : Descriptor T p) :
    WordLinearWitness (nodeEncoding (fields D E)) Computability.encodeNat
      (fun s => s.stage.val) :=
  (recordField (fields D E) (Fin.natAdd m (Fin.natAdd p (0 : Fin 1)))).outputCongr
    Computability.encodeNat (fun s => s.stage.val) (by intro s; simp [fields, Fin.append_right])

def literal {Y : Type} (ix : Y → List Bool) (v : Nat) :
    WordLinearWitness ix Computability.encodeNat (fun _ => v) :=
  (WordConstant.witness ix (Computability.encodeNat v)).outputCongr
    Computability.encodeNat (fun _ => v) (by intro y; rfl)

def assemble (D : Descriptor S m) (E : Descriptor T p) {ix : X → List Bool}
    {left : X → S} {right : X → T} {stage : X → Fin 3}
    (L : WordLinearWitness ix (nodeEncoding D.fields) left)
    (R : WordLinearWitness ix (nodeEncoding E.fields) right)
    (A : WordLinearWitness ix Computability.encodeNat (fun x => (stage x).val)) :
    WordLinearWitness ix (nodeEncoding (fields D E)) (fun x => ⟨left x,right x,stage x⟩) := by
  let f := fun i x => fields D E ⟨left x,right x,stage x⟩ i
  have W : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [f, fields, Fin.append_left, Function.comp_def] using
        L.comp (recordField D.fields j)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [f, fields, Fin.append_right, Fin.append_left, Function.comp_def] using
          R.comp (recordField E.fields j)
      · simp only [f, fields, Fin.append_right]
        exact Fin.cases A (fun i => Fin.elim0 i) j
  exact (WordLinearWitness.record _ f W).outputCongr (nodeEncoding (fields D E))
    (fun x => ⟨left x,right x,stage x⟩) (by intro x; rfl)

def metadata (root : Nat) (left : S → Nat) (right : T → Nat) (s : State S T) : Nat :=
  if s.stage.val = 0 then root else if s.stage.val = 1 then left s.left else right s.right

def metadataWitness (D : Descriptor S m) (E : Descriptor T p) (root : Nat)
    {left : S → Nat} {right : T → Nat}
    (L : WordLinearWitness (nodeEncoding D.fields) Computability.encodeNat left)
    (R : WordLinearWitness (nodeEncoding E.fields) Computability.encodeNat right) :
    WordLinearWitness (nodeEncoding (fields D E)) Computability.encodeNat (metadata root left right) := by
  let Z := NumericAdapter.equal (stageWitness D E) (literal _ 0)
  let O := NumericAdapter.equal (stageWitness D E) (literal _ 1)
  exact (WordLinearWitness.ite Z (literal _ root)
    (WordLinearWitness.ite O ((leftWitness D E).comp L) ((rightWitness D E).comp R))).outputCongr
    Computability.encodeNat (metadata root left right) (by intro s; simp [metadata])

def child (D : Descriptor S m) (E : Descriptor T p) (s : State S T) (slot : Nat) : State S T :=
  if s.stage.val = 0 then ⟨s.left,s.right,if slot = 0 then 1 else 2⟩
  else if s.stage.val = 1 then ⟨D.child s.left slot,s.right,1⟩
  else ⟨s.left,E.child s.right slot,2⟩

def parentWitness (D : Descriptor S m) (E : Descriptor T p) :
    WordLinearWitness (childEncoding (fields D E)) (nodeEncoding (fields D E)) Prod.fst := by
  let f := fun i (q : State S T × Nat) => fields D E q.1 i
  have W : ∀ i, WordLinearWitness (childEncoding (fields D E)) Computability.encodeNat (f i) :=
    fun i => ((RecordProjection.witness (i.castAdd 1)).reindex (childEncoding (fields D E))
      (fun q => Fin.append (fields D E q.1) ![q.2]) (by intro q; rfl)).outputCongr
      Computability.encodeNat (f i) (by intro q; simp [f])
  exact (WordLinearWitness.record _ f W).outputCongr (nodeEncoding (fields D E)) Prod.fst
    (by intro q; rfl)

def slotWitness (D : Descriptor S m) (E : Descriptor T p) :
    WordLinearWitness (childEncoding (fields D E)) Computability.encodeNat Prod.snd :=
  ((RecordProjection.witness (Fin.natAdd (m+(p+1)) (0 : Fin 1))).reindex
    (childEncoding (fields D E)) (fun q => Fin.append (fields D E q.1) ![q.2])
    (by intro q; rfl)).outputCongr Computability.encodeNat Prod.snd
    (by intro q; simp [Fin.append_right])

def childWitness (D : Descriptor S m) (E : Descriptor T p) :
    WordLinearWitness (childEncoding (fields D E)) (nodeEncoding (fields D E))
      (fun q => child D E q.1 q.2) := by
  let P := parentWitness D E
  let L := P.comp (leftWitness D E)
  let R := P.comp (rightWitness D E)
  let I := slotWitness D E
  let A := P.comp (stageWitness D E)
  let Z := NumericAdapter.equal A (literal _ 0)
  let O := NumericAdapter.equal A (literal _ 1)
  let Q := NumericAdapter.equal I (literal _ 0)
  let rootStage : WordLinearWitness (childEncoding (fields D E)) Computability.encodeNat
      (fun q => (if q.2 = 0 then (1 : Fin 3) else 2).val) :=
    (WordLinearWitness.ite Q (literal _ 1) (literal _ 2)).outputCongr Computability.encodeNat
      (fun q => (if q.2 = 0 then (1 : Fin 3) else 2).val) (by intro q; by_cases h : q.2 = 0 <;> simp [h])
  let rootW := assemble D E L R rootStage
  let leftW := assemble D E (stage := fun _ => (1 : Fin 3)) (selectChild D L I) R
    (literal (childEncoding (fields D E)) 1)
  let rightW := assemble D E (stage := fun _ => (2 : Fin 3)) L (selectChild E R I)
    (literal (childEncoding (fields D E)) 2)
  exact (WordLinearWitness.ite Z rootW (WordLinearWitness.ite O leftW rightW)).outputCongr (nodeEncoding (fields D E))
    (fun q => child D E q.1 q.2) (by
      intro q
      simp only [child, Function.comp_apply, decide_eq_true_eq])

def descriptor (D : Descriptor S m) (E : Descriptor T p) (cutoff : Nat) :
    Descriptor (State S T) (m+(p+1)) where
  fields := fields D E
  tag := metadata 3 D.tag E.tag
  arity := metadata 2 D.arity E.arity
  cutoff := metadata cutoff D.cutoff E.cutoff
  inputIndex := metadata 0 D.inputIndex E.inputIndex
  constantBit := metadata 0 D.constantBit E.constantBit
  child := child D E
  exponent s := D.exponent s.left
  tagMachine := metadataWitness D E 3 D.tagMachine E.tagMachine
  arityMachine := metadataWitness D E 2 D.arityMachine E.arityMachine
  cutoffMachine := metadataWitness D E cutoff D.cutoffMachine E.cutoffMachine
  inputMachine := metadataWitness D E 0 D.inputMachine E.inputMachine
  constantMachine := metadataWitness D E 0 D.constantMachine E.constantMachine
  childMachine := childWitness D E
  powerMachine d := (leftWitness D E).comp (D.powerMachine d)

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorBinary
