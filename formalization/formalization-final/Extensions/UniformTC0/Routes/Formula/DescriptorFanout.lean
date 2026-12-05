module
public import Extensions.UniformTC0.Routes.Formula.DescriptorBinaryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorFanout
open RV.Extensions Machines DescriptorQueryMachine DescriptorBinary
noncomputable section
variable {S T : Type} {m p w : Nat}

/-- The base record supplies the actual root arity, cutoff and allocation
radix. A child record is computed from that record and the selected slot. -/
def metadata (outer : S → Nat) (inner : T → Nat) (s : State S T) : Nat :=
  if s.stage.val = 0 then outer s.left else inner s.right

def metadataWitness (D : Descriptor S m) (E : Descriptor T p)
    {outer : S → Nat} {inner : T → Nat}
    (O : WordLinearWitness (nodeEncoding D.fields) Computability.encodeNat outer)
    (I : WordLinearWitness (nodeEncoding E.fields) Computability.encodeNat inner) :
    WordLinearWitness (nodeEncoding (fields D E)) Computability.encodeNat
      (metadata outer inner) := by
  let Z := NumericAdapter.equal (stageWitness D E) (literal _ 0)
  exact (WordLinearWitness.ite Z ((leftWitness D E).comp O)
    ((rightWitness D E).comp I)).outputCongr Computability.encodeNat
      (metadata outer inner) (by intro s; simp [metadata])

def selectRoot (D : Descriptor S m) (E : Descriptor T p)
    (root : S → Nat → T)
    (R : WordLinearWitness (childEncoding D.fields) (nodeEncoding E.fields)
      (fun q => root q.1 q.2))
    {X : Type} {ix : X → List Bool} {f : X → S} {j : X → Nat}
    (F : WordLinearWitness ix (nodeEncoding D.fields) f)
    (J : WordLinearWitness ix Computability.encodeNat j) :
    WordLinearWitness ix (nodeEncoding E.fields) (fun x => root (f x) (j x)) := by
  let ff := fun i x => Fin.append (D.fields (f x)) ![j x] i
  have W : ∀ i, WordLinearWitness ix Computability.encodeNat (ff i) := by
    intro i
    refine Fin.addCases (fun q => ?_) (fun q => ?_) i
    · simpa only [ff, Fin.append_left, Function.comp_def] using F.comp (recordField D.fields q)
    · simp only [ff, Fin.append_right]
      exact Fin.cases J (fun z => Fin.elim0 z) q
  let A := (WordLinearWitness.record _ ff W).outputCongr (childEncoding D.fields)
    (fun x => (f x,j x)) (by intro x; rfl)
  exact A.comp R

def child (D : Descriptor S m) (E : Descriptor T p) (root : S → Nat → T)
    (s : State S T) (slot : Nat) : State S T :=
  if s.stage.val = 0 then ⟨s.left,root s.left slot,1⟩
  else ⟨s.left,E.child s.right slot,1⟩

def childWitness (D : Descriptor S m) (E : Descriptor T p)
    (root : S → Nat → T)
    (R : WordLinearWitness (childEncoding D.fields) (nodeEncoding E.fields)
      (fun q => root q.1 q.2)) :
    WordLinearWitness (childEncoding (fields D E)) (nodeEncoding (fields D E))
      (fun q => child D E root q.1 q.2) := by
  let P := parentWitness D E
  let L := P.comp (leftWitness D E)
  let I := P.comp (rightWitness D E)
  let J := slotWitness D E
  let Z := NumericAdapter.equal (P.comp (stageWitness D E)) (literal _ 0)
  let outer := assemble D E (stage := fun _ => (1 : Fin 3)) L
    (selectRoot D E root R L J) (literal _ 1)
  let inner := assemble D E (stage := fun _ => (1 : Fin 3)) L
    (selectChild E I J) (literal _ 1)
  exact (WordLinearWitness.ite Z outer inner).outputCongr (nodeEncoding (fields D E))
    (fun q => child D E root q.1 q.2)
    (by intro q; simp only [child, Function.comp_apply, decide_eq_true_eq])

def descriptor (D : Descriptor S m) (E : Descriptor T p) (root : S → Nat → T)
    (R : WordLinearWitness (childEncoding D.fields) (nodeEncoding E.fields)
      (fun q => root q.1 q.2)) : Descriptor (State S T) (m+(p+1)) where
  fields := fields D E
  tag := metadata (fun _ => 3) E.tag
  arity := metadata D.arity E.arity
  cutoff := metadata D.cutoff E.cutoff
  inputIndex := metadata (fun _ => 0) E.inputIndex
  constantBit := metadata (fun _ => 0) E.constantBit
  child := child D E root
  exponent s := D.exponent s.left
  tagMachine := metadataWitness D E (literal _ 3) E.tagMachine
  arityMachine := metadataWitness D E D.arityMachine E.arityMachine
  cutoffMachine := metadataWitness D E D.cutoffMachine E.cutoffMachine
  inputMachine := metadataWitness D E (literal _ 0) E.inputMachine
  constantMachine := metadataWitness D E (literal _ 0) E.constantMachine
  childMachine := childWitness D E root R
  powerMachine d := (leftWitness D E).comp (D.powerMachine d)

def contract (D : Descriptor S m) (E : Descriptor T p) (root : S → Nat → T)
    (R : WordLinearWitness (childEncoding D.fields) (nodeEncoding E.fields)
      (fun q => root q.1 q.2)) (K : SourceContract E w) :
    SourceContract (descriptor D E root R) w where
  Related C s := (s.stage.val = 0 ∧
    ∃ cs : Fin (D.arity s.left) → ThresholdCircuit w,
      (∀ i, K.Related (cs i) (root s.left i.val)) ∧
      C = .threshold (D.arity s.left) (D.cutoff s.left) cs) ∨
    (s.stage.val ≠ 0 ∧ K.Related C s.right)
  tag := by
    rintro C s (⟨hz,cs,hcs,rfl⟩ | ⟨hz,ha⟩)
    · simp [descriptor, metadata, hz, sourceTag]
    · simpa [descriptor, metadata, hz] using K.tag ha
  arity := by
    rintro C s (⟨hz,cs,hcs,rfl⟩ | ⟨hz,ha⟩)
    · simp [descriptor, metadata, hz, Arithmetic.ArithmeticSourceDescriptor.arity]
    · simpa [descriptor, metadata, hz] using K.arity ha
  cutoff := by
    rintro C s (⟨hz,cs,hcs,rfl⟩ | ⟨hz,ha⟩)
    · simp [descriptor, metadata, hz, Arithmetic.ArithmeticSourceDescriptor.cutoff]
    · simpa [descriptor, metadata, hz] using K.cutoff ha
  input := by
    rintro i s (⟨hz,cs,hcs,he⟩ | ⟨hz,ha⟩)
    · cases he
    · simpa [descriptor, metadata, hz] using K.input ha
  constant := by
    rintro b s (⟨hz,cs,hcs,he⟩ | ⟨hz,ha⟩)
    · cases he
    · simpa [descriptor, metadata, hz] using K.constant ha
  child := by
    rintro C s (⟨hz,cs,hcs,rfl⟩ | ⟨hz,ha⟩) i
    · right
      refine ⟨by simp [descriptor, child, hz], ?_⟩
      simpa [descriptor, child, hz, Arithmetic.ArithmeticSourceDescriptor.child] using hcs i
    · right
      refine ⟨by simp [descriptor, child, hz], ?_⟩
      simpa [descriptor, child, hz] using K.child ha i
  exponent_child := by
    rintro C s h i
    simp only [descriptor, child]
    split <;> rfl

def rootWitness (D : Descriptor S m) (E : Descriptor T p) (root : S → Nat → T)
    (R : WordLinearWitness (childEncoding D.fields) (nodeEncoding E.fields)
      (fun q => root q.1 q.2))
    {X : Type} {ix : X → List Bool} {f : X → S}
    (F : WordLinearWitness ix (nodeEncoding D.fields) f) :
    WordLinearWitness ix (nodeEncoding (fields D E)) (fun x => ⟨f x,root (f x) 0,0⟩) :=
  assemble D E F (selectRoot D E root R F (literal _ 0)) (literal _ 0)

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorFanout
