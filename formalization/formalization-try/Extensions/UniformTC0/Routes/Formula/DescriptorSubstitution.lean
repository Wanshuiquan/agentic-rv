module
public import Extensions.UniformTC0.Routes.Formula.DescriptorBinaryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorSubstitution
open RV.Extensions Machines DescriptorQueryMachine DescriptorBinary
noncomputable section
variable {S T : Type} {m p : Nat}

/-- A source input is replaced by the actual root of its bit circuit. The
outer state remains parked after entering the replacement circuit. -/
def metadata (D : Descriptor S m) (root : S → T)
    (outer : S → Nat) (inner : T → Nat) (s : State S T) : Nat :=
  if s.stage.val = 0 then
    if D.tag s.left = 0 then inner (root s.left) else outer s.left
  else inner s.right

def metadataWitness (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (R : WordLinearWitness (nodeEncoding D.fields) (nodeEncoding E.fields) root)
    {outer : S → Nat} {inner : T → Nat}
    (O : WordLinearWitness (nodeEncoding D.fields) Computability.encodeNat outer)
    (I : WordLinearWitness (nodeEncoding E.fields) Computability.encodeNat inner) :
    WordLinearWitness (nodeEncoding (fields D E)) Computability.encodeNat
      (metadata D root outer inner) := by
  let L := leftWitness D E
  let stageZero := NumericAdapter.equal (stageWitness D E) (literal _ 0)
  let inputZero := NumericAdapter.equal (L.comp D.tagMachine) (literal _ 0)
  exact (WordLinearWitness.ite stageZero
    (WordLinearWitness.ite inputZero (L.comp (R.comp I)) (L.comp O))
    ((rightWitness D E).comp I)).outputCongr Computability.encodeNat
      (metadata D root outer inner) (by intro s; simp [metadata])

def child (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (s : State S T) (slot : Nat) : State S T :=
  if s.stage.val = 0 then
    if D.tag s.left = 0 then ⟨s.left,E.child (root s.left) slot,1⟩
    else ⟨D.child s.left slot,s.right,0⟩
  else ⟨s.left,E.child s.right slot,1⟩

def childWitness (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (R : WordLinearWitness (nodeEncoding D.fields) (nodeEncoding E.fields) root) :
    WordLinearWitness (childEncoding (fields D E)) (nodeEncoding (fields D E))
      (fun q => child D E root q.1 q.2) := by
  let P := parentWitness D E
  let L := P.comp (leftWitness D E)
  let I := P.comp (rightWitness D E)
  let J := slotWitness D E
  let A := NumericAdapter.equal (P.comp (stageWitness D E)) (literal _ 0)
  let B := NumericAdapter.equal (L.comp D.tagMachine) (literal _ 0)
  let enter := assemble D E (stage := fun _ => (1 : Fin 3)) L
    (selectChild E (L.comp R) J) (literal _ 1)
  let descend := assemble D E (stage := fun _ => (0 : Fin 3))
    (selectChild D L J) I (literal _ 0)
  let inner := assemble D E (stage := fun _ => (1 : Fin 3)) L
    (selectChild E I J) (literal _ 1)
  exact (WordLinearWitness.ite A (WordLinearWitness.ite B enter descend) inner).outputCongr
    (nodeEncoding (fields D E)) (fun q => child D E root q.1 q.2)
    (by intro q; simp only [child, Function.comp_apply, decide_eq_true_eq])

def descriptor (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (R : WordLinearWitness (nodeEncoding D.fields) (nodeEncoding E.fields) root) :
    Descriptor (State S T) (m+(p+1)) where
  fields := fields D E
  tag := metadata D root D.tag E.tag
  arity := metadata D root D.arity E.arity
  cutoff := metadata D root D.cutoff E.cutoff
  inputIndex := metadata D root D.inputIndex E.inputIndex
  constantBit := metadata D root D.constantBit E.constantBit
  child := child D E root
  exponent s := D.exponent s.left
  tagMachine := metadataWitness D E root R D.tagMachine E.tagMachine
  arityMachine := metadataWitness D E root R D.arityMachine E.arityMachine
  cutoffMachine := metadataWitness D E root R D.cutoffMachine E.cutoffMachine
  inputMachine := metadataWitness D E root R D.inputMachine E.inputMachine
  constantMachine := metadataWitness D E root R D.constantMachine E.constantMachine
  childMachine := childWitness D E root R
  powerMachine d := (leftWitness D E).comp (D.powerMachine d)

/-- Root preparation is charged: both parked records are constructed by the
actual transducers, including the initial replacement root. -/
def rootWitness (D : Descriptor S m) (E : Descriptor T p) (root : S → T)
    (R : WordLinearWitness (nodeEncoding D.fields) (nodeEncoding E.fields) root)
    {X : Type} {ix : X → List Bool} {f : X → S}
    (F : WordLinearWitness ix (nodeEncoding D.fields) f) :
    WordLinearWitness ix (nodeEncoding (fields D E)) (fun x => ⟨f x,root (f x),0⟩) :=
  assemble D E F (F.comp R) (literal _ 0)

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorSubstitution
