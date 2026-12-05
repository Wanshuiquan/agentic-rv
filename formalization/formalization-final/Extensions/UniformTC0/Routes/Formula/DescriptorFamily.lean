module
public import Extensions.UniformTC0.Routes.Formula.DescriptorNeg
public import Extensions.UniformTC0.Routes.Formula.DescriptorTerminal
public import Extensions.UniformTC0.Routes.Formula.DescriptorFanout

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorFamily
open RV.Extensions Machines DescriptorQueryMachine
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A fixed finite description together with its actual root transducer and
exact source tree. The state type and number of fields do not depend on input
length; the source input width may vary with the root parameter. -/
structure Family {X I : Type} (encoding : X → List Bool) (width : I → Nat)
    (index : X → I) where
  State : Type
  fieldCount : Nat
  descriptor : Descriptor State fieldCount
  root : X → State
  rootMachine : WordLinearWitness encoding (nodeEncoding descriptor.fields) root
  source : (x : X) → ThresholdCircuit (width (index x))
  contract : (i : I) → SourceContract descriptor (width i)
  related : ∀ x, (contract (index x)).Related (source x) (root x)

variable {X Y I : Type} {ix : X → List Bool} {iy : Y → List Bool}
  {width : I → Nat} {index : X → I}

def reindex (F : Family ix width index) (f : Y → X)
    (M : WordLinearWitness iy ix f) : Family iy width (fun y => index (f y)) where
  State := F.State
  fieldCount := F.fieldCount
  descriptor := F.descriptor
  root y := F.root (f y)
  rootMachine := M.comp F.rootMachine
  source y := F.source (f y)
  contract := F.contract
  related y := F.related (f y)

def binary (cutoff : Nat) (F G : Family ix width index) : Family ix width index where
  State := DescriptorBinary.State F.State G.State
  fieldCount := F.fieldCount+(G.fieldCount+1)
  descriptor := DescriptorBinary.descriptor F.descriptor G.descriptor cutoff
  root x := ⟨F.root x,G.root x,0⟩
  rootMachine := DescriptorBinary.assemble F.descriptor G.descriptor
    F.rootMachine G.rootMachine (DescriptorBinary.literal _ 0)
  source x := .threshold 2 cutoff ![F.source x,G.source x]
  contract w := DescriptorBinary.contract F.descriptor G.descriptor cutoff
    (F.contract w) (G.contract w)
  related x := DescriptorBinary.related_root F.descriptor G.descriptor cutoff
    (F.contract (index x)) (G.contract (index x)) (F.related x) (G.related x)

def neg (F : Family ix width index) : Family ix width index where
  State := DescriptorBinary.State F.State F.State
  fieldCount := F.fieldCount+(F.fieldCount+1)
  descriptor := DescriptorNeg.descriptor F.descriptor F.descriptor
  root x := ⟨F.root x,F.root x,0⟩
  rootMachine := DescriptorBinary.assemble F.descriptor F.descriptor
    F.rootMachine F.rootMachine (DescriptorBinary.literal _ 0)
  source x := .neg (F.source x)
  contract w := DescriptorNeg.contract F.descriptor F.descriptor
    (F.contract w) (F.contract w)
  related x := DescriptorNeg.related_root F.descriptor F.descriptor
    (F.contract (index x)) (F.contract (index x)) (F.related x) (F.related x)

def constant (level : X → Nat) (a b : Nat) (c : Bool)
    (L : WordLinearWitness ix Computability.encodeNat (fun x => 2^(level x))) :
    Family ix width index where
  State := DescriptorTerminal.State
  fieldCount := 3
  descriptor := DescriptorTerminal.descriptor a b
  root x := ⟨level x,false,if c then 1 else 0⟩
  rootMachine := DescriptorTerminal.rootWitness false L
    (DescriptorBinary.literal _ (if c then 1 else 0))
  source _ := .const c
  contract i := DescriptorTerminal.contract (width i) a b
  related _ := Or.inr ⟨c,rfl,rfl,rfl⟩

def input (level : X → Nat) (a b : Nat) (wire : (x : X) → Fin (width (index x)))
    (L : WordLinearWitness ix Computability.encodeNat (fun x => 2^(level x)))
    (I : WordLinearWitness ix Computability.encodeNat (fun x => (wire x).val)) :
    Family ix width index where
  State := DescriptorTerminal.State
  fieldCount := 3
  descriptor := DescriptorTerminal.descriptor a b
  root x := ⟨level x,true,(wire x).val⟩
  rootMachine := DescriptorTerminal.rootWitness true L I
  source x := .input (wire x)
  contract i := DescriptorTerminal.contract (width i) a b
  related x := Or.inl ⟨wire x,rfl,rfl,rfl⟩

@[simp] theorem binary_exponent (cutoff : Nat) (F G : Family ix width index) (x : X) :
    (binary cutoff F G).descriptor.exponent ((binary cutoff F G).root x) =
      F.descriptor.exponent (F.root x) := rfl
@[simp] theorem neg_exponent (F : Family ix width index) (x : X) :
    (neg F).descriptor.exponent ((neg F).root x) =
      F.descriptor.exponent (F.root x) := rfl
@[simp] theorem constant_exponent (level : X → Nat) (a b : Nat) (c : Bool)
    (L : WordLinearWitness ix Computability.encodeNat (fun x => 2^(level x))) (x : X) :
    (constant (width := width) (index := index) level a b c L).descriptor.exponent
      ((constant level a b c L).root x) = a+b*level x := rfl
@[simp] theorem input_exponent (level : X → Nat) (a b : Nat)
    (wire : (x : X) → Fin (width (index x)))
    (L : WordLinearWitness ix Computability.encodeNat (fun x => 2^(level x)))
    (I : WordLinearWitness ix Computability.encodeNat (fun x => (wire x).val)) (x : X) :
    (input level a b wire L I).descriptor.exponent
      ((input level a b wire L I).root x) = a+b*level x := rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorFamily
