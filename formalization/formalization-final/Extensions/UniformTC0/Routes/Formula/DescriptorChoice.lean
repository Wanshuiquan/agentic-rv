module
public import Extensions.UniformTC0.Routes.Formula.DescriptorFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorFamily
open RV.Extensions Machines DescriptorQueryMachine
noncomputable section
variable {X I : Type} {ix : X → List Bool} {width : I → Nat} {index : X → I}

/-- Both root states are generated; a computed selector enters one branch
without adding a circuit gate. -/
def choose {p : X → Bool} (P : BoolLinearWitness ix p)
    (F G : Family ix width index) : Family ix width index where
  State := DescriptorBinary.State F.State G.State
  fieldCount := F.fieldCount+(G.fieldCount+1)
  descriptor := DescriptorBinary.descriptor F.descriptor G.descriptor 0
  root x := ⟨F.root x,G.root x,if p x then 1 else 2⟩
  rootMachine := DescriptorBinary.assemble F.descriptor G.descriptor F.rootMachine G.rootMachine
    ((WordLinearWitness.ite P (DescriptorBinary.literal _ 1) (DescriptorBinary.literal _ 2)).outputCongr
      Computability.encodeNat (fun x => (if p x then (1 : Fin 3) else 2).val)
      (by intro x; cases p x <;> rfl))
  source x := if p x then F.source x else G.source x
  contract i := DescriptorBinary.contract F.descriptor G.descriptor 0 (F.contract i) (G.contract i)
  related x := ⟨F.source x,G.source x,F.related x,G.related x,by
    cases hp : p x <;> simp [DescriptorBinary.source,hp]⟩

@[simp] theorem choose_source {p : X → Bool} (P : BoolLinearWitness ix p)
    (F G : Family ix width index) (x : X) :
    (choose P F G).source x = if p x then F.source x else G.source x := rfl

@[simp] theorem choose_exponent {p : X → Bool} (P : BoolLinearWitness ix p)
    (F G : Family ix width index) (x : X) :
    (choose P F G).descriptor.exponent ((choose P F G).root x) =
      F.descriptor.exponent (F.root x) := rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorFamily
