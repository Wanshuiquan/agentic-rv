module
public import Extensions.UniformTC0.Routes.Formula.GuardedBinderFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.BoundedEnvironmentFamily
open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

/-- A concrete environment family with fixed depth and a polynomial source
size bound. The allocation exponent can be chosen uniformly for the whole
fixed formula, and is verified on the actual root record. -/
structure Certified (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) where
  family : EnvFamily (n := n) order vars
  root_exponent : ∀ s, family.descriptor.exponent (family.root s) = a+b*s.level
  depth : Nat
  budget : Nat → Nat
  polynomial : Arithmetic.PolyBound budget
  depth_le : ∀ s, (family.source s).depth ≤ depth
  size_le : ∀ s, (family.source s).size ≤ budget (Layout.capacity s.level)

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) (a b : Nat)

def constant (c : Bool) : Certified (n := n) order vars a b where
  family := DescriptorFamily.constant Env.level a b c
    ((fieldWitness order vars 0).outputCongr Computability.encodeNat
      (fun s => 2^s.level) (by intro s; simp))
  root_exponent := by intro s; rfl
  depth := 0
  budget := fun _ => 1
  polynomial := Arithmetic.PolyBound.const 1
  depth_le := by intro s; exact Nat.le_refl 0
  size_le := by intro s; exact Nat.le_refl 1

def neg (F : Certified (n := n) order vars a b) : Certified (n := n) order vars a b where
  family := DescriptorFamily.neg F.family
  root_exponent s := F.root_exponent s
  depth := F.depth+1
  budget := fun N => F.budget N+1
  polynomial := Arithmetic.PolyBound.succ F.polynomial
  depth_le s := by simpa [DescriptorFamily.neg,ThresholdCircuit.depth,Nat.add_comm] using Nat.add_le_add_right (F.depth_le s) 1
  size_le s := by simpa [DescriptorFamily.neg,ThresholdCircuit.size,Nat.add_comm] using Nat.add_le_add_right (F.size_le s) 1

 theorem binary_source (cutoff : Nat) (F G : EnvFamily (n := n) order vars) (s : Env σ n V) :
    (DescriptorFamily.binary cutoff F G).source s = .threshold 2 cutoff ![F.source s,G.source s] := rfl

def conj (F G : Certified (n := n) order vars a b) : Certified (n := n) order vars a b where
  family := DescriptorFamily.binary 2 F.family G.family
  root_exponent s := F.root_exponent s
  depth := F.depth+G.depth+1
  budget := fun N => 1+F.budget N+G.budget N
  polynomial := Arithmetic.PolyBound.add (Arithmetic.PolyBound.one_add F.polynomial) G.polynomial
  depth_le s := by
    rw [binary_source]
    change (ThresholdCircuit.and2 (F.family.source s) (G.family.source s)).depth ≤ _
    apply (ThresholdCircuit.depth_and2_le _ _).trans
    have hf := F.depth_le s
    have hg := G.depth_le s
    omega
  size_le s := by
    rw [binary_source]
    change (ThresholdCircuit.and2 (F.family.source s) (G.family.source s)).size ≤ _
    rw [ThresholdCircuit.size_and2]
    have hf := F.size_le s
    have hg := G.size_le s
    omega

def existsActive (F : Certified (n := n) order (optionVars vars) a b) :
    Certified (n := n) order vars a b where
  family := GuardedBinderFamily.existsActive order vars a b F.family
  root_exponent s := rfl
  depth := F.depth+3
  budget := fun N => 1+slotCount σ N*(F.budget N+4)
  polynomial := Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul (slotCount_poly σ)
      (Arithmetic.PolyBound.add F.polynomial (Arithmetic.PolyBound.const 4)))
  depth_le s := GuardedBinderFamily.existsActive_depth_le order vars a b F.depth F.family s
    (fun i => F.depth_le (RefEnvironmentMachine.extend order ⟨s,i⟩))
  size_le s := GuardedBinderFamily.existsActive_size_le order vars a b
    (F.budget (Layout.capacity s.level)) F.family s
    (fun i => F.size_le (RefEnvironmentMachine.extend order ⟨s,i⟩))

end
end RV.Extensions.UniformTC0.Routes.Formula.BoundedEnvironmentFamily
