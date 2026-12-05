module
public import Extensions.UniformTC0.Routes.Formula.DescriptorRebase
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorAffineAllocation
open RV.Extensions Machines DescriptorQueryMachine
noncomputable section
variable {S : Type} {m w : Nat}

/-- Affine reallocation uses the already computed allocation power, not an
uncharged level field. Both coefficients are fixed by the formula. -/
def powerMachine (D : Descriptor S m) (a b d : Nat) :
    WordLinearWitness (nodeEncoding D.fields) Computability.encodeNat
      (fun s => 2^((a+b*D.exponent s)*d)) := by
  let P := (D.powerMachine 1).outputCongr (fun k => Computability.encodeNat (2^k))
    D.exponent (by intro s; simp)
  let A := (PowerAffine.witness 0 0 (b*d) (a*d)).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^((a+b*D.exponent s)*d))
    (by intro s; simp only [Function.comp_apply,id_eq]; congr 2 <;> ring)

def descriptor (D : Descriptor S m) (a b : Nat) : Descriptor S m :=
  D.withExponent (fun s => a+b*D.exponent s) (powerMachine D a b)

def contract (D : Descriptor S m) (a b : Nat) (H : SourceContract D w) :
    SourceContract (descriptor D a b) w :=
  H.withExponent D (fun s => a+b*D.exponent s) (powerMachine D a b)
    (by intro C s h i; rw [H.exponent_child h i])

@[simp] theorem exponent_root (D : Descriptor S m) (a b : Nat) (s : S) :
    (descriptor D a b).exponent s = a+b*D.exponent s := rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorAffineAllocation
