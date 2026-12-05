module
public import Extensions.UniformTC0.Routes.Formula.DescriptorChoice
public import Extensions.UniformTC0.Routes.Formula.RefEnvironmentCarrier

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.InterleavedBitFamily
open RV.Extensions Structured Machines DescriptorFamily RefEnvironmentMachine RefEnvironmentCarrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

abbrev Bits (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :=
  Family (rawEncoding (n := n) order vars) (Layout.width σ n) (fun q => q.1.level)

def indexWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    {f : Env σ n V × Nat → Nat}
    (J : WordLinearWitness (rawEncoding order vars) Computability.encodeNat f) :
    WordLinearWitness (rawEncoding order vars) (rawEncoding order vars)
      (fun q => (q.1,f q)) := by
  let g := fun i (q : Env σ n V × Nat) => rawFields order vars (q.1,f q) i
  have G : ∀ i, WordLinearWitness (rawEncoding order vars) Computability.encodeNat (g i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (rawFieldWitness order vars (j.castAdd 1)).outputCongr Computability.encodeNat
        (g (j.castAdd 1)) (by intro q; simp [g,rawFields])
    · simp only [g,rawFields,Fin.append_right]
      exact Fin.cases J (fun j => Fin.elim0 j) j
  exact (WordLinearWitness.record _ g G).outputCongr (rawEncoding order vars)
    (fun q => (q.1,f q)) (by intro q; rfl)

def halfWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    WordLinearWitness (rawEncoding (n := n) order vars) Computability.encodeNat (fun q => q.2/2) :=
  NumericAdapter.high (exponent := fun _ => 1) (DescriptorBinary.literal _ 2) (slotWitness order vars)

def evenWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) :
    BoolLinearWitness (rawEncoding (n := n) order vars) (fun q => decide (q.2%2=0)) :=
  NumericAdapter.equal
    (NumericAdapter.low (exponent := fun _ => 1) (DescriptorBinary.literal _ 2) (slotWitness order vars))
    (DescriptorBinary.literal _ 0)

/-- Even positions select the left word; odd positions select the right word.
Only constant-width HIGH/LOW arithmetic is needed even for non-dyadic words. -/
def interleave (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (F G : Bits (n := n) order vars) : Bits (n := n) order vars :=
  let M := indexWitness order vars (halfWitness order vars)
  choose (evenWitness order vars)
    (reindex F (fun q : Env σ n V × Nat => (q.1,q.2/2)) M) (reindex G (fun q : Env σ n V × Nat => (q.1,q.2/2)) M)

@[simp] theorem source_even (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (F G : Bits (n := n) order vars) (s : Env σ n V) (j : Nat) :
    (interleave order vars F G).source (s,j+j) = F.source (s,j) := by
  simp [interleave,choose,reindex,show (j+j)%2=0 by omega,show (j+j)/2=j by omega]
  congr 1
  exact Prod.ext rfl (by omega)

@[simp] theorem source_odd (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (F G : Bits (n := n) order vars) (s : Env σ n V) (j : Nat) :
    (interleave order vars F G).source (s,j+j+1) = G.source (s,j) := by
  simp [interleave,choose,reindex,show (j+j+1)%2=1 by omega,show (j+j+1)/2=j by omega]
  congr 1
  exact Prod.ext rfl (by omega)

end
end RV.Extensions.UniformTC0.Routes.Formula.InterleavedBitFamily
