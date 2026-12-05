module
public import Extensions.UniformTC0.Routes.Formula.DescriptorFamily
public import Extensions.UniformTC0.Routes.Formula.DescriptorAffineAllocation
public import Extensions.UniformTC0.Routes.Formula.DescriptorUniformEndpoint
public import Extensions.UniformTC0.Routes.Machines.LocalFieldProjection
public import Extensions.Structured.Arithmetic.PolynomialFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialFamilyEndpoint
open RV.Extensions Structured Machines DescriptorQueryMachine DescriptorFamily Model Totalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}

def widthEncoding (σ : Vocabulary) (n : Nat) (k : Nat) : List Bool :=
  Computability.encodeNat (Layout.width σ n k)

/-- The length component is projected from the actual serialized query. -/
def levelWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (NormalizedQueryGuard.encoding σ n) (widthEncoding σ n)
      (fun q => q.1) := by
  let W := (LocalFieldProjection.triple 0).reindex
    (NormalizedQueryGuard.encoding σ n)
    (fun q => (Layout.width σ n q.1,q.2.1,q.2.2)) (by intro q; rfl)
  exact W.outputCongr (widthEncoding σ n) (fun q => q.1) (by intro q; rfl)

def offset (c e : Nat) : Nat := Nat.log 2 (c+1)+1+e

theorem polynomial_allowance (c e k : Nat) :
    c*(Layout.capacity k+1)^e+1 ≤ 2^(offset c e+e*k) := by
  have hc : c+1 ≤ 2^(Nat.log 2 (c+1)+1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by omega) (c+1))
  have hn : Layout.capacity k+1 ≤ 2^(k+1) := by
    unfold Layout.capacity
    rw [pow_succ]
    have hp : 0 < 2^k := by positivity
    omega
  have he : (Layout.capacity k+1)^e ≤ 2^((k+1)*e) := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hn e
  calc
    c*(Layout.capacity k+1)^e+1 ≤ (c+1)*(Layout.capacity k+1)^e := by
      have hp : 1 ≤ (Layout.capacity k+1)^e := Nat.one_le_pow e _ (by omega)
      nlinarith
    _ ≤ 2^(Nat.log 2 (c+1)+1)*2^((k+1)*e) := Nat.mul_le_mul hc he
    _ = 2^(offset c e+e*k) := by rw [← pow_add]; congr 1; unfold offset; ring

/-- Polynomial source size suffices to choose one global affine allocation.
All local-query machines are then constructed by the descriptor compiler,
including the standard random-access endpoint. -/
theorem uniformEndpoints
    (F : Family (widthEncoding σ n) (Layout.width σ n) id)
    (hlevel : ∀ k, F.descriptor.exponent (F.root k) = k)
    (depth : Nat) (budget : Nat → Nat) (hpoly : Arithmetic.PolyBound budget)
    (hdepth : ∀ k, (F.source k).depth ≤ depth)
    (hsize : ∀ k, (F.source k).size ≤ budget (Layout.capacity k))
    (P : (k : Nat) → (Fin (Layout.width σ n k) → Bool) → Prop)
    (hsem : ∀ k bits, (F.source k).eval bits = true ↔ P k bits) :
    InBinaryDirectConnectionUniformTC0 (widthLanguage (Layout.width σ n) P) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (widthLanguage (Layout.width σ n) P) := by
  obtain ⟨c,e,hbound⟩ := hpoly
  let D := DescriptorAffineAllocation.descriptor F.descriptor (offset c e) e
  let H := fun k => DescriptorAffineAllocation.contract F.descriptor (offset c e) e (F.contract k)
  have ha : ∀ k, D.exponent (F.root k) = offset c e+e*k := by
    intro k
    change offset c e+e*F.descriptor.exponent (F.root k) = _
    rw [hlevel]
  have hr : ∀ k, c*(Layout.capacity k+1)^e+1 ≤ 2^D.exponent (F.root k) := by
    intro k
    rw [ha]
    exact polynomial_allowance c e k
  exact descriptorUniformEndpoints D F.root F.source P
    (fun k => c*(Layout.capacity k+1)^e) depth (offset c e) e hr
    (fun k => (hsize k).trans (hbound (Layout.capacity k))) hdepth H
    F.related ha hsem ((levelWitness σ n).comp F.rootMachine)

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialFamilyEndpoint
