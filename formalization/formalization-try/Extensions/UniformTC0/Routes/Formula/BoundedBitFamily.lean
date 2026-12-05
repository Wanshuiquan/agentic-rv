module
public import Extensions.UniformTC0.Routes.Formula.PolynomialLeafBounds
public import Extensions.UniformTC0.Routes.Formula.WordComparisonPair

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.BoundedBitFamily
open RV.Extensions Structured Machines DescriptorFamily RefEnvironmentMachine RefEnvironmentCarrier
open InterleavedBitFamily Arithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

/-- A bit family with complexity certificates uniform over all bit queries.
The enclosing operation carries its own allocation exponent. -/
structure Certified (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V) where
  family : Bits (n := n) order vars
  depth : Nat
  budget : Nat → Nat
  polynomial : Arithmetic.PolyBound budget
  depth_le : ∀ q, (family.source q).depth ≤ depth
  size_le : ∀ q, (family.source q).size ≤ budget (Layout.capacity q.1.level)

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def variableBit (a b : Nat) (x : V) (part : Fin 3) : Certified (n := n) order vars where
  family := PolynomialLeafFamily.variableBit order vars a b x part
  depth := 5
  budget N := 6+6*N
  polynomial := Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 6)
    (Arithmetic.PolyBound.scale 6 Arithmetic.PolyBound.id)
  depth_le := PolynomialLeafFamily.variableBit_depth order vars a b x part
  size_le := PolynomialLeafFamily.variableBit_size order vars a b x part

def constantBit (a b : Nat) (r : ℚ) (part : Fin 3) : Certified (n := n) order vars where
  family := PolynomialLeafFamily.constantBit order vars a b r part
  depth := 0
  budget _ := 1
  polynomial := Arithmetic.PolyBound.const 1
  depth_le q := (PolynomialLeafFamily.constantBit_depth order vars a b r part q).le
  size_le q := (PolynomialLeafFamily.constantBit_size order vars a b r part q).le

def mapIndex (F : Certified (n := n) order vars) {f : Env σ n V × Nat → Nat}
    (J : WordLinearWitness (rawEncoding order vars) Computability.encodeNat f) :
    Certified (n := n) order vars where
  family := DescriptorFamily.reindex F.family (fun q : Env σ n V × Nat => (q.1,f q))
    (indexWitness order vars J)
  depth := F.depth
  budget := F.budget
  polynomial := F.polynomial
  depth_le q := F.depth_le (q.1,f q)
  size_le q := F.size_le (q.1,f q)

def compare (L R : Certified (n := n) order vars)
    (r : WordComparisonDescriptorQuery.Root) (wordWidth : Env σ n V → Nat) (a b : Nat)
    (W : WordLinearWitness (encoding order vars) Computability.encodeNat wordWidth)
    (widthBudget : Nat → Nat) (hp : Arithmetic.PolyBound widthBudget)
    (hw : ∀ s, wordWidth s ≤ widthBudget (Layout.capacity s.level)) :
    BoundedEnvironmentFamily.Certified (n := n) order vars a b where
  family := WordComparisonPair.family order vars L.family R.family r wordWidth a b W
  root_exponent s := rfl
  depth := 6+(L.depth+R.depth)
  budget N := (1+widthBudget N*(12+12*widthBudget N))*(1+L.budget N+R.budget N)
  polynomial := Arithmetic.PolyBound.mul
    (Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul hp
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 12) (Arithmetic.PolyBound.scale 12 hp))))
    (Arithmetic.PolyBound.add (Arithmetic.PolyBound.one_add L.polynomial) R.polynomial)
  depth_le s := WordComparisonPair.depth_le order vars L.family R.family r wordWidth a b W s _
    (fun j => (L.depth_le (s,j)).trans (Nat.le_add_right _ _))
    (fun j => (R.depth_le (s,j)).trans (Nat.le_add_left _ _))
  size_le s := by
    let B := 1+L.budget (Layout.capacity s.level)+R.budget (Layout.capacity s.level)
    have hl j : (L.family.source (s,j)).size ≤ B := by
      have := L.size_le (s,j)
      dsimp only at this
      dsimp [B]
      omega
    have hr j : (R.family.source (s,j)).size ≤ B := by
      have := R.size_le (s,j)
      dsimp only at this
      dsimp [B]
      omega
    apply (WordComparisonPair.size_le order vars L.family R.family r wordWidth a b W s B
      (by dsimp [B]; omega) hl hr).trans
    apply Nat.mul_le_mul_right B
    gcongr <;> exact hw s

end
end RV.Extensions.UniformTC0.Routes.Formula.BoundedBitFamily
