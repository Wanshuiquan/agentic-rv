module

public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDescriptorComplete
public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadicCorrect
public import Extensions.UniformTC0.Routes.Formula.DescriptorUniformEndpoint
public import Extensions.UniformTC0.Routes.Machines.LayoutMask
public import Extensions.UniformTC0.Routes.Machines.LocalFieldProjection

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceUniformEndpoint

open RV.Extensions Model Machines Totalization
open Formula.DescriptorQueryMachine
open ConstantCongruenceDyadic
open ConstantCongruenceDescriptorQuery

noncomputable section
variable {σ : Vocabulary} {n : Nat}

def exponentOffset (σ : Vocabulary) (n pad : Nat) : Nat :=
  2 * (Model.Timed.widthOffset σ n + pad) + 5

def exponent (σ : Vocabulary) (n pad k : Nat) : Nat :=
  exponentOffset σ n pad + 6*k

def allowance (σ : Vocabulary) (n pad k : Nat) : Nat :=
  let M := Layout.width σ n k * 2^pad
  1 + (M+1) * (2*M+4)

 theorem source_size_le (pad modulus residue k : Nat) :
    (realize (Layout.width σ n k) pad modulus residue (.root)).size ≤
      allowance σ n pad k := by
  exact root_size_le _ _ _ _

 theorem allowance_succ_le_radix (pad k : Nat) :
    allowance σ n pad k + 1 ≤ 2^(exponent σ n pad k) := by
  let o := Model.Timed.widthOffset σ n
  let M := Layout.width σ n k * 2^pad
  have hM : M = 2^(o + 3*k + pad) := by
    dsimp [M]
    rw [Model.Timed.width_eq_pow]
    rw [← pow_add]
    congr 2
    omega
  have hpos : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ (by omega)
  have hrad : 2^(exponent σ n pad k) = 32*M*M := by
    rw [hM]
    rw [show 32 = 2^5 by norm_num, ← pow_add, ← pow_add]
    congr 2
    simp only [exponent, exponentOffset]
    omega
  rw [hrad]
  change 1 + (M+1) * (2*M+4) + 1 ≤ 32*M*M
  nlinarith

set_option maxHeartbeats 1000000 in
noncomputable def levelWitness (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (Machines.NormalizedQueryGuard.encoding σ n)
      (fun k => Computability.encodeNat (Layout.width σ n k)) (fun q => q.1) := by
  let W := (Machines.LocalFieldProjection.triple 0).reindex
    (Machines.NormalizedQueryGuard.encoding σ n)
    (fun q => (Layout.width σ n q.1,q.2.1,q.2.2)) (by intro q; rfl)
  exact W.outputCongr (fun k => Computability.encodeNat (Layout.width σ n k))
    (fun q => q.1) (by intro q; rfl)

set_option maxHeartbeats 5000000 in
noncomputable def rootMachine (σ : Vocabulary) (n pad modulus residue : Nat) :
    WordLinearWitness (Machines.NormalizedQueryGuard.encoding σ n)
      ConstantCongruenceDescriptorQuery.nodeEncoding
      (fun q => rootState pad modulus residue (exponent σ n pad q.1)
        (Layout.width σ n q.1)) := by
  let L := levelWitness σ n
  let W := L.outputCongr Computability.encodeNat
    (fun q => Layout.width σ n q.1) (by intro q; rfl)
  let P0 := L.comp (Machines.LayoutMask.affine σ n 6 (exponentOffset σ n pad))
  let P := P0.outputCongr Computability.encodeNat
    (fun q => 2^(exponent σ n pad q.1)) (by
      intro q
      change Computability.encodeNat (2^(6*q.1 + exponentOffset σ n pad)) =
        Computability.encodeNat (2^(exponent σ n pad q.1))
      apply congrArg Computability.encodeNat
      congr 1
      unfold exponent
      omega)
  exact rootWitness (pad := pad) (modulus := modulus) (residue := residue)
    (fun q : LocalCases.Triple => exponent σ n pad q.1)
    (fun q : LocalCases.Triple => Layout.width σ n q.1) P W

/-- A formula-fixed positive modulus congruence leaf has concrete direct-connection
and random-access uniform endpoints, generated solely from the normalized query. -/
theorem uniformEndpoints (pad modulus residue : Nat) (hm : 0 < modulus)
    (hpad : modulus ≤ 2^pad) :
    InBinaryDirectConnectionUniformTC0
      (widthLanguage (Layout.width σ n) (fun _ input =>
        RV.Extensions.UniformTC0.LIA.binaryValue input % modulus = residue % modulus)) ∧
    RandomAccess.InStandardDLogTimeUniformTC0
      (widthLanguage (Layout.width σ n) (fun _ input =>
        RV.Extensions.UniformTC0.LIA.binaryValue input % modulus = residue % modulus)) := by
  let D := descriptor pad modulus residue hm
  let root := fun k => rootState pad modulus residue (exponent σ n pad k)
    (Layout.width σ n k)
  let source := fun k => realize (Layout.width σ n k) pad modulus residue (.root)
  let H := fun k => contract pad modulus residue hm (Layout.width σ n k)
    (exponent σ n pad k)
  refine descriptorUniformEndpoints D root source
    (fun _ input => RV.Extensions.UniformTC0.LIA.binaryValue input % modulus = residue % modulus)
    (allowance σ n pad) 4 (exponentOffset σ n pad) 6 ?_ ?_ ?_ H ?_ ?_ ?_ ?_
  · intro k
    exact allowance_succ_le_radix pad k
  · intro k
    exact source_size_le pad modulus residue k
  · intro k
    exact root_depth_le _ _ _ _
  · intro k
    exact related_root pad modulus residue hm _ _
  · intro k
    rfl
  · intro k input
    exact root_eval_iff _ _ _ _ hm hpad input
  · let R := rootMachine σ n pad modulus residue
    exact R.outputCongr (nodeEncoding D.fields) (fun q => root q.1) (by
      intro q
      rfl)

end
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceUniformEndpoint
