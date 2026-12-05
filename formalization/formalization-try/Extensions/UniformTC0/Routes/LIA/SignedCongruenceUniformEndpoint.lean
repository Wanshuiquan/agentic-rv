module

public import Extensions.UniformTC0.Routes.LIA.SignedCongruenceDispatch
public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceUniformEndpoint
public import Extensions.UniformTC0.Routes.Machines.NumericPredecessor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.SignedCongruenceUniformEndpoint

open RV.Extensions Model Machines Totalization
open Formula.DescriptorQueryMachine
open SignedCongruenceDispatch

noncomputable section
variable {σ : Vocabulary} {n : Nat}

def exponentOffset (σ : Vocabulary) (n pad : Nat) : Nat :=
  ConstantCongruenceUniformEndpoint.exponentOffset σ n pad + 1

def exponent (σ : Vocabulary) (n pad k : Nat) : Nat :=
  exponentOffset σ n pad + 6*k

def magnitudeWidth (σ : Vocabulary) (n k : Nat) : Nat :=
  Layout.width σ n k - 1

theorem magnitudeWidth_succ (σ : Vocabulary) (n k : Nat) :
    magnitudeWidth σ n k + 1 = Layout.width σ n k := by
  unfold magnitudeWidth
  apply Nat.sub_add_cancel
  rw [Model.Timed.width_eq_pow]
  exact Nat.one_le_pow _ _ (by omega)

def castCircuit {w v : Nat} (h : w = v) (C : ThresholdCircuit w) :
    ThresholdCircuit v := h ▸ C

@[simp] theorem castCircuit_size {w v : Nat} (h : w = v)
    (C : ThresholdCircuit w) : (castCircuit h C).size = C.size := by
  cases h
  rfl

@[simp] theorem castCircuit_depth {w v : Nat} (h : w = v)
    (C : ThresholdCircuit w) : (castCircuit h C).depth = C.depth := by
  cases h
  rfl

@[simp] theorem castCircuit_eval {w v : Nat} (h : w = v)
    (C : ThresholdCircuit w) (input : Fin v → Bool) :
    (castCircuit h C).eval input =
      C.eval (fun i => input (Fin.cast h i)) := by
  cases h
  rfl

def castContract {S : Type} {m w v : Nat} {D : Descriptor S m}
    (h : w = v) (H : SourceContract D w) : SourceContract D v := h ▸ H

theorem castContract_related {S : Type} {m w v : Nat} {D : Descriptor S m}
    (h : w = v) (H : SourceContract D w) {C : ThresholdCircuit w} {s : S}
    (hr : H.Related C s) :
    (castContract h H).Related (castCircuit h C) s := by
  cases h
  exact hr

def sourceAt (σ : Vocabulary) (n pad modulus residue k : Nat) :
    ThresholdCircuit (Layout.width σ n k) :=
  castCircuit (magnitudeWidth_succ σ n k)
    (source (magnitudeWidth σ n k) pad modulus residue)

def predicateAt (σ : Vocabulary) (n modulus residue k : Nat)
    (input : Fin (Layout.width σ n k) → Bool) : Prop :=
  RV.Extensions.UniformTC0.LIA.SignedMagnitudeIntCongruence modulus residue
    (fun i => input (Fin.cast (magnitudeWidth_succ σ n k) i))

def allowance (σ : Vocabulary) (n pad k : Nat) : Nat :=
  8 + 2 * ConstantCongruenceUniformEndpoint.allowance σ n pad k

theorem source_size_le (pad modulus residue k : Nat) :
    (sourceAt σ n pad modulus residue k).size ≤ allowance σ n pad k := by
  let w := magnitudeWidth σ n k
  let pos := ConstantCongruenceDyadic.realize w pad modulus residue
    ConstantCongruenceDyadic.Node.root
  let neg := ConstantCongruenceDyadic.realize w pad modulus
    (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
    ConstantCongruenceDyadic.Node.root
  have hp := ConstantCongruenceDyadic.root_size_le w pad modulus residue
  have hn := ConstantCongruenceDyadic.root_size_le w pad modulus
    (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
  have hsp := ThresholdCircuit.size_subst_le
    SignedCongruenceDescriptor.magnitudeFeed pos 1 (by omega) (by intro i; rfl)
  have hsn := ThresholdCircuit.size_subst_le
    SignedCongruenceDescriptor.magnitudeFeed neg 1 (by omega) (by intro i; rfl)
  have hw : w ≤ Layout.width σ n k := Nat.sub_le _ _
  have hab : w * 2^pad ≤ Layout.width σ n k * 2^pad :=
    Nat.mul_le_mul_right (2^pad) hw
  unfold sourceAt
  rw [castCircuit_size]
  unfold source positiveAndSource negativeAndSource negSignSource signSource
  simp only [ThresholdCircuit.size_or2, ThresholdCircuit.size_and2,
    ThresholdCircuit.size]
  unfold SignedCongruenceDescriptor.magnitudeSource
  dsimp [pos, neg, w] at hsp hsn
  have hpos :
      (ThresholdCircuit.subst SignedCongruenceDescriptor.magnitudeFeed
        (ConstantCongruenceDyadic.realize (magnitudeWidth σ n k) pad modulus residue
          ConstantCongruenceDyadic.Node.root)).size ≤
      1 + (magnitudeWidth σ n k * 2^pad + 1) *
        (2 * (magnitudeWidth σ n k * 2^pad) + 4) := by
    have hsimp :
        (ThresholdCircuit.subst SignedCongruenceDescriptor.magnitudeFeed
          (ConstantCongruenceDyadic.realize (magnitudeWidth σ n k) pad modulus residue
            ConstantCongruenceDyadic.Node.root)).size ≤
        (ConstantCongruenceDyadic.realize (magnitudeWidth σ n k) pad modulus residue
          ConstantCongruenceDyadic.Node.root).size := by
      simpa only [ConstantCongruenceDyadic.realize, Nat.mul_one] using hsp
    exact hsimp.trans hp
  have hneg :
      (ThresholdCircuit.subst SignedCongruenceDescriptor.magnitudeFeed
        (ConstantCongruenceDyadic.realize (magnitudeWidth σ n k) pad modulus
          (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
          ConstantCongruenceDyadic.Node.root)).size ≤
      1 + (magnitudeWidth σ n k * 2^pad + 1) *
        (2 * (magnitudeWidth σ n k * 2^pad) + 4) := by
    have hsimp :
        (ThresholdCircuit.subst SignedCongruenceDescriptor.magnitudeFeed
          (ConstantCongruenceDyadic.realize (magnitudeWidth σ n k) pad modulus
            (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
            ConstantCongruenceDyadic.Node.root)).size ≤
        (ConstantCongruenceDyadic.realize (magnitudeWidth σ n k) pad modulus
          (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
          ConstantCongruenceDyadic.Node.root).size := by
      simpa only [ConstantCongruenceDyadic.realize, Nat.mul_one] using hsn
    exact hsimp.trans hn
  dsimp [w] at hab
  have hpoly :
      1 + (magnitudeWidth σ n k * 2^pad + 1) *
          (2 * (magnitudeWidth σ n k * 2^pad) + 4) ≤
      1 + (Layout.width σ n k * 2^pad + 1) *
          (2 * (Layout.width σ n k * 2^pad) + 4) := by
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul (Nat.add_le_add_right hab 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hab) 4)
  simp only [ConstantCongruenceDyadic.realize] at hpos hneg
  dsimp [allowance, ConstantCongruenceUniformEndpoint.allowance]
  omega

theorem allowance_succ_le_radix (pad k : Nat) :
    allowance σ n pad k + 1 ≤ 2^(exponent σ n pad k) := by
  let M := Layout.width σ n k * 2^pad
  have hM : M = 2^(Model.Timed.widthOffset σ n + 3*k + pad) := by
    dsimp [M]
    rw [Model.Timed.width_eq_pow, ← pow_add]
    congr 2
    omega
  have hpos : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ (by omega)
  have hrad : 2^(exponent σ n pad k) = 64*M*M := by
    rw [hM]
    rw [show 64 = 2^6 by norm_num, ← pow_add, ← pow_add]
    congr 2
    simp only [exponent, exponentOffset,
      ConstantCongruenceUniformEndpoint.exponentOffset]
    omega
  rw [hrad]
  unfold allowance ConstantCongruenceUniformEndpoint.allowance
  change 8 + 2 * (1 + (M+1) * (2*M+4)) + 1 ≤ 64*M*M
  nlinarith

theorem source_depth_le (width pad modulus residue : Nat) :
    (source width pad modulus residue).depth ≤ 7 := by
  let pos := ConstantCongruenceDyadic.realize width pad modulus residue
    ConstantCongruenceDyadic.Node.root
  let neg := ConstantCongruenceDyadic.realize width pad modulus
    (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
    ConstantCongruenceDyadic.Node.root
  have hp := ConstantCongruenceDyadic.root_depth_le width pad modulus residue
  have hn := ConstantCongruenceDyadic.root_depth_le width pad modulus
    (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
  have hdp := ThresholdCircuit.depth_subst_le
    SignedCongruenceDescriptor.magnitudeFeed pos 0 (by intro i; rfl)
  have hdn := ThresholdCircuit.depth_subst_le
    SignedCongruenceDescriptor.magnitudeFeed neg 0 (by intro i; rfl)
  have hmp : (SignedCongruenceDescriptor.magnitudeSource width pad modulus residue).depth ≤ 4 := by
    unfold SignedCongruenceDescriptor.magnitudeSource
    have hsimp : (ThresholdCircuit.subst
        SignedCongruenceDescriptor.magnitudeFeed pos).depth ≤ pos.depth := by
      simpa only [ConstantCongruenceDyadic.realize, Nat.add_zero] using hdp
    exact hsimp.trans hp
  have hmn : (SignedCongruenceDescriptor.magnitudeSource width pad modulus
      (RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)).depth ≤ 4 := by
    unfold SignedCongruenceDescriptor.magnitudeSource
    have hsimp : (ThresholdCircuit.subst
        SignedCongruenceDescriptor.magnitudeFeed neg).depth ≤ neg.depth := by
      simpa only [ConstantCongruenceDyadic.realize, Nat.add_zero] using hdn
    exact hsimp.trans hn
  have hpa : (positiveAndSource width pad modulus residue).depth ≤ 5 := by
    unfold positiveAndSource
    refine (ThresholdCircuit.depth_and2_le _ _).trans ?_
    have hs : (negSignSource width).depth ≤ 1 := by
      simp [negSignSource, signSource, ThresholdCircuit.depth]
    omega
  have hna : (negativeAndSource width pad modulus residue).depth ≤ 5 := by
    unfold negativeAndSource
    refine (ThresholdCircuit.depth_and2_le _ _).trans ?_
    have hs : (signSource width).depth ≤ 1 := by
      simp [signSource, ThresholdCircuit.depth]
    omega
  unfold source
  refine (ThresholdCircuit.depth_or2_le _ _).trans ?_
  omega

set_option maxHeartbeats 5000000 in
noncomputable def rootMachine (σ : Vocabulary) (n pad modulus residue : Nat)
    (hm : 0 < modulus) :
    WordLinearWitness (Machines.NormalizedQueryGuard.encoding σ n)
      (nodeEncoding (descriptor pad modulus residue hm).fields)
      (fun q => rootState pad modulus residue (exponent σ n pad q.1)
        (magnitudeWidth σ n q.1)) := by
  let L := ConstantCongruenceUniformEndpoint.levelWitness σ n
  let W := L.outputCongr Computability.encodeNat
    (fun q => Layout.width σ n q.1) (by intro q; rfl)
  let MW := (NumericAdapter.pred W).outputCongr Computability.encodeNat
    (fun q => magnitudeWidth σ n q.1) (by intro q; rfl)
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
  let FP := ConstantCongruenceDescriptorQuery.rootWitness
    (pad := pad) (modulus := modulus) (residue := residue)
    (fun q : LocalCases.Triple => exponent σ n pad q.1)
    (fun q : LocalCases.Triple => magnitudeWidth σ n q.1) P MW
  let FN := ConstantCongruenceDescriptorQuery.rootWitness
    (pad := pad) (modulus := modulus)
    (residue := RV.Extensions.UniformTC0.LIA.negativeResidue modulus residue)
    (fun q : LocalCases.Triple => exponent σ n pad q.1)
    (fun q : LocalCases.Triple => magnitudeWidth σ n q.1) P MW
  exact rootWitness (hm := hm)
    (fun q : LocalCases.Triple => exponent σ n pad q.1)
    (fun q : LocalCases.Triple => magnitudeWidth σ n q.1) FP FN

theorem uniformEndpoints (pad modulus residue : Nat) (hm : 0 < modulus)
    (hpad : modulus ≤ 2^pad) :
    InBinaryDirectConnectionUniformTC0
      (widthLanguage (Layout.width σ n) (predicateAt σ n modulus residue)) ∧
    RandomAccess.InStandardDLogTimeUniformTC0
      (widthLanguage (Layout.width σ n) (predicateAt σ n modulus residue)) := by
  let D := descriptor pad modulus residue hm
  let root := fun k => rootState pad modulus residue (exponent σ n pad k)
    (magnitudeWidth σ n k)
  let src := fun k => sourceAt σ n pad modulus residue k
  let H := fun k => castContract (magnitudeWidth_succ σ n k)
    (contract pad modulus residue hm (magnitudeWidth σ n k) (exponent σ n pad k))
  refine descriptorUniformEndpoints D root src (predicateAt σ n modulus residue)
    (allowance σ n pad) 7 (exponentOffset σ n pad) 6 ?_ ?_ ?_ H ?_ ?_ ?_ ?_
  · intro k
    simpa [D, root] using
      (allowance_succ_le_radix (σ := σ) (n := n) pad k)
  · intro k
    exact source_size_le pad modulus residue k
  · intro k
    unfold src sourceAt
    rw [castCircuit_depth]
    exact source_depth_le _ _ _ _
  · intro k
    unfold H src sourceAt
    apply castContract_related
    exact related_root pad modulus residue hm _ _
  · intro k
    simpa [D, root, exponent]
  · intro k input
    unfold src sourceAt predicateAt
    rw [castCircuit_eval]
    exact source_eval _ _ _ _ hm hpad
      (fun i => input (Fin.cast (magnitudeWidth_succ σ n k) i))
  · let R := rootMachine σ n pad modulus residue hm
    exact R.outputCongr (nodeEncoding D.fields) (fun q => root q.1) (by
      intro q
      rfl)

end
end RV.Extensions.UniformTC0.Routes.LIA.SignedCongruenceUniformEndpoint
