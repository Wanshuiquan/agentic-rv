module

public import Extensions.UniformTC0.Routes.Formula.PolynomialNormalizedFO
public import Extensions.UniformTC0.Budget

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialNormalizedFO

open Model
open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.ThresholdCircuit
open PolynomialStructuredLeaf

noncomputable section


variable {σ : Vocabulary} {n : Nat}

/-- The total explicit-slot source has depth and size bounded by constants and a
polynomial depending only on the fixed source formula. -/
theorem totalTree_fixed_bounds
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k,
      (totalTree order φ k).depth ≤ d ∧
      (totalTree order φ k).size ≤
        c * (Layout.width σ n k + 1) ^ e := by
  obtain ⟨ce, ee, he⟩ := sourceSizeBudget_poly (collapsed φ)
  obtain ⟨cv, ev, hv⟩ := Leaves.PolynomialValidator.sizeBudget_poly σ n
  let de := FiniteExpansion.expansionDepth (collapsed φ) + leafDepth (collapsed φ)
  let dv := 1 + max 2 Leaves.PolynomialValidator.depthBound
  refine ⟨1 + max dv de, (ev + 1) + ee, 1 + (cv + 4) + ce, by omega, ?_⟩
  intro k
  let W := Layout.width σ n k
  let N := Layout.capacity k
  have hdV : (validatorTree (n := n) order k).depth ≤ dv :=
    (depth_and2_le _ _).trans (Nat.add_le_add_left
      (max_le_max (Layout.depth_paddingCircuit_le order)
        (Leaves.PolynomialValidator.depth_validator_le order)) 1)
  have hdE : (evaluatorTree order φ k).depth ≤ de := by
    simpa [Layout.projectedEvaluator, evaluatorTree, de] using
      (depth_sourceTree_le order (collapsed φ) (collapsed_onlyAdom φ) (k := k))
  have hsE : (evaluatorTree order φ k).size ≤ ce * (W + 1) ^ ee := by
    have hs := size_sourceTree_le_budget order (collapsed φ)
      (collapsed_onlyAdom φ) (k := k)
    have hp := Nat.pow_le_pow_left
      (Nat.add_le_add_right (Layout.capacity_le_width σ n k) 1) ee
    calc
      (evaluatorTree order φ k).size =
          (sourceTree order (collapsed φ) (k := k)).size := by
            simp [Layout.projectedEvaluator, evaluatorTree]
      _ ≤ sourceSizeBudget (collapsed φ) N := hs
      _ ≤ ce * (N + 1) ^ ee := he N
      _ ≤ ce * (W + 1) ^ ee := Nat.mul_le_mul_left ce hp
  have hsV : (validatorTree (n := n) order k).size ≤
      (cv + 4) * (W + 1) ^ (ev + 1) := by
    have hbudget : Leaves.PolynomialValidator.sizeBudget σ n N ≤ cv * (N + 1) ^ ev := hv N
    have hp := Nat.pow_le_pow_left
      (Nat.add_le_add_right (Layout.capacity_le_width σ n k) 1) ev
    have hs : (validatorTree (n := n) order k).size ≤
        2 + 2 * W + Leaves.PolynomialValidator.sizeBudget σ n N := by
      have hp := Layout.size_paddingCircuit_le (σ := σ) (n := n) (k := k) order
      have hv := Leaves.PolynomialValidator.size_validator_le (σ := σ) (n := n) (k := k) order
      simp only [validatorTree, size_and2]
      dsimp only [N, W] at *
      omega
    have hbase : 1 ≤ W + 1 := by omega
    have hW : W ≤ (W + 1) ^ (ev + 1) := by
      rw [pow_succ]
      have := Nat.one_le_pow ev (W + 1) hbase
      nlinarith
    have he' : (W + 1) ^ ev ≤ (W + 1) ^ (ev + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hone : 1 ≤ (W + 1) ^ (ev + 1) :=
      Nat.one_le_pow (ev + 1) (W + 1) hbase
    calc
      (validatorTree (n := n) order k).size ≤
          2 + 2 * W + Leaves.PolynomialValidator.sizeBudget σ n N := hs
      _ ≤ 2 + 2 * W + cv * (W + 1) ^ ev := by
        exact Nat.add_le_add_left
          (hbudget.trans (Nat.mul_le_mul_left cv hp)) (2 + 2 * W)
      _ ≤ (cv + 4) * (W + 1) ^ (ev + 1) := by nlinarith
  constructor
  · exact (depth_and2_le _ _).trans
      (Nat.add_le_add_left (max_le_max hdV hdE) 1)
  · rw [totalTree, size_and2]
    exact combined_size_bound W (ev + 1) ee (cv + 4) ce _ _ hsV hsE

/-- The concrete explicit normalized indexed family has formula-fixed depth,
polynomial size, and exact total normalized semantics. -/
theorem explicit_normalized_certificate
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k,
      (circuit order φ k).WellFormed ∧
      (circuit order φ k).DepthAtMost d ∧
      (circuit order φ k).gateCount ≤
        c * (Layout.width σ n k + 1) ^ e ∧
      ∀ input, (circuit order φ k).Accepts input ↔
        NRA.NormalizedFOAccepts order φ k input := by
  obtain ⟨d,e,c,hc,h⟩ := totalTree_fixed_bounds order φ
  refine ⟨d, e * (d + 1), 2 ^ (d + 1) * (c + 1) ^ (d + 1),
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _), ?_⟩
  intro k
  let W := Layout.width σ n k
  have hd := (h k).1
  have hs := (h k).2
  refine ⟨circuit_wellFormed order φ k,
    RV.Extensions.UniformTC0.Routes.Composition.depthAtMost_mono _
      (DyadicTreeCompiler.compile_depthAtMost (totalTree order φ k)) hd, ?_,
    circuit_accepts_iff order φ k⟩
  calc
    (circuit order φ k).gateCount ≤
        2 ^ ((totalTree order φ k).depth + 1) *
          ((totalTree order φ k).size + 1) ^
            ((totalTree order φ k).depth + 1) :=
      DyadicTreeCompiler.compile_gateCount_le_polynomial (totalTree order φ k)
    _ ≤ 2 ^ (d + 1) * ((c + 1) * (W + 1) ^ e) ^ (d + 1) := by
      have hpow2 : 2 ^ ((totalTree order φ k).depth + 1) ≤ 2 ^ (d + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hbase : (totalTree order φ k).size + 1 ≤
          (c + 1) * (W + 1) ^ e := by
        have hone := Nat.one_le_pow e (W + 1) (by omega)
        nlinarith
      have hp := Nat.pow_le_pow_left hbase ((totalTree order φ k).depth + 1)
      have hpexp := Nat.pow_le_pow_right
        (by positivity : 0 < (c + 1) * (W + 1) ^ e)
        (by omega : (totalTree order φ k).depth + 1 ≤ d + 1)
      exact Nat.mul_le_mul hpow2 (hp.trans hpexp)
    _ = (2 ^ (d + 1) * (c + 1) ^ (d + 1)) *
        (W + 1) ^ (e * (d + 1)) := by
      rw [mul_pow, ← pow_mul]
      ring

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialNormalizedFO
