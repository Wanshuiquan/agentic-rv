module

public import Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO
public import Extensions.UniformTC0.Budget

@[expose] public section

/-!
# Formula-fixed bounds for the explicit normalized real-FO circuit

All circuits in this file are the definitions from `DyadicNormalizedFO`.
Existential choices below select numerical polynomial coefficients only; no
circuit is selected at a width.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO

open Model
open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n : Nat}

private abbrev F (φ : FOFormula σ (Fin n)) :=
  concreteFOLeafFamily (collapsed φ) (collapsed_onlyAdom φ)

private abbrev expansionExponent (φ : FOFormula σ (Fin n)) :=
  FiniteExpansion.expansionDepth (collapsed φ) + 1

private abbrev sourceDepth (φ : FOFormula σ (Fin n)) :=
  FiniteExpansion.expansionDepth (collapsed φ) + (F φ).depthBound

private abbrev sourceExponent (φ : FOFormula σ (Fin n)) :=
  expansionExponent φ + (F φ).sizeExponent

private abbrev sourceCoefficient (φ : FOFormula σ (Fin n)) :=
  4 ^ expansionExponent φ * (F φ).sizeCoefficient

private theorem sourceTree_depth_le (φ : FOFormula σ (Fin n)) (N : Nat) :
    (DyadicStructuredFO.sourceTree (collapsed φ) (collapsed_onlyAdom φ) N).depth ≤
      sourceDepth φ := by
  exact (depth_compile_le_of_occurs ((F φ).leaf N)
      (expandedFO (collapsed φ) N) (F φ).depthBound ((F φ).depth_le N)).trans
    (Nat.add_le_add_right
      (FiniteExpansion.logicalDepth_expand_le
        (occurrenceSlot (σ := σ) (n := n) (N := N)) (collapsed_onlyAdom φ)
        (environmentRef (σ := σ) (N := N))) (F φ).depthBound)

private theorem sourceTree_size_le (φ : FOFormula σ (Fin n)) (N : Nat) :
    (DyadicStructuredFO.sourceTree (collapsed φ) (collapsed_onlyAdom φ) N).size ≤
      sourceCoefficient φ *
        (Fintype.card (Wire σ n N) + 1) ^ sourceExponent φ := by
  let W := Fintype.card (Wire σ n N)
  let O := occurrenceCapacity σ N
  let B := (F φ).sizeCoefficient * (W + 1) ^ (F φ).sizeExponent
  have hB : 1 ≤ B := by
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.ne_of_gt (F φ).sizeCoefficient_pos)
        (pow_ne_zero _ (by omega)))
  have hformula :
      FiniteDomainFormula.sizeBudget (expandedFO (collapsed φ) N) ≤
        (O + 4) ^ expansionExponent φ := by
    exact FiniteExpansion.sizeBudget_expand_le
      (occurrenceSlot (σ := σ) (n := n) (N := N)) (collapsed_onlyAdom φ)
      (environmentRef (σ := σ) (N := N))
  have hOW : O ≤ W := occurrenceCapacity_le_wireCard σ n N
  have hbase : O + 4 ≤ 4 * (W + 1) := by omega
  calc
    (DyadicStructuredFO.sourceTree (collapsed φ) (collapsed_onlyAdom φ) N).size ≤
        FiniteDomainFormula.sizeBudget (expandedFO (collapsed φ) N) * B :=
      size_compile_le_of_occurs ((F φ).leaf N) (expandedFO (collapsed φ) N)
        B hB ((F φ).size_le N)
    _ ≤ (O + 4) ^ expansionExponent φ * B :=
      Nat.mul_le_mul_right B hformula
    _ ≤ (4 * (W + 1)) ^ expansionExponent φ * B :=
      Nat.mul_le_mul_right B
        (Nat.pow_le_pow_left hbase (expansionExponent φ))
    _ = sourceCoefficient φ * (W + 1) ^ sourceExponent φ := by
      simp only [B, sourceCoefficient, sourceExponent, Nat.mul_pow, pow_add]
      ring

private theorem evaluatorTree_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (evaluatorTree order φ k).depth ≤ sourceDepth φ := by
  simpa [evaluatorTree] using sourceTree_depth_le φ (Layout.capacity k)

private theorem evaluatorTree_size_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (evaluatorTree order φ k).size ≤
      (sourceCoefficient φ *
        (FixedInput.widthCoefficient order n + 1) ^ sourceExponent φ) *
      (Layout.width σ n k + 1) ^ (3 * sourceExponent φ) := by
  let W := Layout.width σ n k
  let B := FixedInput.widthCoefficient order n
  have hw : Fintype.card (Wire σ n (Layout.capacity k)) ≤
      B * (Layout.capacity k + 1) ^ 3 := by
    rw [wire_card_eq_encodedWidth σ order]
    exact FixedInput.encodedWidth_le_cubic order n (Layout.capacity k)
  have hNW : Layout.capacity k + 1 ≤ W + 1 :=
    Nat.add_le_add_right (Layout.capacity_le_width σ n k) 1
  have hp3 : (Layout.capacity k + 1) ^ 3 ≤ (W + 1) ^ 3 :=
    Nat.pow_le_pow_left hNW 3
  have hw' : Fintype.card (Wire σ n (Layout.capacity k)) + 1 ≤
      (B + 1) * (W + 1) ^ 3 := by
    have h := hw.trans (Nat.mul_le_mul_left B hp3)
    have hone : 1 ≤ (W + 1) ^ 3 := Nat.one_le_pow 3 (W + 1) (by omega)
    nlinarith
  calc
    (evaluatorTree order φ k).size =
        (DyadicStructuredFO.sourceTree (collapsed φ) (collapsed_onlyAdom φ)
          (Layout.capacity k)).size := by simp [evaluatorTree]
    _ ≤ sourceCoefficient φ *
        (Fintype.card (Wire σ n (Layout.capacity k)) + 1) ^ sourceExponent φ :=
      sourceTree_size_le φ (Layout.capacity k)
    _ ≤ sourceCoefficient φ *
        ((B + 1) * (W + 1) ^ 3) ^ sourceExponent φ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw' (sourceExponent φ))
    _ = (sourceCoefficient φ * (B + 1) ^ sourceExponent φ) *
        (W + 1) ^ (3 * sourceExponent φ) := by
      rw [mul_pow, ← pow_mul]
      ring

/-- The explicit validator/evaluator tree has formula-fixed depth and polynomial
size.  Only numerical coefficients are existentially packaged. -/
theorem totalTree_fixed_bounds
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k,
      (totalTree order φ k).depth ≤ d ∧
      (totalTree order φ k).size ≤
        c * (Layout.width σ n k + 1) ^ e := by
  obtain ⟨cv, ev, hv⟩ := NRA.validatorSizeBudget_poly σ n
  let dv := 1 + max 2 NRA.validatorDepth
  let de := sourceDepth φ
  let ee := 3 * sourceExponent φ
  let ce := sourceCoefficient φ *
    (FixedInput.widthCoefficient order n + 1) ^ sourceExponent φ
  refine ⟨1 + max dv de, (ev + 1) + ee, 1 + (cv + 4) + ce, by omega, ?_⟩
  intro k
  let W := Layout.width σ n k
  let N := Layout.capacity k
  have hdV : (Layout.validator (n := n) (k := k) order).depth ≤ dv :=
    Layout.depth_validator_le (n := n) (k := k) order
  have hdE : (evaluatorTree order φ k).depth ≤ de := evaluatorTree_depth_le order φ k
  have hsV : (Layout.validator (n := n) (k := k) order).size ≤
      (cv + 4) * (W + 1) ^ (ev + 1) := by
    have hbudget : NRA.validatorSizeBudget σ n N ≤ cv * (N + 1) ^ ev := hv N
    have hNW : N + 1 ≤ W + 1 :=
      Nat.add_le_add_right (Layout.capacity_le_width σ n k) 1
    have hp : (N + 1) ^ ev ≤ (W + 1) ^ ev := Nat.pow_le_pow_left hNW ev
    have hbase : 1 ≤ W + 1 := by omega
    have hW : W ≤ (W + 1) ^ (ev + 1) := by
      rw [pow_succ]
      have := Nat.one_le_pow ev (W + 1) hbase
      nlinarith
    have he : (W + 1) ^ ev ≤ (W + 1) ^ (ev + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hone : 1 ≤ (W + 1) ^ (ev + 1) :=
      Nat.one_le_pow (ev + 1) (W + 1) hbase
    have hs := Layout.size_validator_le (σ := σ) (n := n) (k := k) order
    calc
      (Layout.validator (n := n) (k := k) order).size ≤ 2 + 2 * W + NRA.validatorSizeBudget σ n N := hs
      _ ≤ 2 + 2 * W + cv * (W + 1) ^ ev := by
        exact Nat.add_le_add_left
          (hbudget.trans (Nat.mul_le_mul_left cv hp)) (2 + 2 * W)
      _ ≤ (cv + 4) * (W + 1) ^ (ev + 1) := by nlinarith
  have hsE : (evaluatorTree order φ k).size ≤ ce * (W + 1) ^ ee :=
    evaluatorTree_size_le order φ k
  constructor
  · exact (depth_and2_le _ _).trans
      (Nat.add_le_add_left (max_le_max hdV hdE) 1)
  · rw [totalTree, size_and2]
    exact combined_size_bound W (ev + 1) ee (cv + 4) ce
      (Layout.validator (n := n) (k := k) order).size (evaluatorTree order φ k).size hsV hsE

/-- The actual dyadic indexed family has fixed depth and polynomial gate count.
No circuit choice occurs in this statement or proof. -/
theorem circuit_fixed_bounds
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k,
      (circuit order φ k).DepthAtMost d ∧
      (circuit order φ k).gateCount ≤
        c * (Layout.width σ n k + 1) ^ e := by
  obtain ⟨d, e, c, hc, htotal⟩ := totalTree_fixed_bounds order φ
  refine ⟨d, e * (d + 1), 2 ^ (d + 1) * (c + 1) ^ (d + 1),
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _), ?_⟩
  intro k
  let W := Layout.width σ n k
  have hd := (htotal k).1
  have hs := (htotal k).2
  constructor
  · exact RV.Extensions.UniformTC0.Routes.Composition.depthAtMost_mono _ (circuit_depthAtMost order φ k) hd
  · calc
      (circuit order φ k).gateCount ≤
          2 ^ ((totalTree order φ k).depth + 1) *
            ((totalTree order φ k).size + 1) ^
              ((totalTree order φ k).depth + 1) :=
        circuit_gateCount_le order φ k
      _ ≤ 2 ^ (d + 1) *
          ((c + 1) * (W + 1) ^ e) ^ (d + 1) := by
        have hpow2 : 2 ^ ((totalTree order φ k).depth + 1) ≤ 2 ^ (d + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hbase : (totalTree order φ k).size + 1 ≤
            (c + 1) * (W + 1) ^ e := by
          have hone := Nat.one_le_pow e (W + 1) (by omega)
          nlinarith
        have hp := Nat.pow_le_pow_left hbase ((totalTree order φ k).depth + 1)
        have hpexp := Nat.pow_le_pow_right (by omega : 0 < (c + 1) * (W + 1) ^ e)
          (by omega : (totalTree order φ k).depth + 1 ≤ d + 1)
        exact Nat.mul_le_mul hpow2 (hp.trans hpexp)
      _ = (2 ^ (d + 1) * (c + 1) ^ (d + 1)) *
          (W + 1) ^ (e * (d + 1)) := by
        rw [mul_pow, ← pow_mul]
        ring

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFO
