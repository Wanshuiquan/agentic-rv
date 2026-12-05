module
public import Extensions.UniformTC0.Routes.Leaves.ValidatorFamily
public import Extensions.UniformTC0.Routes.Leaves.PolynomialValidatorBounds
public import Extensions.UniformTC0.Routes.Leaves.PolynomialValidatorSize
public import Extensions.UniformTC0.Routes.Formula.PolynomialFormulaEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorFamilyEndpoint

open Structured Layout Machines
open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open Formula.DescriptorFamily
open Leaves.ValidatorFamily
noncomputable section
variable {σ : Vocabulary} {n : Nat}

/-- A capacity-polynomial budget for the nested descriptor realization of
padding and the six concrete validator blocks. -/
def budget (σ : Vocabulary) (n N : Nat) : Nat :=
  6 + 2 * (Layout.widthCoefficient σ n * N^3) +
    PolynomialValidator.sizeBudget σ n N

theorem budget_poly (σ : Vocabulary) (n : Nat) : Arithmetic.PolyBound (budget σ n) := by
  have hN : Arithmetic.PolyBound (fun N => N) := Arithmetic.PolyBound.id
  have hN2 : Arithmetic.PolyBound (fun N => N^2) := by
    simpa [pow_two] using Arithmetic.PolyBound.mul hN hN
  have hN3 : Arithmetic.PolyBound (fun N => N^3) := by
    simpa [pow_succ] using Arithmetic.PolyBound.mul hN2 hN
  have hwidth : Arithmetic.PolyBound
      (fun N => Layout.widthCoefficient σ n * N^3) :=
    Arithmetic.PolyBound.scale _ hN3
  unfold budget
  exact Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 6)
      (Arithmetic.PolyBound.scale 2 hwidth))
    (PolynomialValidator.sizeBudget_poly σ n)

private def validatorChildren
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    Fin 6 → ThresholdCircuit (Layout.width σ n k) :=
  ![ValidatorExplicit.allCellsCanonical (n := n) (k := k) order,
    ValidatorExplicit.uniqueQuery (n := n) (k := k) order,
    ValidatorExplicit.nonempty (n := n) (k := k) order,
    ValidatorExplicit.rowOwner (n := n) (k := k) order,
    ValidatorExplicit.queryActive (n := n) (k := k) order,
    PolynomialValidator.timestampsDistinct (n := n) (k := k) order]

private theorem validator_child_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) (i : Fin 6) :
    (validatorChildren (n := n) order k i).depth ≤
      (PolynomialValidator.validator (n := n) (k := k) order).depth := by
  change (validatorChildren (n := n) order k i).depth ≤
    (ThresholdCircuit.andMany (validatorChildren (n := n) order k)).depth
  rw [depth_andMany]
  have hsup : (validatorChildren (n := n) order k i).depth ≤
      Finset.univ.sup (fun j : Fin 6 =>
        (validatorChildren (n := n) order k j).depth) :=
    Finset.le_sup (f := fun j : Fin 6 =>
      (validatorChildren (n := n) order k j).depth) (Finset.mem_univ i)
  omega

/-- The nested binary descriptor has only constant depth overhead over the
six-way semantic validator. -/
theorem total_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id)
    (ht : ∀ k, timestamps.source k = PolynomialValidator.timestampsDistinct order)
    (k : Nat) :
    ((ValidatorFamily.totalValidatorFamily (n := n) order timestamps).source k).depth ≤
      PolynomialValidator.depthBound + 7 := by
  have h0 := validator_child_depth_le (n := n) order k (0 : Fin 6)
  have h1 := validator_child_depth_le (n := n) order k (1 : Fin 6)
  have h2 := validator_child_depth_le (n := n) order k (2 : Fin 6)
  have h3 := validator_child_depth_le (n := n) order k (3 : Fin 6)
  have h4 := validator_child_depth_le (n := n) order k (4 : Fin 6)
  have h5 := validator_child_depth_le (n := n) order k (5 : Fin 6)
  have hv := PolynomialValidator.depth_validator_le (n := n) (k := k) order
  have hp := Layout.depth_paddingCircuit_le (n := n) (k := k) order
  change (ThresholdCircuit.and2 (Layout.paddingCircuit order)
    (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2
          (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical order)
            (ValidatorExplicit.uniqueQuery order))
          (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
            (ValidatorExplicit.rowOwner order)))
        (ValidatorExplicit.queryActive order))
      (timestamps.source k))).depth ≤ _
  rw [ht k]
  simp [validatorChildren] at h0 h1 h2 h3 h4 h5
  have hp1 : (ThresholdCircuit.and2
      (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
      (ValidatorExplicit.uniqueQuery order)).depth ≤ PolynomialValidator.depthBound + 1 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hp2 : (ThresholdCircuit.and2
      (ValidatorExplicit.nonempty (n := n) (k := k) order)
      (ValidatorExplicit.rowOwner order)).depth ≤ PolynomialValidator.depthBound + 1 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hc : (ThresholdCircuit.and2
      (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
        (ValidatorExplicit.uniqueQuery order))
      (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
        (ValidatorExplicit.rowOwner order))).depth ≤ PolynomialValidator.depthBound + 2 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hs : (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
          (ValidatorExplicit.uniqueQuery order))
        (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
          (ValidatorExplicit.rowOwner order)))
      (ValidatorExplicit.queryActive order)).depth ≤ PolynomialValidator.depthBound + 3 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hl : (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2
          (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
            (ValidatorExplicit.uniqueQuery order))
          (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
            (ValidatorExplicit.rowOwner order)))
        (ValidatorExplicit.queryActive order))
      (PolynomialValidator.timestampsDistinct order)).depth ≤
        PolynomialValidator.depthBound + 4 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  exact (ThresholdCircuit.depth_and2_le _ _).trans (by omega)

/-- Exact polynomial size bound for the actual nested descriptor source. -/
theorem total_size_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id)
    (ht : ∀ k, timestamps.source k = PolynomialValidator.timestampsDistinct order)
    (k : Nat) :
    ((ValidatorFamily.totalValidatorFamily (n := n) order timestamps).source k).size ≤
      budget σ n (Layout.capacity k) := by
  have hp := Layout.size_paddingCircuit_le (n := n) (k := k) order
  have hv := PolynomialValidator.size_validator_le (n := n) (k := k) order
  have hp' : (Layout.paddingCircuit (n := n) (k := k) order).size ≤
      1 + 2 * (Layout.widthCoefficient σ n * (Layout.capacity k)^3) := by
    simpa only [Layout.width_eq_coefficient_mul_cube] using hp
  change (ThresholdCircuit.and2 (Layout.paddingCircuit order)
    (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2
          (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical order)
            (ValidatorExplicit.uniqueQuery order))
          (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
            (ValidatorExplicit.rowOwner order)))
        (ValidatorExplicit.queryActive order))
      (timestamps.source k))).size ≤ _
  rw [ht k]
  have heq :
      (ThresholdCircuit.and2 (Layout.paddingCircuit (n := n) (k := k) order)
        (ThresholdCircuit.and2
          (ThresholdCircuit.and2
            (ThresholdCircuit.and2
              (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical order)
                (ValidatorExplicit.uniqueQuery order))
              (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
                (ValidatorExplicit.rowOwner order)))
            (ValidatorExplicit.queryActive order))
          (PolynomialValidator.timestampsDistinct order))).size =
        5 + (Layout.paddingCircuit (n := n) (k := k) order).size +
          (PolynomialValidator.validator (n := n) (k := k) order).size := by
    simp [PolynomialValidator.validator, ThresholdCircuit.size_and2,
      ThresholdCircuit.size_andMany, Fin.sum_univ_succ]
    ring
  rw [heq]
  unfold budget
  omega

/-- Turn any exact timestamp-distinctness family into the complete validator
package expected by the polynomial formula endpoint. -/
def validator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id)
    (ht : ∀ k, timestamps.source k = PolynomialValidator.timestampsDistinct order) :
    PolynomialFormulaEndpoint.Validator order n where
  family := ValidatorFamily.totalValidatorFamily order timestamps
  depth := PolynomialValidator.depthBound + 7
  budget := budget σ n
  polynomial := budget_poly σ n
  depth_le := total_depth_le order timestamps ht
  size_le := total_size_le order timestamps ht
  correct := ValidatorFamily.eval_totalValidatorFamily_iff_validImage order timestamps ht

/-- Budget for a semantically equivalent timestamp circuit whose concrete tree
may differ from the reference polynomial-equality tree. -/
def semanticBudget (σ : Vocabulary) (n : Nat) (timestampBudget : Nat → Nat) (N : Nat) : Nat :=
  6 + 2 * (Layout.widthCoefficient σ n * N^3) +
    PolynomialValidator.sizeBudget σ n N + timestampBudget N

theorem semanticBudget_poly (σ : Vocabulary) (n : Nat) {b : Nat → Nat}
    (hb : Arithmetic.PolyBound b) : Arithmetic.PolyBound (semanticBudget σ n b) := by
  have hN : Arithmetic.PolyBound (fun N => N) := Arithmetic.PolyBound.id
  have hN2 : Arithmetic.PolyBound (fun N => N^2) := by
    simpa [pow_two] using Arithmetic.PolyBound.mul hN hN
  have hN3 : Arithmetic.PolyBound (fun N => N^3) := by
    simpa [pow_succ] using Arithmetic.PolyBound.mul hN2 hN
  have hw : Arithmetic.PolyBound (fun N => Layout.widthCoefficient σ n * N^3) :=
    Arithmetic.PolyBound.scale _ hN3
  unfold semanticBudget
  exact Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.add
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 6)
        (Arithmetic.PolyBound.scale 2 hw))
      (PolynomialValidator.sizeBudget_poly σ n)) hb

theorem total_depth_semantic_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id)
    (timestampDepth : Nat)
    (htd : ∀ k, (timestamps.source k).depth ≤ timestampDepth)
    (k : Nat) :
    ((ValidatorFamily.totalValidatorFamily (n := n) order timestamps).source k).depth ≤
      Nat.max PolynomialValidator.depthBound timestampDepth + 7 := by
  have h0 := validator_child_depth_le (n := n) order k (0 : Fin 6)
  have h1 := validator_child_depth_le (n := n) order k (1 : Fin 6)
  have h2 := validator_child_depth_le (n := n) order k (2 : Fin 6)
  have h3 := validator_child_depth_le (n := n) order k (3 : Fin 6)
  have h4 := validator_child_depth_le (n := n) order k (4 : Fin 6)
  simp [validatorChildren] at h0 h1 h2 h3 h4
  have hv := PolynomialValidator.depth_validator_le (n := n) (k := k) order
  have hp := Layout.depth_paddingCircuit_le (n := n) (k := k) order
  have ht := htd k
  change (ThresholdCircuit.and2 (Layout.paddingCircuit order)
    (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2
          (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical order)
            (ValidatorExplicit.uniqueQuery order))
          (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
            (ValidatorExplicit.rowOwner order)))
        (ValidatorExplicit.queryActive order))
      (timestamps.source k))).depth ≤ _
  have hp1 : (ThresholdCircuit.and2
      (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
      (ValidatorExplicit.uniqueQuery order)).depth ≤ PolynomialValidator.depthBound + 1 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hp2 : (ThresholdCircuit.and2
      (ValidatorExplicit.nonempty (n := n) (k := k) order)
      (ValidatorExplicit.rowOwner order)).depth ≤ PolynomialValidator.depthBound + 1 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hc : (ThresholdCircuit.and2
      (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
        (ValidatorExplicit.uniqueQuery order))
      (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
        (ValidatorExplicit.rowOwner order))).depth ≤ PolynomialValidator.depthBound + 2 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hs : (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
          (ValidatorExplicit.uniqueQuery order))
        (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
          (ValidatorExplicit.rowOwner order)))
      (ValidatorExplicit.queryActive order)).depth ≤ PolynomialValidator.depthBound + 3 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  have hmaxV : PolynomialValidator.depthBound ≤
      Nat.max PolynomialValidator.depthBound timestampDepth := Nat.le_max_left _ _
  have hmaxT : timestampDepth ≤
      Nat.max PolynomialValidator.depthBound timestampDepth := Nat.le_max_right _ _
  have hl : (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2
          (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical (n := n) (k := k) order)
            (ValidatorExplicit.uniqueQuery order))
          (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
            (ValidatorExplicit.rowOwner order)))
        (ValidatorExplicit.queryActive order)) (timestamps.source k)).depth ≤
      Nat.max PolynomialValidator.depthBound timestampDepth + 4 :=
    (ThresholdCircuit.depth_and2_le _ _).trans (by omega)
  exact (ThresholdCircuit.depth_and2_le _ _).trans (by omega)

theorem total_size_semantic_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id)
    (timestampBudget : Nat → Nat)
    (hts : ∀ k, (timestamps.source k).size ≤ timestampBudget (Layout.capacity k))
    (k : Nat) :
    ((ValidatorFamily.totalValidatorFamily (n := n) order timestamps).source k).size ≤
      semanticBudget σ n timestampBudget (Layout.capacity k) := by
  have hp := Layout.size_paddingCircuit_le (n := n) (k := k) order
  have hp' : (Layout.paddingCircuit (n := n) (k := k) order).size ≤
      1 + 2 * (Layout.widthCoefficient σ n * (Layout.capacity k)^3) := by
    simpa only [Layout.width_eq_coefficient_mul_cube] using hp
  have hv := PolynomialValidator.size_validator_le (n := n) (k := k) order
  have ht := hts k
  have hs : ((ValidatorFamily.structuralValidatorFamily (n := n) order).source k).size ≤
      (PolynomialValidator.validator (n := n) (k := k) order).size + 3 := by
    change (ThresholdCircuit.and2
      (ThresholdCircuit.and2
        (ThresholdCircuit.and2 (ValidatorExplicit.allCellsCanonical order)
          (ValidatorExplicit.uniqueQuery order))
        (ThresholdCircuit.and2 (ValidatorExplicit.nonempty order)
          (ValidatorExplicit.rowOwner order)))
      (ValidatorExplicit.queryActive order)).size ≤ _
    simp [PolynomialValidator.validator, ThresholdCircuit.size_and2,
      ThresholdCircuit.size_andMany, Fin.sum_univ_succ]
    omega
  change (ThresholdCircuit.and2 (Layout.paddingCircuit order)
    (ThresholdCircuit.and2
      ((ValidatorFamily.structuralValidatorFamily (n := n) order).source k)
      (timestamps.source k))).size ≤ _
  simp only [ThresholdCircuit.size_and2]
  unfold semanticBudget
  omega

/-- Complete validator endpoint for an actual timestamp family proved
semantically equivalent to the reference validator, with independent concrete
resource bounds. -/
def semanticValidator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (timestamps : Family (ValidatorFamily.inputEncoding σ n) (Layout.width σ n) id)
    (timestampDepth : Nat) (timestampBudget : Nat → Nat)
    (hpoly : Arithmetic.PolyBound timestampBudget)
    (htd : ∀ k, (timestamps.source k).depth ≤ timestampDepth)
    (hts : ∀ k, (timestamps.source k).size ≤ timestampBudget (Layout.capacity k))
    (heval : ∀ k bits, (timestamps.source k).eval bits = true ↔
      (PolynomialValidator.timestampsDistinct (n := n) (k := k) order).eval bits = true) :
    PolynomialFormulaEndpoint.Validator order n where
  family := ValidatorFamily.totalValidatorFamily order timestamps
  depth := Nat.max PolynomialValidator.depthBound timestampDepth + 7
  budget := semanticBudget σ n timestampBudget
  polynomial := semanticBudget_poly σ n hpoly
  depth_le := total_depth_semantic_le order timestamps timestampDepth htd
  size_le := total_size_semantic_le order timestamps timestampBudget hts
  correct := ValidatorFamily.eval_totalValidatorFamily_of_eval_iff_validImage
    order timestamps heval


end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorFamilyEndpoint
