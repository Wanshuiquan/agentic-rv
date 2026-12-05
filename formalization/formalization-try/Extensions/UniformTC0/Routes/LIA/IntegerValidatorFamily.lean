module
public import Extensions.UniformTC0.Routes.LIA.DenominatorOneCorrect
public import Extensions.UniformTC0.Routes.Formula.PolynomialFormulaEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.IntegerValidatorFamily
open RV.Extensions Structured Layout
open RV.Extensions.UniformTC0.LIA
open Formula DescriptorFamily DenominatorOneFamily
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

private theorem leaf_depth (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) : (DenominatorOneFamily.leaf order i).realize.depth ≤ 1 := by
  cases DenominatorOneFamily.leaf order i <;>
    simp [Leaves.ValidatorDescriptorPaddingQuery.LeafNode.realize,ThresholdCircuit.depth]

private theorem leaf_size (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) : (DenominatorOneFamily.leaf order i).realize.size ≤ 2 := by
  cases DenominatorOneFamily.leaf order i <;>
    simp [Leaves.ValidatorDescriptorPaddingQuery.LeafNode.realize,ThresholdCircuit.size]

theorem depth_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (DenominatorOneFamily.circuit (n := n) order k).depth ≤ 2 := by
  rw [DenominatorOneFamily.circuit,ThresholdCircuit.depth_andMany]
  have h : Finset.univ.sup (fun i : Fin (width σ n k) =>
      (DenominatorOneFamily.leaf order i).realize.depth) ≤ 1 := by
    exact Finset.sup_le (fun i _ => leaf_depth order i)
  omega

theorem size_le (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (DenominatorOneFamily.circuit (n := n) order k).size ≤ 1+2*width σ n k := by
  rw [DenominatorOneFamily.circuit,ThresholdCircuit.size_andMany]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin (width σ n k), 2 := Finset.sum_le_sum (fun i _ => leaf_size order i)
    _ = 2*width σ n k := by simp [Nat.mul_comm]

def budget (σ : Vocabulary) (n N : Nat) : Nat := 1+2*widthCoefficient σ n*N^3

theorem budget_poly (σ : Vocabulary) (n : Nat) : Arithmetic.PolyBound (budget σ n) := by
  have hN : Arithmetic.PolyBound (fun N : Nat => N^3) := by
    simpa [pow_succ,pow_zero,Nat.mul_assoc] using Arithmetic.PolyBound.mul Arithmetic.PolyBound.id
      (Arithmetic.PolyBound.mul Arithmetic.PolyBound.id Arithmetic.PolyBound.id)
  exact Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.scale _ hN)

def family (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (V : PolynomialFormulaEndpoint.Validator order n) :
    Family (PolynomialFamilyEndpoint.widthEncoding σ n) (width σ n) id :=
  binary 2 V.family (DenominatorOneFamily.family order)

theorem family_correct (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (V : PolynomialFormulaEndpoint.Validator order n) (k : Nat)
    (bits : Fin (width σ n k) → Bool) :
    ((family order V).source k).eval bits = true ↔
      CanonicalPadding order bits ∧ ∃ x : FixedInput σ n (capacity k),
        IntegerInput.IntegerValid x ∧ Represents order x bits := by
  change (ThresholdCircuit.and2 (V.family.source k)
    (DenominatorOneFamily.circuit order k)).eval bits = true ↔ _
  rw [ThresholdCircuit.eval_and2,V.correct]
  constructor
  · rintro ⟨⟨hp,x,hx,hr⟩,hd⟩
    exact ⟨hp,x,⟨hx,(eval_circuit_iff_denominatorOne order x hx bits hr).mp hd⟩,hr⟩
  · rintro ⟨hp,x,⟨hx,hd⟩,hr⟩
    exact ⟨⟨hp,x,hx,hr⟩,(eval_circuit_iff_denominatorOne order x hx bits hr).mpr hd⟩

/-- The extra integer checks are actual local-query machines. Only the already
assembled real-layout validator is consumed by this adapter. -/
def validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (V : PolynomialFormulaEndpoint.Validator order n) : FormulaEndpoint.Validator order n where
  family := family order V
  depth := V.depth+3
  budget := fun N => 1+V.budget N+budget σ n N
  polynomial := Arithmetic.PolyBound.add (Arithmetic.PolyBound.one_add V.polynomial)
    (budget_poly σ n)
  depth_le := by
    intro k
    change (ThresholdCircuit.and2 (V.family.source k)
      (DenominatorOneFamily.circuit order k)).depth ≤ _
    apply (ThresholdCircuit.depth_and2_le _ _).trans
    have hv := V.depth_le k
    have hd := depth_le (n := n) order k
    omega
  size_le := by
    intro k
    change (ThresholdCircuit.and2 (V.family.source k)
      (DenominatorOneFamily.circuit order k)).size ≤ _
    rw [ThresholdCircuit.size_and2]
    have hv := V.size_le k
    have hd := size_le (n := n) order k
    have hw : width σ n k = widthCoefficient σ n * (capacity k)^3 := by
      exact width_eq_coefficient_mul_cube σ n k
    dsimp [budget]
    nlinarith
  correct := family_correct order V

end
end RV.Extensions.UniformTC0.Routes.LIA.IntegerValidatorFamily
