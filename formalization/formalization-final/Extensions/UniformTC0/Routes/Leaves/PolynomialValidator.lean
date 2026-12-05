module

public import Extensions.UniformTC0.Routes.Formula.PolynomialRationalEquality
public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitCompletion
public import Extensions.UniformTC0.Layout.Nonuniform

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RV.Extensions.UniformTC0.Routes.Leaves.PolynomialValidator
open RV.Extensions Structured ThresholdCircuit Layout
open ValidatorExplicitLoops
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- The arithmetic validator uses a specified rational polynomial source. -/
def timestampEquality (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) : ThresholdCircuit (width σ n k) :=
  projectedEvaluator order (Formula.PolynomialRationalEquality.equality
    (Sum.inl (.inl i)) (Sum.inl (.inl j)))

theorem eval_timestampEquality (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool)
    (hc : ∀ c, NRA.CellCanonical (project order bits) c)
    (hq : NRA.UniqueQuery (project order bits)) (i j : Fin (capacity k)) :
    (timestampEquality order i j).eval bits =
      (ValidatorExplicit.timestampEquality order i j).eval bits := by
  rw [timestampEquality, eval_projectedEvaluator,
    ValidatorExplicit.eval_timestampEquality_project]
  apply Bool.eq_iff_iff.mpr
  rw [NRA.timestampEquality_decode_correct _ hc hq]
  have h := Formula.PolynomialRationalEquality.equality_correct_of_fits
    (Sum.inl (.inl i)) (Sum.inl (.inl j)) (NRA.decode (project order bits) hc hq)
    (NRA.decode_refRat_fits _ hc hq)
  rw [NRA.decode_wireBits] at h
  simpa only [FixedInput.refValue, FixedInput.refRat, FixedInput.cell, Rat.cast_inj] using h

def timestampDistinctAt (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) : ThresholdCircuit (width σ n k) :=
  if i = j then .const true else orMany
    ![.neg (ValidatorExplicit.inputWire order (.inl i)),
      .neg (ValidatorExplicit.inputWire order (.inl j)), .neg (timestampEquality order i j)]

def timestampsDistinct (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    ThresholdCircuit (width σ n k) := timestampPairs (timestampDistinctAt order)

theorem eval_timestampsDistinct (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool)
    (hc : ∀ c, NRA.CellCanonical (project order bits) c)
    (hq : NRA.UniqueQuery (project order bits)) :
    (timestampsDistinct order).eval bits = (ValidatorExplicit.timestampsDistinct order).eval bits := by
  have hp (i j : Fin (capacity k)) :
      (timestampDistinctAt order i j).eval bits =
        (ValidatorExplicit.timestampDistinctAt order i j).eval bits := by
    by_cases heq : i = j
    · simp [timestampDistinctAt, ValidatorExplicit.timestampDistinctAt, heq]
    · apply Bool.eq_iff_iff.mpr
      simp [timestampDistinctAt, ValidatorExplicit.timestampDistinctAt, heq,
        eval_orMany, Fin.exists_fin_succ, ThresholdCircuit.eval,
        eval_timestampEquality order bits hc hq]
  apply Bool.eq_iff_iff.mpr
  simp only [timestampsDistinct, ValidatorExplicit.timestampsDistinct, timestampPairs, eval_andMany, hp]

def validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : ThresholdCircuit (width σ n k) :=
  andMany ![ValidatorExplicit.allCellsCanonical order, ValidatorExplicit.uniqueQuery order,
    ValidatorExplicit.nonempty order, ValidatorExplicit.rowOwner order,
    ValidatorExplicit.queryActive order, timestampsDistinct order]

private theorem eval_andSix {w : Nat} (A B C D E F : ThresholdCircuit w)
    (input : Fin w → Bool) :
    (andMany ![A,B,C,D,E,F]).eval input = true ↔
      A.eval input = true ∧ B.eval input = true ∧ C.eval input = true ∧
      D.eval input = true ∧ E.eval input = true ∧ F.eval input = true := by
  simp [eval_andMany, Fin.forall_fin_succ]

@[simp] theorem eval_validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (validator order).eval bits = true ↔ NRA.WellFormed (project order bits) := by
  rw [← ValidatorExplicit.eval_validator order bits]
  rw [validator, ValidatorExplicit.validator, eval_andSix, eval_andSix]
  constructor
  · rintro ⟨hc,hq,hn,hr,ha,ht⟩
    refine ⟨hc,hq,hn,hr,ha,?_⟩
    rwa [eval_timestampsDistinct order bits
      ((ValidatorExplicit.eval_allCellsCanonical order bits).mp hc)
      ((ValidatorExplicit.eval_uniqueQuery order bits).mp hq)] at ht
  · rintro ⟨hc,hq,hn,hr,ha,ht⟩
    refine ⟨hc,hq,hn,hr,ha,?_⟩
    rwa [eval_timestampsDistinct order bits
      ((ValidatorExplicit.eval_allCellsCanonical order bits).mp hc)
      ((ValidatorExplicit.eval_uniqueQuery order bits).mp hq)]

theorem eval_validator_iff_valid_image (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (validator order).eval bits = true ↔
      ∃ x : FixedInput σ n (capacity k), x.Valid ∧ Represents order x bits := by
  rw [eval_validator, ← ValidatorExplicit.eval_validator,
    ValidatorExplicit.eval_validator_iff_valid_image]

end
end RV.Extensions.UniformTC0.Routes.Leaves.PolynomialValidator
