module

public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.WeightedStream
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.BitProjection

@[expose] public section

/-!
# Boolean formula evaluation inside the unchanged natural stream language

The theorem below concerns candidate concatenations of `encodeNat` fields.
It does not embed them into the typed `RationalInput` encoding.  The program
and raw bitstream are explicit; the fixed-length projection is proved separately.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

open RV.Extensions

namespace BoolFormula

variable {Atom : Type u}

def formulaProgram (valuation : Atom → Bool) (φ : BoolFormula Atom) : List Int :=
  [4] ++ compile valuation φ 16 ++ [36]

def formulaBits (valuation : Atom → Bool) (φ : BoolFormula Atom) : List Bool :=
  weightBits (formulaProgram valuation φ)

theorem formulaProgram_weights (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    ∀ a ∈ formulaProgram valuation φ, 0 < a ∧ a % 2 = 0 := by
  intro a ha
  simp only [formulaProgram, List.mem_append, List.mem_singleton] at ha
  rcases ha with (rfl | ha) | rfl
  · norm_num
  · exact compile_weights valuation φ 16 (by norm_num) (by norm_num) a ha
  · norm_num

theorem formulaProgram_noBad (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    noBadFold 1 (formulaProgram valuation φ) := by
  rw [formulaProgram, noBadFold_append]
  constructor
  · rw [noBadFold_append]
    refine ⟨safe_initialize.1, ?_⟩
    rw [safe_initialize.2]
    exact noBadFold_compile valuation φ 16 3 (by norm_num) (by norm_num)
  · rw [foldAbs_append, safe_initialize.2,
      foldAbs_compile valuation φ 16 3 (by norm_num) (by norm_num)]
    simpa using (finaltest (eval valuation φ) 32 (by norm_num) (by norm_num)).1

theorem formulaProgram_accepts_iff (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    foldAbs (formulaProgram valuation φ) 1 = 1 ↔ eval valuation φ = true := by
  rw [formulaProgram, foldAbs_append, foldAbs_append, safe_initialize.2,
    foldAbs_compile valuation φ 16 3 (by norm_num) (by norm_num)]
  exact (finaltest (eval valuation φ) 32 (by norm_num) (by norm_num)).2

theorem formulaBits_fields_iff (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    (∃ xs : List Nat, formulaBits valuation φ = xs.flatMap encodeNat) ↔
      eval valuation φ = true := by
  rw [formulaBits, weightBits_fields_iff _ (formulaProgram_weights valuation φ),
    and_iff_left (formulaProgram_noBad valuation φ)]
  exact formulaProgram_accepts_iff valuation φ

theorem formulaBits_boundary_iff (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    NatStreamBoundary (formulaBits valuation φ) (formulaBits valuation φ).length ↔
      eval valuation φ = true := by
  rw [formulaBits, weightBits_boundary_iff _ (formulaProgram_weights valuation φ),
    and_iff_left (formulaProgram_noBad valuation φ)]
  exact formulaProgram_accepts_iff valuation φ

/-- Exact length, independent of the leaf valuation. -/
theorem formulaBits_length (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    (formulaBits valuation φ).length = 20 + 8 * weightCoefficient φ := by
  have hsum : (formulaProgram valuation φ).sum =
      40 + (weightCoefficient φ : Int) * 16 := by
    simp [formulaProgram, compile_sum]
    ring
  have h := weightBits_length_twice _ (formulaProgram_weights valuation φ)
  rw [hsum] at h
  change 2 * ((formulaBits valuation φ).length : Int) =
      40 + (weightCoefficient φ : Int) * 16 at h
  omega

theorem formulaBits_length_le (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    (formulaBits valuation φ).length ≤ 20 + 112 * size φ * 4 ^ height φ := by
  rw [formulaBits_length]
  apply Nat.add_le_add_left
  calc
    8 * weightCoefficient φ ≤ 8 * (14 * size φ * 4 ^ height φ) :=
      Nat.mul_le_mul_left 8 (weightCoefficient_le φ)
    _ = 112 * size φ * 4 ^ height φ := by ring

/-- Fixed output wires, each reading at most one leaf atom. -/
def formulaBitProjection (φ : BoolFormula Atom) : List (SymbolicBit Atom) :=
  (weightBits [4]).map SymbolicBit.constBool ++ bitProjection φ 16 ++
    (weightBits [36]).map SymbolicBit.constBool

theorem eval_formulaBitProjection (valuation : Atom → Bool) (φ : BoolFormula Atom) :
    (formulaBitProjection φ).map (SymbolicBit.eval valuation) = formulaBits valuation φ := by
  simp only [formulaBitProjection, List.map_append, map_eval_const]
  rw [eval_bitProjection valuation φ 16 (by norm_num) (by norm_num)]
  simp only [formulaBits, formulaProgram, weightBits_append]

theorem formulaBitProjection_length (φ : BoolFormula Atom) :
    (formulaBitProjection φ).length = 20 + 8 * weightCoefficient φ := by
  have h := congrArg List.length (eval_formulaBitProjection (fun _ => false) φ)
  simpa [formulaBits_length] using h

end BoolFormula
end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
