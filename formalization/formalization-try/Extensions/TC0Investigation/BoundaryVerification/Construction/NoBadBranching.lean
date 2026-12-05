module

public import Extensions.TC0Investigation.BoundaryVerification.CounterDynamics

@[expose] public section

/-!
# A no-bad branching family for the ordered absolute-difference fold

This file records a limitation of explicit branch enumeration.  Starting from
signed magnitude three, the block `[6, 6]` preserves the signed state while
`[8, 2]` negates it.  Both blocks avoid the canonical bad equality.  Thus an
arbitrary Boolean word can be represented by a linearly long, no-bad weight
sequence.  This is not a lower bound against threshold formulas: the gadget
itself has a compressed parity description.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Construction

/-- A signed lift of `u ↦ |u - a|`. -/
def signedStep (z a : Int) : Int :=
  if 0 ≤ z then z - a else z + a

theorem abs_signedStep (z a : Int) (_ha : 0 ≤ a) :
    abs (signedStep z a) = abs (abs z - a) := by
  by_cases hz : 0 ≤ z
  · simp [signedStep, hz, abs_of_nonneg hz]
  · have hn : z < 0 := lt_of_not_ge hz
    rw [signedStep, ite_eq_right hz, abs_of_neg hn, ← abs_neg (z + a)]
    congr 1
    omega

def signedFold : Int → List Int → Int
  | z, [] => z
  | z, a :: as => signedFold (signedStep z a) as

theorem signedFold_append (z : Int) (as bs : List Int) :
    signedFold z (as ++ bs) = signedFold (signedFold z as) bs := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih => exact ih (signedStep z a)

/-- The canonical rejection equality expressed on a signed lift. -/
def signedBad (z a : Int) : Prop :=
  |z| = a + 1

def NoSignedBad : Int → List Int → Prop
  | _, [] => True
  | z, a :: as => ¬ signedBad z a ∧ NoSignedBad (signedStep z a) as

def branchWeights : List Bool → List Int
  | [] => []
  | false :: bs => 6 :: 6 :: branchWeights bs
  | true :: bs => 8 :: 2 :: branchWeights bs

def fullBranchWeights (choices : List Bool) : List Int :=
  4 :: (branchWeights choices ++ [4])

private theorem eq_three_or_neg_three {z : Int} (hz : |z| = 3) :
    z = 3 ∨ z = -3 := by
  by_cases h : 0 ≤ z
  · left
    rw [abs_of_nonneg h] at hz
    omega
  · right
    have hn : z < 0 := lt_of_not_ge h
    rw [abs_of_neg hn] at hz
    omega

theorem block66_end {z : Int} (hz : |z| = 3) :
    signedFold z [6, 6] = z := by
  rcases eq_three_or_neg_three hz with rfl | rfl <;>
    norm_num [signedFold, signedStep]

theorem block82_end {z : Int} (hz : |z| = 3) :
    signedFold z [8, 2] = -z := by
  rcases eq_three_or_neg_three hz with rfl | rfl <;>
    norm_num [signedFold, signedStep]

theorem block66_noBad {z : Int} (hz : |z| = 3) :
    NoSignedBad z [6, 6] := by
  rcases eq_three_or_neg_three hz with rfl | rfl <;>
    norm_num [NoSignedBad, signedBad, signedStep]

theorem block82_noBad {z : Int} (hz : |z| = 3) :
    NoSignedBad z [8, 2] := by
  rcases eq_three_or_neg_three hz with rfl | rfl <;>
    norm_num [NoSignedBad, signedBad, signedStep]

theorem noSignedBad_append {z : Int} {as bs : List Int}
    (ha : NoSignedBad z as)
    (hb : NoSignedBad (signedFold z as) bs) :
    NoSignedBad z (as ++ bs) := by
  induction as generalizing z with
  | nil => simpa [NoSignedBad, signedFold] using hb
  | cons a as ih =>
      rcases ha with ⟨hhead, htail⟩
      exact ⟨hhead, ih htail hb⟩

theorem branchWeights_end {z : Int} (choices : List Bool) (hz : |z| = 3) :
    |signedFold z (branchWeights choices)| = 3 := by
  induction choices generalizing z with
  | nil => simpa [branchWeights, signedFold] using hz
  | cons choice choices ih =>
      cases choice with
      | false =>
          have hblock := block66_end hz
          simp only [signedFold] at hblock
          simp only [branchWeights, signedFold]
          rw [hblock]
          exact ih hz
      | true =>
          have hn : |-z| = 3 := by simpa using hz
          have hblock := block82_end hz
          simp only [signedFold] at hblock
          simp only [branchWeights, signedFold]
          rw [hblock]
          exact ih hn

theorem branchWeights_noBad {z : Int} (choices : List Bool) (hz : |z| = 3) :
    NoSignedBad z (branchWeights choices) := by
  induction choices generalizing z with
  | nil => simp [branchWeights, NoSignedBad]
  | cons choice choices ih =>
      cases choice with
      | false =>
          have hblock := block66_noBad hz
          have htail : NoSignedBad (signedFold z [6, 6])
              (branchWeights choices) := by
            simpa [block66_end hz] using ih hz
          simpa [branchWeights] using noSignedBad_append hblock htail
      | true =>
          have hblock := block82_noBad hz
          have hn : |-z| = 3 := by simpa using hz
          have htail : NoSignedBad (signedFold z [8, 2])
              (branchWeights choices) := by
            simpa [block82_end hz] using ih hn
          simpa [branchWeights] using noSignedBad_append hblock htail

private theorem finalFour_end {z : Int} (hz : |z| = 3) :
    |signedFold z [4]| = 1 := by
  rcases eq_three_or_neg_three hz with rfl | rfl <;>
    norm_num [signedFold, signedStep]

private theorem finalFour_noBad {z : Int} (hz : |z| = 3) :
    NoSignedBad z [4] := by
  rcases eq_three_or_neg_three hz with rfl | rfl <;>
    norm_num [NoSignedBad, signedBad, signedStep]

theorem fullBranchWeights_end (choices : List Bool) :
    |signedFold 1 (fullBranchWeights choices)| = 1 := by
  have hstart : signedStep 1 4 = -3 := by norm_num [signedStep]
  have hmiddle : |signedFold (-3) (branchWeights choices)| = 3 :=
    branchWeights_end choices (by norm_num)
  rw [fullBranchWeights, signedFold, hstart, signedFold_append]
  exact finalFour_end hmiddle

theorem fullBranchWeights_noBad (choices : List Bool) :
    NoSignedBad 1 (fullBranchWeights choices) := by
  have hstart : signedStep 1 4 = -3 := by norm_num [signedStep]
  have hfirst : NoSignedBad 1 [4] := by
    norm_num [NoSignedBad, signedBad, signedStep]
  have hmiddle : NoSignedBad (-3) (branchWeights choices) :=
    branchWeights_noBad choices (by norm_num)
  have hmiddleEnd : |signedFold (-3) (branchWeights choices)| = 3 :=
    branchWeights_end choices (by norm_num)
  have hlast : NoSignedBad (signedFold (-3) (branchWeights choices)) [4] :=
    finalFour_noBad hmiddleEnd
  have hrest : NoSignedBad (-3) (branchWeights choices ++ [4]) :=
    noSignedBad_append hmiddle hlast
  simpa [fullBranchWeights, signedFold, hstart] using
    noSignedBad_append hfirst hrest

theorem branchWeights_length (choices : List Bool) :
    (branchWeights choices).length = 2 * choices.length := by
  induction choices with
  | nil => simp [branchWeights]
  | cons choice choices ih => cases choice <;> simp [branchWeights, ih] <;> omega

theorem fullBranchWeights_length (choices : List Bool) :
    (fullBranchWeights choices).length = 2 * choices.length + 2 := by
  simp [fullBranchWeights, branchWeights_length]


theorem branchWeights_positive_even {choices : List Bool} {a : Int}
    (ha : a ∈ branchWeights choices) : 0 < a ∧ Even a := by
  induction choices with
  | nil => simp [branchWeights] at ha
  | cons choice choices ih =>
      cases choice <;> simp only [branchWeights, List.mem_cons] at ha
      · rcases ha with rfl | rfl | ha <;> norm_num at *
        exact ih ha
      · rcases ha with rfl | rfl | ha <;> norm_num at *
        exact ih ha

theorem fullBranchWeights_positive_even {choices : List Bool} {a : Int}
    (ha : a ∈ fullBranchWeights choices) : 0 < a ∧ Even a := by
  simp [fullBranchWeights] at ha
  rcases ha with rfl | ha | rfl
  · norm_num
  · exact branchWeights_positive_even ha
  · norm_num

theorem branchWeights_sum_le (choices : List Bool) :
    (branchWeights choices).sum ≤ 12 * (choices.length : Int) := by
  induction choices with
  | nil => simp [branchWeights]
  | cons choice choices ih =>
      cases choice <;> simp [branchWeights] <;> omega

theorem fullBranchWeights_sum_le (choices : List Bool) :
    (fullBranchWeights choices).sum ≤ 12 * (choices.length : Int) + 8 := by
  have hb := branchWeights_sum_le choices
  simp only [fullBranchWeights, List.sum_cons, List.sum_append, List.sum_nil]
  omega

end RV.Extensions.TC0Investigation.BoundaryVerification.Construction
