module

public import Extensions.Structured.Arithmetic.IteratedAddition
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic

open RV.Extensions RV.Extensions.ThresholdCircuit

/-- Product output has one final carry block beyond the partial-row width. -/
def multiplicationWidth (a b : Nat) : Nat := (a+b+1)*binaryBlockWidth (a*b)

theorem multiplication_row_width (a b : Nat) :
    a+b ≤ (a+b)*binaryBlockWidth (a*b) := by
  have hb : 1 ≤ binaryBlockWidth (a*b) := by simp [binaryBlockWidth]
  simpa using Nat.mul_le_mul_left (a+b) hb

/-- Semantic partial rows, with one AND bit for each input-bit pair. -/
noncomputable def multiplicationRows (a b : Nat) (x : Fin (a+b) → Bool)
    (i : Fin (Fintype.card (BinaryPosition (a*b) (a+b) (binaryBlockWidth (a*b))))) : Bool :=
  let p := binaryPosition i
  let r := finProdFinEquiv.symm p.1
  binaryPartialRow (multiplication_row_width a b)
    (fun k : Fin a => x (k.castAdd b)) (fun k : Fin b => x (k.natAdd a))
    r.1 r.2 (finProdFinEquiv p.2)

/-- Every replacement is either a false constant or one two-input AND. -/
noncomputable def multiplicationFeed (a b : Nat)
    (i : Fin (Fintype.card (BinaryPosition (a*b) (a+b) (binaryBlockWidth (a*b))))) :
    ThresholdCircuit (a+b) :=
  let p := binaryPosition i
  let r : Fin a × Fin b := finProdFinEquiv.symm p.1
  if (finProdFinEquiv p.2).val = r.1.val+r.2.val then
    and2 (.input (r.1.castAdd b)) (.input (r.2.natAdd a))
  else .const false

theorem eval_multiplicationFeed (a b : Nat) (x : Fin (a+b) → Bool) (i) :
    (multiplicationFeed a b i).eval x = multiplicationRows a b x i := by
  apply Bool.eq_iff_iff.mpr
  simp only [multiplicationFeed,multiplicationRows,binaryPartialRow]
  split <;> simp_all [Fin.ext_iff,eval_and2,ThresholdCircuit.eval]

theorem size_multiplicationFeed_le (a b : Nat) (i) :
    (multiplicationFeed a b i).size ≤ 3 := by
  dsimp only [multiplicationFeed]
  split <;> simp [ThresholdCircuit.size]

theorem depth_multiplicationFeed_le (a b : Nat) (i) :
    (multiplicationFeed a b i).depth ≤ 1 := by
  dsimp only [multiplicationFeed]
  split
  · exact depth_and2_le _ _
  · simp [ThresholdCircuit.depth]

/-- One bit of the ordinary flat binary product output. -/
noncomputable def multiplicationBit (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    ThresholdCircuit (a+b) :=
  let p : Fin (a+b+1) × Fin (binaryBlockWidth (a*b)) := finProdFinEquiv.symm k
  subst (multiplicationFeed a b)
    (binaryRowsOutputBit (a*b) (a+b) p.1.val p.2.val)

private theorem multiplication_row_value (a b : Nat) (x : Fin (a+b) → Bool)
    (r : Fin (a*b)) :
    (∑ j ∈ Finset.range (a+b),
      binaryRowDigit (multiplicationRows a b x) r j * (binaryBlockBase (a*b))^j) =
      binaryValue (binaryPartialRow (multiplication_row_width a b)
        (fun k : Fin a => x (k.castAdd b)) (fun k : Fin b => x (k.natAdd a))
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) := by
  rw [← Fin.sum_univ_eq_sum_range,binaryValue_blockGrouping]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold binaryRowDigit
  rw [dif_pos j.isLt]
  congr 1
  funext k
  simp [multiplicationRows,binaryPosition]

/-- The addition instance receives exactly the ordinary multiplication partial rows. -/
theorem multiplicationRows_value (a b : Nat) (x : Fin (a+b) → Bool) :
    (∑ r, ∑ j ∈ Finset.range (a+b),
      binaryRowDigit (multiplicationRows a b x) r j * (binaryBlockBase (a*b))^j) =
      binaryValue (fun k : Fin a => x (k.castAdd b)) *
        binaryValue (fun k : Fin b => x (k.natAdd a)) := by
  simp_rw [multiplication_row_value]
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simpa only [Equiv.symm_apply_apply] using
    binaryPartialRows_sum (multiplication_row_width a b)
      (fun k : Fin a => x (k.castAdd b)) (fun k : Fin b => x (k.natAdd a))

/-- Exact decoded-value correctness for the concrete binary multiplication circuit. -/
theorem multiplicationBit_value (a b : Nat) (x : Fin (a+b) → Bool) :
    binaryValue (fun k : Fin (multiplicationWidth a b) => (multiplicationBit a b k).eval x) =
      binaryValue (fun k : Fin a => x (k.castAdd b)) *
        binaryValue (fun k : Fin b => x (k.natAdd a)) := by
  change binaryValue (fun k : Fin ((a+b+1)*binaryBlockWidth (a*b)) =>
    (multiplicationBit a b k).eval x) = _
  rw [binaryValue_blockGrouping]
  simp only [multiplicationBit,Equiv.symm_apply_apply,eval_subst]
  have hfeed : (fun i => (multiplicationFeed a b i).eval x) = multiplicationRows a b x := by
    funext i
    exact eval_multiplicationFeed a b x i
  rw [hfeed]
  change (∑ j : Fin (a+b+1), binaryRowsOutputDigit (multiplicationRows a b x) j.val *
      (binaryBlockBase (a*b))^j.val) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j => binaryRowsOutputDigit (multiplicationRows a b x) j *
      (binaryBlockBase (a*b))^j) (a+b+1),
    binaryRowsOutput_reconstruct,multiplicationRows_value]

theorem depth_multiplicationBit_le (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (multiplicationBit a b k).depth ≤ 12 := by
  unfold multiplicationBit
  exact (depth_subst_le _ _ 1 (depth_multiplicationFeed_le a b)).trans
    (Nat.add_le_add_right (depth_binaryRowsOutputBit_le _ _ _ _) 1)

/-- Explicit polynomial bound; no logarithm or subtraction occurs in the budget. -/
def multiplicationBudget (a b : Nat) : Nat :=
  let B := 2*(a*b+1)
  let W := a*b*B
  let L := 1+B*B*(1+B*B*(9+4*W))
  3*((1+B*B*(4+2*W)) + (6+2*L+2*(a+b)*(1+(a+b+1)*L)))

private theorem outputZeroBudget_mono {B B' W W' : Nat}
    (hB : B ≤ B') (hW : W ≤ W') : outputZeroBudget B W ≤ outputZeroBudget B' W' := by
  unfold outputZeroBudget smallBound
  gcongr

private theorem outputBitBudget_mono {B B' W W' j j' : Nat}
    (hB : B ≤ B') (hW : W ≤ W') (hj : j ≤ j') :
    outputBitBudget B W j ≤ outputBitBudget B' W' j' := by
  unfold outputBitBudget localTableBudget smallBound
  gcongr

theorem size_multiplicationBit_le (a b : Nat) (k : Fin (multiplicationWidth a b)) :
    (multiplicationBit a b k).size ≤ multiplicationBudget a b := by
  let p : Fin (a+b+1) × Fin (binaryBlockWidth (a*b)) := finProdFinEquiv.symm k
  have hB := (binaryBlockBase_bounds (a*b)).2
  have hW : a*b*(binaryBlockBase (a*b)-1) ≤ a*b*(2*(a*b+1)) := by
    gcongr
    omega
  have hout : (binaryRowsOutputBit (a*b) (a+b) p.1.val p.2.val).size ≤
      outputZeroBudget (2*(a*b+1)) (a*b*(2*(a*b+1))) +
      outputBitBudget (2*(a*b+1)) (a*b*(2*(a*b+1))) (a+b) := by
    cases hj : p.1.val with
    | zero =>
        have hzero := size_outputBitZero_le (binaryBlockBase (a*b))
          (a*b*(binaryBlockBase (a*b)-1))
          (binaryColumnWeight (a*b) (a+b) (binaryBlockWidth (a*b)))
          (binaryColumnWeight_sum_le (a*b) (a+b) (binaryBlockWidth (a*b))) p.2.val
        exact (hzero.trans (outputZeroBudget_mono hB hW)).trans (Nat.le_add_right _ _)
    | succ j =>
        have hjle : j ≤ a+b := by have := p.1.isLt; omega
        exact ((size_binaryRowsOutputBit_le (a*b) (a+b) j p.2.val).trans
          (outputBitBudget_mono hB hW hjle)).trans (Nat.le_add_left _ _)
  have hs := size_subst_le (multiplicationFeed a b)
    (binaryRowsOutputBit (a*b) (a+b) p.1.val p.2.val) 3 (by omega)
    (size_multiplicationFeed_le a b)
  change (subst (multiplicationFeed a b)
    (binaryRowsOutputBit (a*b) (a+b) p.1.val p.2.val)).size ≤ _
  have hp : 0 < 2*(a*b+1) := by omega
  have hb : 1 ≤ (2*(a*b+1))*(2*(a*b+1)) := Nat.mul_pos hp hp
  have heq : smallBound (2*(a*b+1))+1 = (2*(a*b+1))*(2*(a*b+1)) := by
    exact Nat.sub_add_cancel hb
  have hpoly :
      (outputZeroBudget (2*(a*b+1)) (a*b*(2*(a*b+1))) +
      outputBitBudget (2*(a*b+1)) (a*b*(2*(a*b+1))) (a+b))*3 =
        multiplicationBudget a b := by
    simp only [outputZeroBudget,outputBitBudget,localTableBudget,heq,multiplicationBudget]
    ring
  exact hs.trans (hpoly ▸ Nat.mul_le_mul_right 3 hout)

private theorem width_le_two_pow (b : Nat) : b ≤ 2^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ]; have := Nat.two_pow_pos b; omega

/-- The output padding itself is polynomial in the ordinary input width. -/
theorem multiplicationWidth_le (a b : Nat) :
    multiplicationWidth a b ≤ (a+b+1)*(2*(a*b+1)) := by
  apply Nat.mul_le_mul_left
  exact (width_le_two_pow _).trans (binaryBlockBase_bounds (a*b)).2

end RV.Extensions.Structured.Arithmetic
