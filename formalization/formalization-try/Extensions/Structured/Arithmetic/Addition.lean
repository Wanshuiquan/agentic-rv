module

public import Extensions.Structured.Arithmetic.Multiplication

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic

open RV.Extensions RV.Extensions.ThresholdCircuit

/-- Extend an ordinary word with zero high bits. -/
def binaryPad {a : Nat} (w : Nat) (x : Fin a → Bool) : Fin w → Bool :=
  fun k => if h : k.val < a then x ⟨k.val,h⟩ else false

theorem binaryValue_pad {a w : Nat} (h : a ≤ w) (x : Fin a → Bool) :
    binaryValue (binaryPad w x) = binaryValue x := by
  induction w generalizing a with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      simp [binaryValue]
  | succ w ih =>
      by_cases haw : a ≤ w
      · have hn : ¬w < a := by omega
        calc
          binaryValue (binaryPad (w+1) x) = binaryValue (binaryPad w x) := by
            unfold binaryValue binaryPad
            rw [Fin.sum_univ_castSucc]
            simp [hn]
          _ = binaryValue x := ih haw x
      · have ha : a = w+1 := by omega
        subst a
        congr 1
        funext k
        simp [binaryPad,k.isLt]

def additionWidth (a b : Nat) : Nat := (a+b+1)*binaryBlockWidth 2

/-- Each of two rows is one input word with zero high padding. -/
noncomputable def additionRows (a b : Nat) (x : Fin (a+b) → Bool)
    (i : Fin (Fintype.card (BinaryPosition 2 (a+b) (binaryBlockWidth 2)))) : Bool :=
  let p := binaryPosition i
  if p.1.val = 0 then
    binaryPad ((a+b)*binaryBlockWidth 2) (fun k : Fin a => x (k.castAdd b))
      (finProdFinEquiv p.2)
  else
    binaryPad ((a+b)*binaryBlockWidth 2) (fun k : Fin b => x (k.natAdd a))
      (finProdFinEquiv p.2)

/-- Padding only selects an original wire or a false constant. -/
noncomputable def additionFeed (a b : Nat)
    (i : Fin (Fintype.card (BinaryPosition 2 (a+b) (binaryBlockWidth 2)))) :
    ThresholdCircuit (a+b) :=
  let p := binaryPosition i
  let k := (finProdFinEquiv p.2).val
  if p.1.val = 0 then
    if h : k < a then .input ((⟨k,h⟩ : Fin a).castAdd b) else .const false
  else
    if h : k < b then .input ((⟨k,h⟩ : Fin b).natAdd a) else .const false

theorem eval_additionFeed (a b : Nat) (x : Fin (a+b) → Bool) (i) :
    (additionFeed a b i).eval x = additionRows a b x i := by
  dsimp only [additionFeed,additionRows,binaryPad]
  split <;> split <;> rfl

theorem size_additionFeed (a b : Nat) (i) : (additionFeed a b i).size = 1 := by
  dsimp only [additionFeed]
  split <;> split <;> rfl

theorem depth_additionFeed (a b : Nat) (i) : (additionFeed a b i).depth = 0 := by
  dsimp only [additionFeed]
  split <;> split <;> rfl

noncomputable def additionBit (a b : Nat) (k : Fin (additionWidth a b)) :
    ThresholdCircuit (a+b) :=
  let p : Fin (a+b+1) × Fin (binaryBlockWidth 2) := finProdFinEquiv.symm k
  subst (additionFeed a b) (binaryRowsOutputBit 2 (a+b) p.1.val p.2.val)

private theorem addition_row_value (a b : Nat) (x : Fin (a+b) → Bool) (r : Fin 2) :
    (∑ j ∈ Finset.range (a+b),
      binaryRowDigit (additionRows a b x) r j * (binaryBlockBase 2)^j) =
      if r.val = 0 then binaryValue (fun k : Fin a => x (k.castAdd b))
      else binaryValue (fun k : Fin b => x (k.natAdd a)) := by
  have hw : a+b ≤ (a+b)*binaryBlockWidth 2 := by
    norm_num [binaryBlockWidth]
    omega
  have hpad (u : Nat) (hu : u ≤ a+b) (y : Fin u → Bool) :
      (∑ j : Fin (a+b),
        binaryValue (fun k : Fin (binaryBlockWidth 2) =>
          binaryPad ((a+b)*binaryBlockWidth 2) y (finProdFinEquiv (j,k))) *
          (binaryBlockBase 2)^j.val) = binaryValue y := by
    exact (binaryValue_blockGrouping (binaryPad ((a+b)*binaryBlockWidth 2) y)).symm.trans
      (binaryValue_pad (hu.trans hw) y)
  rw [← Fin.sum_univ_eq_sum_range]
  by_cases hr : r.val = 0
  · rw [if_pos hr]
    convert hpad a (by omega) (fun k : Fin a => x (k.castAdd b)) using 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold binaryRowDigit
    rw [dif_pos j.isLt]
    congr 1
    funext k
    simp [additionRows,binaryPosition,hr]
  · rw [if_neg hr]
    convert hpad b (by omega) (fun k : Fin b => x (k.natAdd a)) using 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold binaryRowDigit
    rw [dif_pos j.isLt]
    congr 1
    funext k
    simp [additionRows,binaryPosition,hr]

theorem additionRows_value (a b : Nat) (x : Fin (a+b) → Bool) :
    (∑ r, ∑ j ∈ Finset.range (a+b),
      binaryRowDigit (additionRows a b x) r j * (binaryBlockBase 2)^j) =
      binaryValue (fun k : Fin a => x (k.castAdd b)) +
        binaryValue (fun k : Fin b => x (k.natAdd a)) := by
  simp_rw [addition_row_value]
  simp [Fin.sum_univ_two]

/-- Exact decoded-value correctness of the binary addition circuit. -/
theorem additionBit_value (a b : Nat) (x : Fin (a+b) → Bool) :
    binaryValue (fun k : Fin (additionWidth a b) => (additionBit a b k).eval x) =
      binaryValue (fun k : Fin a => x (k.castAdd b)) +
        binaryValue (fun k : Fin b => x (k.natAdd a)) := by
  change binaryValue (fun k : Fin ((a+b+1)*binaryBlockWidth 2) =>
    (additionBit a b k).eval x) = _
  rw [binaryValue_blockGrouping]
  simp only [additionBit,Equiv.symm_apply_apply,eval_subst]
  have hfeed : (fun i => (additionFeed a b i).eval x) = additionRows a b x := by
    funext i
    exact eval_additionFeed a b x i
  rw [hfeed]
  change (∑ j : Fin (a+b+1), binaryRowsOutputDigit (additionRows a b x) j.val *
      (binaryBlockBase 2)^j.val) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j => binaryRowsOutputDigit (additionRows a b x) j * (binaryBlockBase 2)^j) (a+b+1),
    binaryRowsOutput_reconstruct,additionRows_value]

theorem depth_additionBit_le (a b : Nat) (k : Fin (additionWidth a b)) :
    (additionBit a b k).depth ≤ 11 := by
  dsimp only [additionBit]
  exact (depth_subst_le (additionFeed a b) _ 0
    (fun i => (depth_additionFeed a b i).le)).trans
    (Nat.add_le_add_right (depth_binaryRowsOutputBit_le _ _ _ _) 0)

/-- Explicit quadratic size budget for each output bit. -/
def additionBudget (a b : Nat) : Nat :=
  1+16*(4+2*6) + (6+2*(1+16*(1+16*(9+4*6))) +
    2*(a+b)*(1+(a+b+1)*(1+16*(1+16*(9+4*6)))))

theorem size_additionBit_le (a b : Nat) (k : Fin (additionWidth a b)) :
    (additionBit a b k).size ≤ additionBudget a b := by
  let p : Fin (a+b+1) × Fin (binaryBlockWidth 2) := finProdFinEquiv.symm k
  have hout : (binaryRowsOutputBit 2 (a+b) p.1.val p.2.val).size ≤
      outputZeroBudget 4 6 + outputBitBudget 4 6 (a+b) := by
    cases hj : p.1.val with
    | zero =>
        have hz := size_outputBitZero_le (binaryBlockBase 2) (2*(binaryBlockBase 2-1))
          (binaryColumnWeight 2 (a+b) (binaryBlockWidth 2))
          (binaryColumnWeight_sum_le 2 (a+b) (binaryBlockWidth 2)) p.2.val
        exact hz.trans (Nat.le_add_right _ _)
    | succ j =>
        have hjle : j ≤ a+b := by have := p.1.isLt; omega
        have hz := size_binaryRowsOutputBit_le 2 (a+b) j p.2.val
        have hb : outputBitBudget 4 6 j ≤ outputBitBudget 4 6 (a+b) := by
          unfold outputBitBudget
          gcongr
        exact (hz.trans hb).trans (Nat.le_add_left _ _)
  have hs := size_subst_le (additionFeed a b)
    (binaryRowsOutputBit 2 (a+b) p.1.val p.2.val) 1 (by omega)
    (fun i => (size_additionFeed a b i).le)
  change (subst (additionFeed a b) (binaryRowsOutputBit 2 (a+b) p.1.val p.2.val)).size ≤ _
  have hb : outputZeroBudget 4 6 + outputBitBudget 4 6 (a+b) = additionBudget a b := by
    norm_num [outputZeroBudget,outputBitBudget,localTableBudget,smallBound,additionBudget]
  simpa only [Nat.mul_one,hb] using hs.trans (Nat.mul_one _ ▸ hout)

theorem additionWidth_eq (a b : Nat) : additionWidth a b = 2*(a+b+1) := by
  norm_num [additionWidth,binaryBlockWidth]
  omega

end RV.Extensions.Structured.Arithmetic
