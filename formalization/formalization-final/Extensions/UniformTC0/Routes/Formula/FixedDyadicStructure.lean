module

public import Extensions.UniformTC0.Routes.Formula.FixedDyadicCorrect

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization
open RV.Extensions.UniformTC0.Routes.Composition

noncomputable section

variable {n : Nat}

private theorem leaf_le_budget (radix s depth : Nat) (hr : s + 1 ≤ radix) :
    1 ≤ budget radix depth := by
  have hr0 : radix ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by omega : 0 < s + 1) hr)
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hr0)

private theorem neg_le_budget (radix s d : Nat) (hr : s + 1 ≤ radix)
    (C : ThresholdCircuit n) (hs : C.neg.size ≤ s) (hd : C.neg.depth ≤ d+1) :
    (GateBlock.neg (compileAt radix s hr d C (by
      simp only [ThresholdCircuit.size] at hs ⊢; omega) (by
      simp only [ThresholdCircuit.depth] at hd ⊢; omega))).toCircuit.gateCount ≤
      budget radix (d+1) := by
  change budget radix d + 1 ≤ budget radix (d+1)
  rw [budget_succ]
  have hb := budget_pos (by omega : 0 < radix) d
  have hs1 : 1 ≤ s := by simp only [ThresholdCircuit.size] at hs; omega
  have hr2 : 2 ≤ radix := le_trans (Nat.add_le_add_right hs1 1) hr
  nlinarith

private theorem threshold_le_budget (radix s d arity cutoff : Nat)
    (hr : s + 1 ≤ radix) (child : Fin arity → ThresholdCircuit n)
    (hs : (ThresholdCircuit.threshold arity cutoff child).size ≤ s)
    (hd : (ThresholdCircuit.threshold arity cutoff child).depth ≤ d+1) :
    (GateBlock.parallelThreshold arity (budget_pos (by omega : 0 < radix) d)
      (fun i => compileAt radix s hr d (child i) ((child_size_le child i).trans hs)
        (child_depth_le child hd i))
      (TreeCompiler.effectiveCutoff arity cutoff)).toCircuit.gateCount ≤
      budget radix (d+1) := by
  simp only [GateBlock.parallelThreshold_gateCount, budget_succ]
  have ha : arity + 1 ≤ radix := by
    have has : arity ≤ s :=
      (TreeCompiler.threshold_arity_le_size arity cutoff child).trans hs
    omega
  have hb := budget_pos (by omega : 0 < radix) d
  nlinarith

/-- Structural well-formedness of the fixed-allowance layout. -/
theorem compileAt_wellFormed (radix s : Nat) (hr : s + 1 ≤ radix)
    (depth : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s)
    (hd : C.depth ≤ depth) :
    (compileAt radix s hr depth C hs hd).toCircuit.WellFormed := by
  induction depth generalizing C with
  | zero =>
      cases C with
      | input i =>
          rw [compileAt.eq_1]
          exact pad_wellFormed _ _ (leaf_le_budget radix s 0 hr)
            (TreeCompiler.compile_wellFormed _)
      | const b =>
          rw [compileAt.eq_2]
          exact pad_wellFormed _ _ (leaf_le_budget radix s 0 hr)
            (TreeCompiler.compile_wellFormed _)
      | neg C => simp [ThresholdCircuit.depth] at hd
      | threshold arity cutoff child => simp [ThresholdCircuit.depth] at hd
  | succ d ih =>
      cases C with
      | input i =>
          rw [compileAt.eq_5]
          exact pad_wellFormed _ _ (leaf_le_budget radix s (d+1) hr)
            (TreeCompiler.compile_wellFormed _)
      | const b =>
          rw [compileAt.eq_6]
          exact pad_wellFormed _ _ (leaf_le_budget radix s (d+1) hr)
            (TreeCompiler.compile_wellFormed _)
      | neg C =>
          rw [compileAt.eq_7]
          apply pad_wellFormed _ _ (neg_le_budget radix s d hr C hs hd)
          exact GateBlock.neg_wellFormed _ (ih _ (by
            simp only [ThresholdCircuit.size] at hs ⊢; omega) (by
            simp only [ThresholdCircuit.depth] at hd ⊢; omega))
      | threshold arity cutoff child =>
          rw [compileAt.eq_8]
          apply pad_wellFormed _ _
            (threshold_le_budget radix s d arity cutoff hr child hs hd)
          apply GateBlock.parallelThreshold_wellFormed
          · intro i
            exact ih (child i) ((child_size_le child i).trans hs)
              (child_depth_le child hd i)
          · have has : arity ≤ s :=
              (TreeCompiler.threshold_arity_le_size arity cutoff child).trans hs
            have hc : TreeCompiler.effectiveCutoff arity cutoff ≤ arity + 1 := by
              simp [TreeCompiler.effectiveCutoff]
            have hb : 1 ≤ budget radix d := Nat.one_le_iff_ne_zero.mpr
              (pow_ne_zero _ (Nat.ne_of_gt (by omega : 0 < radix)))
            nlinarith

/-- No path exceeds the supplied fixed depth allowance. -/
theorem compileAt_depthAtMost (radix s : Nat) (hr : s + 1 ≤ radix)
    (depth : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s)
    (hd : C.depth ≤ depth) :
    (compileAt radix s hr depth C hs hd).toCircuit.DepthAtMost depth := by
  induction depth generalizing C with
  | zero =>
      cases C with
      | input i =>
          rw [compileAt.eq_1]
          exact pad_depth _ _ (leaf_le_budget radix s 0 hr) _
            (TreeCompiler.compile_depthAtMost _)
      | const b =>
          rw [compileAt.eq_2]
          exact pad_depth _ _ (leaf_le_budget radix s 0 hr) _
            (TreeCompiler.compile_depthAtMost _)
      | neg C => simp [ThresholdCircuit.depth] at hd
      | threshold arity cutoff child => simp [ThresholdCircuit.depth] at hd
  | succ d ih =>
      cases C with
      | input i =>
          rw [compileAt.eq_5]
          exact pad_depth _ _ (leaf_le_budget radix s (d+1) hr) _
            (depthAtMost_mono _ (TreeCompiler.compile_depthAtMost _) (by omega))
      | const b =>
          rw [compileAt.eq_6]
          exact pad_depth _ _ (leaf_le_budget radix s (d+1) hr) _
            (depthAtMost_mono _ (TreeCompiler.compile_depthAtMost _) (by omega))
      | neg C =>
          rw [compileAt.eq_7]
          apply pad_depth _ _ (neg_le_budget radix s d hr C hs hd)
          change (negate (compileAt radix s hr d C _ _).toCircuit).DepthAtMost (d+1)
          apply negate_depthAtMost
          exact ih C (by simp only [ThresholdCircuit.size] at hs ⊢; omega)
            (by simp only [ThresholdCircuit.depth] at hd ⊢; omega)
      | threshold arity cutoff child =>
          rw [compileAt.eq_8]
          apply pad_depth _ _
            (threshold_le_budget radix s d arity cutoff hr child hs hd)
          apply GateBlock.parallelThreshold_depthAtMost
          intro i
          exact ih (child i) ((child_size_le child i).trans hs)
            (child_depth_le child hd i)

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler
