module

public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompilerCorrect
public import Extensions.UniformTC0.Routes.Formula.Depth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Composition
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

variable {n : Nat}


theorem one_le_budget (s : Nat) : 1 ≤ budget s 0 := by
  have := two_le_radix s
  simpa [budget] using (show 1 ≤ radix s by omega)

theorem neg_raw_le_budget (s d : Nat) : budget s d + 1 ≤ budget s (1 + d) := by
  rw [show 1 + d = d + 1 by omega, budget_succ]
  have hb := budget_pos s d
  have hr := two_le_radix s
  nlinarith

theorem threshold_raw_le_budget (s arity cutoff : Nat)
    (child : Fin arity → ThresholdCircuit n)
    (hs : (ThresholdCircuit.threshold arity cutoff child).size ≤ s) :
    arity * budget s (Finset.univ.sup fun i => (child i).depth) + 1 ≤
      budget s (ThresholdCircuit.threshold arity cutoff child).depth := by
  let d := Finset.univ.sup (fun i : Fin arity => (child i).depth)
  simp only [ThresholdCircuit.depth]
  rw [show 1 + d = d + 1 by omega, budget_succ]
  have ha : arity + 1 ≤ radix s := by
    have has : arity ≤ s :=
      (TreeCompiler.threshold_arity_le_size arity cutoff child).trans hs
    have hr := size_lt_radix s
    omega
  have hb := budget_pos s d
  nlinarith

/-- Every padded dyadic circuit satisfies the indexed structural conditions. -/
theorem compileWith_wellFormed (s : Nat) (C : ThresholdCircuit n)
    (hs : C.size ≤ s) : (compileWith s C hs).toCircuit.WellFormed := by
  induction C with
  | input i =>
      rw [compileWith.eq_1]
      apply pad_wellFormed
      · exact one_le_budget s
      · exact TreeCompiler.compile_wellFormed (.input i)
  | const b =>
      rw [compileWith.eq_2]
      apply pad_wellFormed
      · exact one_le_budget s
      · exact TreeCompiler.compile_wellFormed (.const b)
  | neg C ih =>
      rw [compileWith.eq_3]
      apply pad_wellFormed
      · exact neg_raw_le_budget s C.depth
      · exact GateBlock.neg_wellFormed _ (ih _)
  | threshold arity cutoff child ih =>
      rw [compileWith.eq_4]
      apply pad_wellFormed
      · exact threshold_raw_le_budget s arity cutoff child hs
      · apply GateBlock.parallelThreshold_wellFormed
        · intro i
          apply pad_wellFormed
          · apply budget_mono_depth
            exact Finset.le_sup (s := Finset.univ)
              (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i)
          · exact ih i _
        · have hg := budget_pos s
            (Finset.univ.sup fun i : Fin arity => (child i).depth)
          have hc : TreeCompiler.effectiveCutoff arity cutoff ≤ arity + 1 := by
            simp [TreeCompiler.effectiveCutoff]
          nlinarith

@[simp] theorem compile_wellFormed (C : ThresholdCircuit n) :
    (compile C).toCircuit.WellFormed := compileWith_wellFormed C.size C le_rfl

/-- Padding does not increase the source tree depth. -/
theorem compileWith_depthAtMost (s : Nat) (C : ThresholdCircuit n)
    (hs : C.size ≤ s) : (compileWith s C hs).toCircuit.DepthAtMost C.depth := by
  induction C with
  | input i =>
      rw [compileWith.eq_1]
      apply pad_depth
      · exact one_le_budget s
      · exact TreeCompiler.compile_depthAtMost (.input i)
  | const b =>
      rw [compileWith.eq_2]
      apply pad_depth
      · exact one_le_budget s
      · exact TreeCompiler.compile_depthAtMost (.const b)
  | neg C ih =>
      rw [compileWith.eq_3]
      apply pad_depth
      · exact neg_raw_le_budget s C.depth
      · change (Composition.negate (compileWith s C _).toCircuit).DepthAtMost (1 + C.depth)
        simpa only [Nat.add_comm] using (negate_depthAtMost _ (ih _))
  | threshold arity cutoff child ih =>
      rw [compileWith.eq_4]
      let d := Finset.univ.sup (fun i : Fin arity => (child i).depth)
      apply pad_depth
      · exact threshold_raw_le_budget s arity cutoff child hs
      · have hsize (i : Fin arity) : (child i).size ≤ s :=
          (child_size_le child i).trans hs
        have hslot (i : Fin arity) : budget s (child i).depth ≤ budget s d := by
          apply budget_mono_depth
          exact Finset.le_sup (s := Finset.univ)
            (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i)
        let blocks : Fin arity → GateBlock n (budget s d) := fun i =>
          GateBlock.ofCircuit
            (pad (compileWith s (child i) (hsize i)).toCircuit (budget s d) (hslot i))
        have hblocks : ∀ i, (blocks i).toCircuit.DepthAtMost d := by
          intro i
          apply pad_depth
          · exact hslot i
          · exact depthAtMost_mono _ (ih i (hsize i))
              (Finset.le_sup (s := Finset.univ)
                (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i))
        have hp := GateBlock.parallelThreshold_depthAtMost arity (budget_pos s d)
          blocks (TreeCompiler.effectiveCutoff arity cutoff) d hblocks
        exact depthAtMost_mono _ hp (by
          simp only [ThresholdCircuit.depth, d]
          omega)

@[simp] theorem compile_depthAtMost (C : ThresholdCircuit n) :
    (compile C).toCircuit.DepthAtMost C.depth :=
  compileWith_depthAtMost C.size C le_rfl

/-- The exact power-of-two allocation remains polynomial for fixed depth. -/
theorem budget_le_polynomial (s d : Nat) :
    budget s d ≤ 2 ^ (d + 1) * (s + 1) ^ (d + 1) := by
  calc
    budget s d = radix s ^ (d + 1) := rfl
    _ ≤ (2 * (s + 1)) ^ (d + 1) :=
      Nat.pow_le_pow_left (radix_le_twice s) (d + 1)
    _ = 2 ^ (d + 1) * (s + 1) ^ (d + 1) := by rw [mul_pow]

/-- Gate count is definitionally the fixed dyadic budget. -/
theorem compile_gateCount_le_polynomial (C : ThresholdCircuit n) :
    (compile C).toCircuit.gateCount ≤
      2 ^ (C.depth + 1) * (C.size + 1) ^ (C.depth + 1) :=
  budget_le_polynomial C.size C.depth

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler
