module

public import Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler
public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompilerCorrect

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

variable {n : Nat}

/-- Fixed allowances preserve the exact source-tree output. -/
theorem evaluation_compileAt (radix s : Nat) (hr : s + 1 ≤ radix)
    (depth : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s)
    (hd : C.depth ≤ depth) (input : Fin n → Bool) :
    (compileAt radix s hr depth C hs hd).toCircuit.evaluation input
      (compileAt radix s hr depth C hs hd).output = C.eval input := by
  induction depth generalizing C with
  | zero =>
      cases C with
      | input i =>
          rw [compileAt.eq_1]
          exact (DyadicTreeCompiler.evaluation_padBlock
            (TreeCompiler.compile (.input i)).toCircuit (budget radix 0) _ input).trans
              (TreeCompiler.evaluation_compile (.input i) input)
      | const b =>
          rw [compileAt.eq_2]
          exact (DyadicTreeCompiler.evaluation_padBlock
            (TreeCompiler.compile (.const b)).toCircuit (budget radix 0) _ input).trans
              (TreeCompiler.evaluation_compile (.const b) input)
      | neg C => simp [ThresholdCircuit.depth] at hd
      | threshold arity cutoff child => simp [ThresholdCircuit.depth] at hd
  | succ d ih =>
      cases C with
      | input i =>
          rw [compileAt.eq_5]
          exact (DyadicTreeCompiler.evaluation_padBlock
            (TreeCompiler.compile (.input i)).toCircuit (budget radix (d+1)) _ input).trans
              (TreeCompiler.evaluation_compile (.input i) input)
      | const b =>
          rw [compileAt.eq_6]
          exact (DyadicTreeCompiler.evaluation_padBlock
            (TreeCompiler.compile (.const b)).toCircuit (budget radix (d+1)) _ input).trans
              (TreeCompiler.evaluation_compile (.const b) input)
      | neg C =>
          rw [compileAt.eq_7]
          rw [DyadicTreeCompiler.evaluation_padBlock, GateBlock.evaluation_neg]
          rw [ih]
          rfl
      | threshold arity cutoff child =>
          rw [compileAt.eq_8]
          rw [DyadicTreeCompiler.evaluation_padBlock]
          let slot := budget radix d
          let blocks : Fin arity → GateBlock n slot := fun i =>
            compileAt radix s hr d (child i) ((child_size_le child i).trans hs)
              (child_depth_le child hd i)
          change (GateBlock.parallelThreshold arity (budget_pos (by omega : 0 < radix) d)
            blocks (TreeCompiler.effectiveCutoff arity cutoff)).toCircuit.evaluation input
              (GateBlock.root arity slot) = _
          rw [GateBlock.evaluation_root]
          have hblock : ∀ i,
              (blocks i).toCircuit.evaluation input (blocks i).output =
                (child i).eval input := by
            intro i
            exact ih (child i) ((child_size_le child i).trans hs)
              (child_depth_le child hd i)
          rw [show (∑ i, if (blocks i).toCircuit.evaluation input (blocks i).output
                then 1 else 0) = ∑ i, if (child i).eval input then 1 else 0 by
            apply Finset.sum_congr rfl
            intro i _
            rw [hblock i]]
          simp only [ThresholdCircuit.eval]
          exact Bool.decide_congr
            (TreeCompiler.effectiveCutoff_le_sum_iff (fun i => (child i).eval input))

/-- Exact acceptance preservation for the externally budgeted layout. -/
theorem accepts_compileAt (radix s depth : Nat) (hr : s + 1 ≤ radix)
    (C : ThresholdCircuit n) (hs : C.size ≤ s) (hd : C.depth ≤ depth)
    (input : Fin n → Bool) :
    (compileAt radix s hr depth C hs hd).toCircuit.Accepts input ↔
      C.eval input = true := by
  rw [(compileAt radix s hr depth C hs hd).toCircuit.accepts_iff_evaluation_output,
    evaluation_compileAt]

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler
