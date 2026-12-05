module

public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

variable {n : Nat}


theorem evaluation_padBlock (C : IndexedCircuit n) (m : Nat)
    (hm : C.gateCount ≤ m) (input : Fin n → Bool) :
    (GateBlock.ofCircuit (pad C m hm)).toCircuit.evaluation input
      (GateBlock.ofCircuit (pad C m hm)).output = C.evaluation input C.output := by
  exact pad_evaluation C m hm input C.output

/-- The fixed power-of-two padding preserves the exact tree output bit. -/
theorem evaluation_compileWith (s : Nat) (C : ThresholdCircuit n)
    (hs : C.size ≤ s) (input : Fin n → Bool) :
    (compileWith s C hs).toCircuit.evaluation input (compileWith s C hs).output =
      C.eval input := by
  induction C with
  | input i =>
      rw [compileWith.eq_1]
      simpa only [ThresholdCircuit.depth] using
        (evaluation_padBlock
          (TreeCompiler.compile (.input i)).toCircuit (budget s 0) _ input).trans
            (TreeCompiler.evaluation_compile (.input i) input)
  | const b =>
      rw [compileWith.eq_2]
      simpa only [ThresholdCircuit.depth] using
        (evaluation_padBlock
          (TreeCompiler.compile (.const b)).toCircuit (budget s 0) _ input).trans
            (TreeCompiler.evaluation_compile (.const b) input)
  | neg C ih =>
      rw [compileWith.eq_3]
      rw [evaluation_padBlock, GateBlock.evaluation_neg, ih]
      rfl
  | threshold arity cutoff child ih =>
      rw [compileWith.eq_4]
      rw [evaluation_padBlock]
      let d := Finset.univ.sup (fun i : Fin arity => (child i).depth)
      let slot := budget s d
      let blocks : Fin arity → GateBlock n slot := fun i =>
        GateBlock.ofCircuit (pad (compileWith s (child i) (by
          exact (child_size_le child i).trans hs)).toCircuit slot (by
            apply budget_mono_depth
            exact Finset.le_sup (s := Finset.univ)
              (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i)))
      change (GateBlock.parallelThreshold arity (budget_pos s d) blocks
        (TreeCompiler.effectiveCutoff arity cutoff)).toCircuit.evaluation input
          (GateBlock.root arity slot) = _
      rw [GateBlock.evaluation_root]
      have hblock : ∀ i,
          (blocks i).toCircuit.evaluation input (blocks i).output =
            (child i).eval input := by
        intro i
        simp only [blocks]
        rw [evaluation_padBlock]
        exact ih i _
      rw [show (∑ i, if (blocks i).toCircuit.evaluation input (blocks i).output
            then 1 else 0) = ∑ i, if (child i).eval input then 1 else 0 by
        apply Finset.sum_congr rfl
        intro i _
        rw [hblock i]]
      simp only [ThresholdCircuit.eval]
      exact Bool.decide_congr
        (TreeCompiler.effectiveCutoff_le_sum_iff (fun i => (child i).eval input))

/-- Exact acceptance preservation. -/
theorem accepts_compileWith (s : Nat) (C : ThresholdCircuit n)
    (hs : C.size ≤ s) (input : Fin n → Bool) :
    (compileWith s C hs).toCircuit.Accepts input ↔ C.eval input = true := by
  rw [(compileWith s C hs).toCircuit.accepts_iff_evaluation_output,
    evaluation_compileWith]

@[simp] theorem accepts_compile (C : ThresholdCircuit n) (input : Fin n → Bool) :
    (compile C).toCircuit.Accepts input ↔ C.eval input = true :=
  accepts_compileWith C.size C le_rfl input

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler
