module

public import Extensions.RQC.Syntax.Compiler.Contextual
public import Extensions.RQC.Arithmetic.GraphLift

@[expose] public section

/-!
# Arithmetic leaves controlled by one uniquely defined root

The three one-root candidate shapes (the root itself and its two unit offsets)
share one contextual compiler. Pure arithmetic QE is applied separately to
each transformed arithmetic atom. Root graph uniqueness is threaded through
active-domain binders by `rootLift`.

DeepSeek Flash supplied the case-split proof structure for
`eval_targetSubst`; it was adapted locally and checked by Lean. The remaining
definitions and proofs in this module were developed locally.
-/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section

open Arithmetic

variable {σ : Vocabulary}

inductive OneRootMode where
  | root | below | above
  deriving DecidableEq

namespace OneRootMode

def value : OneRootMode → ℝ → ℝ
  | .root, r => r
  | .below, r => r - 1
  | .above, r => r + 1

def term {U : Type} : OneRootMode → Poly (Option U)
  | .root => .var none
  | .below => .sub (.var none) (.const 1)
  | .above => .add (.var none) (.const 1)

@[simp] theorem eval_term {U : Type} (mode : OneRootMode)
    (μ : U → ℝ) (r : ℝ) :
    (mode.term : Poly (Option U)).eval (extend μ r) = mode.value r := by
  cases mode <;> simp [term, value, Poly.eval]

end OneRootMode

/-- Replace the erased target by `q`, and every other source variable by its
projected output variable under the graph binder. -/
def targetSubst {W U : Type} (C : Erasure W U) (q : Poly (Option U))
    (x : W) : Poly (Option U) :=
  if hx : C.target.test x = true then q
  else .var (some (C.project x (Bool.eq_false_of_not_eq_true hx)))

theorem eval_targetSubst {W U : Type} (C : Erasure W U)
    (μ : U → ℝ) (r y : ℝ) (q : Poly (Option U))
    (hq : q.eval (extend μ r) = y) :
    (fun x => (targetSubst C q x).eval (extend μ r)) = C.sourceVal μ y := by
  funext x
  by_cases hx : C.target.test x = true
  · have htarget : targetSubst C q x = q := by
      simp [targetSubst, hx]
    have hsource : C.sourceVal μ y x = y := by
      simp [Erasure.sourceVal, hx]
    rw [htarget, hsource]
    exact hq
  · have htarget : targetSubst C q x =
        .var (some (C.project x (Bool.eq_false_of_not_eq_true hx))) := by
      simp [targetSubst, hx]
    have hsource : C.sourceVal μ y x =
        μ (C.project x (Bool.eq_false_of_not_eq_true hx)) := by
      simp [Erasure.sourceVal, hx]
    rw [htarget, hsource]
    rfl

structure OneGraphContext (σ : Vocabulary) (W U : Type) where
  erase : Erasure W U
  graph : FOFormula σ (Option U)
  pureGraph : PureArithmetic graph

namespace OneGraphContext

def lift {W U : Type} (C : OneGraphContext σ W U) :
    OneGraphContext σ (Option W) (Option U) where
  erase := C.erase.lift
  graph := C.graph.rename Arithmetic.rootLift
  pureGraph := C.pureGraph.rename Arithmetic.rootLift

end OneGraphContext

/-- The fixed QF formula selected by arithmetic QE for one transformed atom. -/
def oneGraphAtom (hQE : PureRealQEStatement σ) (mode : OneRootMode)
    {W U : Type} (C : OneGraphContext σ W U) (a : ArithAtom W) :
    FOFormula σ U :=
  Classical.choose (exists_qf_graph_atom hQE C.graph C.pureGraph
    (a.substitute (targetSubst C.erase mode.term)))

theorem oneGraphAtom_qf (hQE : PureRealQEStatement σ) (mode : OneRootMode)
    {W U : Type} (C : OneGraphContext σ W U) (a : ArithAtom W) :
    QuantifierFreeArithmetic (oneGraphAtom hQE mode C a) :=
  (Classical.choose_spec (exists_qf_graph_atom hQE C.graph C.pureGraph
    (a.substitute (targetSubst C.erase mode.term)))).1

theorem oneGraphAtom_sat (hQE : PureRealQEStatement σ) (mode : OneRootMode)
    {W U : Type} (C : OneGraphContext σ W U) (a : ArithAtom W)
    (M : EventSequence σ) (μ : U → ℝ) (u y : ℝ)
    (huUnique : ∃! x, FOFormula.sat M 0 (extend μ x) C.graph)
    (hu : FOFormula.sat M 0 (extend μ u) C.graph)
    (hy : y = mode.value u) :
    ArithAtom.eval (C.erase.sourceVal μ y) a ↔
      FOFormula.sat M 0 μ (oneGraphAtom hQE mode C a) := by
  have hsubst :
      (a.substitute (targetSubst C.erase mode.term)).eval (extend μ u) ↔
        a.eval (C.erase.sourceVal μ y) := by
    rw [ArithAtom.eval_substitute]
    have hterm : (mode.term : Poly (Option U)).eval (extend μ u) = y := by
      rw [OneRootMode.eval_term, hy]
    rw [eval_targetSubst C.erase μ u y mode.term hterm]
  have hqf := (Classical.choose_spec (exists_qf_graph_atom hQE C.graph C.pureGraph
    (a.substitute (targetSubst C.erase mode.term)))).2 M μ u huUnique hu
  exact hsubst.symm.trans hqf.symm

/-- Contextual compiler kit for a one-root candidate shape. -/
def oneGraphKit (hQE : PureRealQEStatement σ) (mode : OneRootMode) :
    ContextualKit σ where
  Context := OneGraphContext σ
  erase := OneGraphContext.erase
  atom := oneGraphAtom hQE mode
  lift := OneGraphContext.lift
  erase_lift := by intro W U C; rfl

/-- A model-specific validity predicate used by the structural correctness
proof. This is kept separate from `OneGraphValid`, whose default-model form is
not used by the final compiler. -/
def OneGraphValidAt (mode : OneRootMode) (M : EventSequence σ)
    {W U : Type} (C : OneGraphContext σ W U) (μ : U → ℝ) (y : ℝ) : Prop :=
  ∃ u, y = mode.value u ∧
    (∃! x, FOFormula.sat M 0 (extend μ x) C.graph) ∧
    FOFormula.sat M 0 (extend μ u) C.graph

theorem oneGraphValidAt_lift (mode : OneRootMode) (M : EventSequence σ)
    {W U : Type} (C : OneGraphContext σ W U) (μ : U → ℝ) (y a : ℝ)
    (h : OneGraphValidAt mode M C μ y) :
    OneGraphValidAt mode M C.lift (extend μ a) y := by
  obtain ⟨u, hy, huniq, hu⟩ := h
  refine ⟨u, hy, ?_, ?_⟩
  · exact (Arithmetic.existsUnique_sat_rootLift M 0 C.graph μ a).mpr huniq
  · exact (Arithmetic.sat_rootLift M 0 C.graph μ a u).mpr hu

/-- Compile a normalized formula for one fixed root graph and one candidate
shape. -/
def compileOneGraph (hQE : PureRealQEStatement σ) (mode : OneRootMode)
    {W U : Type} (C : OneGraphContext σ W U) (φ : FOFormula σ W) :
    FOFormula σ U :=
  ContextualKit.compile (oneGraphKit hQE mode) C φ

theorem compileOneGraph_onlyAdom (hQE : PureRealQEStatement σ)
    (mode : OneRootMode) {W U : Type} (C : OneGraphContext σ W U)
    {φ : FOFormula σ W} (hφ : OnlyAdom φ)
    (hdb : Syntax.NoTargetDBWith C.erase.target φ) :
    OnlyAdom (compileOneGraph hQE mode C φ) := by
  apply ContextualKit.compile_onlyAdom (oneGraphKit hQE mode)
    (fun C a => (oneGraphAtom_qf hQE mode C a).onlyAdom) C hφ hdb

theorem compileOneGraph_sat (hQE : PureRealQEStatement σ)
    (mode : OneRootMode) {W U : Type} (C : OneGraphContext σ W U)
    {φ : FOFormula σ W} (hφ : OnlyAdom φ)
    (hdb : Syntax.NoTargetDBWith C.erase.target φ)
    (M : EventSequence σ) (μ : U → ℝ) (y : ℝ)
    (hvalid : OneGraphValidAt mode M C μ y) :
    FOFormula.sat M 0 μ (compileOneGraph hQE mode C φ) ↔
      FOFormula.sat M 0 (C.erase.sourceVal μ y) φ := by
  apply ContextualKit.compile_sat (oneGraphKit hQE mode)
    (fun C μ => OneGraphValidAt mode M C μ y) M 0 y
  · intro W' U' C' a μ' hv
    obtain ⟨u, hy, huniq, hu⟩ := hv
    exact oneGraphAtom_sat hQE mode C' a M μ' u y huniq hu hy
  · intro W' U' C' μ' hv a _ha
    exact oneGraphValidAt_lift mode M C' μ' y a hv
  · exact hφ
  · exact hdb
  · exact hvalid

end

end RV.Extensions.RQC.Syntax.Compiler
