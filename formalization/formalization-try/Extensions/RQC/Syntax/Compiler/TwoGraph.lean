module

public import Extensions.RQC.Syntax.Compiler.OneGraph

@[expose] public section

/-!
# Arithmetic leaves controlled by two uniquely defined roots

This compiler handles midpoint candidates. Both root graphs are lifted through
active-domain binders, and pure arithmetic QE eliminates the two graph
variables together for every arithmetic atom.
-/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section

open Arithmetic

variable {σ : Vocabulary}

/-- `(r+s)/2` under the two-graph binder convention: `none` is `s` and
`some none` is `r`. -/
def midpointTerm {U : Type} : Poly (Option (Option U)) :=
  .mul (.add (.var (some none)) (.var none)) (.const (1 / 2))

@[simp] theorem eval_midpointTerm {U : Type} (μ : U → ℝ) (r s : ℝ) :
    (midpointTerm : Poly (Option (Option U))).eval (extend (extend μ r) s) =
      (r + s) / 2 := by
  simp [midpointTerm, Poly.eval]
  ring

/-- Substitute a midpoint for the erased target under two graph binders. -/
def targetSubst2 {W U : Type} (C : Erasure W U)
    (x : W) : Poly (Option (Option U)) :=
  if hx : C.target.test x = true then midpointTerm
  else .var (some (some (C.project x (Bool.eq_false_of_not_eq_true hx))))

theorem eval_targetSubst2 {W U : Type} (C : Erasure W U)
    (μ : U → ℝ) (r s y : ℝ) (hy : y = (r + s) / 2) :
    (fun x => (targetSubst2 C x).eval (extend (extend μ r) s)) =
      C.sourceVal μ y := by
  funext x
  by_cases hx : C.target.test x = true
  · simp [targetSubst2, Erasure.sourceVal, hx, hy]
  · simp [targetSubst2, Erasure.sourceVal, Poly.eval, hx]

structure TwoGraphContext (σ : Vocabulary) (W U : Type) where
  erase : Erasure W U
  leftGraph : FOFormula σ (Option U)
  rightGraph : FOFormula σ (Option U)
  pureLeft : PureArithmetic leftGraph
  pureRight : PureArithmetic rightGraph

namespace TwoGraphContext

def lift {W U : Type} (C : TwoGraphContext σ W U) :
    TwoGraphContext σ (Option W) (Option U) where
  erase := C.erase.lift
  leftGraph := C.leftGraph.rename Arithmetic.rootLift
  rightGraph := C.rightGraph.rename Arithmetic.rootLift
  pureLeft := C.pureLeft.rename Arithmetic.rootLift
  pureRight := C.pureRight.rename Arithmetic.rootLift

end TwoGraphContext

def twoGraphLeaf (hQE : PureRealQEStatement σ) {W U : Type}
    (C : TwoGraphContext σ W U) (a : ArithAtom W) : FOFormula σ U :=
  Classical.choose (exists_qf_twoGraphAtom hQE C.leftGraph C.rightGraph
    C.pureLeft C.pureRight (a.substitute (targetSubst2 C.erase)))

theorem twoGraphLeaf_qf (hQE : PureRealQEStatement σ) {W U : Type}
    (C : TwoGraphContext σ W U) (a : ArithAtom W) :
    QuantifierFreeArithmetic (twoGraphLeaf hQE C a) :=
  (Classical.choose_spec (exists_qf_twoGraphAtom hQE C.leftGraph C.rightGraph
    C.pureLeft C.pureRight (a.substitute (targetSubst2 C.erase)))).1

theorem twoGraphLeaf_sat (hQE : PureRealQEStatement σ) {W U : Type}
    (C : TwoGraphContext σ W U) (a : ArithAtom W)
    (M : EventSequence σ) (μ : U → ℝ) (r s y : ℝ)
    (hrUnique : ∃! x, FOFormula.sat M 0 (extend μ x) C.leftGraph)
    (hsUnique : ∃! x, FOFormula.sat M 0 (extend μ x) C.rightGraph)
    (hr : FOFormula.sat M 0 (extend μ r) C.leftGraph)
    (hs : FOFormula.sat M 0 (extend μ s) C.rightGraph)
    (hy : y = (r + s) / 2) :
    a.eval (C.erase.sourceVal μ y) ↔
      FOFormula.sat M 0 μ (twoGraphLeaf hQE C a) := by
  have hsubst :
      (a.substitute (targetSubst2 C.erase)).eval (extend (extend μ r) s) ↔
        a.eval (C.erase.sourceVal μ y) := by
    rw [ArithAtom.eval_substitute, eval_targetSubst2 C.erase μ r s y hy]
  have hqf := (Classical.choose_spec (exists_qf_twoGraphAtom hQE
    C.leftGraph C.rightGraph C.pureLeft C.pureRight
    (a.substitute (targetSubst2 C.erase)))).2 M μ r s hrUnique hsUnique hr hs
  exact hsubst.symm.trans hqf.symm

def twoGraphKit (hQE : PureRealQEStatement σ) : ContextualKit σ where
  Context := TwoGraphContext σ
  erase := TwoGraphContext.erase
  atom := twoGraphLeaf hQE
  lift := TwoGraphContext.lift
  erase_lift := by intro W U C; rfl

def TwoGraphValidAt (M : EventSequence σ) {W U : Type}
    (C : TwoGraphContext σ W U) (μ : U → ℝ) (y : ℝ) : Prop :=
  ∃ r s, y = (r + s) / 2 ∧
    (∃! x, FOFormula.sat M 0 (extend μ x) C.leftGraph) ∧
    (∃! x, FOFormula.sat M 0 (extend μ x) C.rightGraph) ∧
    FOFormula.sat M 0 (extend μ r) C.leftGraph ∧
    FOFormula.sat M 0 (extend μ s) C.rightGraph

theorem twoGraphValidAt_lift (M : EventSequence σ) {W U : Type}
    (C : TwoGraphContext σ W U) (μ : U → ℝ) (y a : ℝ)
    (h : TwoGraphValidAt M C μ y) :
    TwoGraphValidAt M C.lift (extend μ a) y := by
  obtain ⟨r, s, hy, hrUnique, hsUnique, hr, hs⟩ := h
  refine ⟨r, s, hy, ?_, ?_, ?_, ?_⟩
  · exact (Arithmetic.existsUnique_sat_rootLift M 0 C.leftGraph μ a).mpr hrUnique
  · exact (Arithmetic.existsUnique_sat_rootLift M 0 C.rightGraph μ a).mpr hsUnique
  · exact (Arithmetic.sat_rootLift M 0 C.leftGraph μ a r).mpr hr
  · exact (Arithmetic.sat_rootLift M 0 C.rightGraph μ a s).mpr hs

def compileTwoGraph (hQE : PureRealQEStatement σ) {W U : Type}
    (C : TwoGraphContext σ W U) (φ : FOFormula σ W) : FOFormula σ U :=
  ContextualKit.compile (twoGraphKit hQE) C φ

theorem compileTwoGraph_onlyAdom (hQE : PureRealQEStatement σ)
    {W U : Type} (C : TwoGraphContext σ W U) {φ : FOFormula σ W}
    (hφ : OnlyAdom φ) (hdb : Syntax.NoTargetDBWith C.erase.target φ) :
    OnlyAdom (compileTwoGraph hQE C φ) := by
  apply ContextualKit.compile_onlyAdom (twoGraphKit hQE)
    (fun C a => (twoGraphLeaf_qf hQE C a).onlyAdom) C hφ hdb

theorem compileTwoGraph_sat (hQE : PureRealQEStatement σ)
    {W U : Type} (C : TwoGraphContext σ W U) {φ : FOFormula σ W}
    (hφ : OnlyAdom φ) (hdb : Syntax.NoTargetDBWith C.erase.target φ)
    (M : EventSequence σ) (μ : U → ℝ) (y : ℝ)
    (hvalid : TwoGraphValidAt M C μ y) :
    FOFormula.sat M 0 μ (compileTwoGraph hQE C φ) ↔
      FOFormula.sat M 0 (C.erase.sourceVal μ y) φ := by
  apply ContextualKit.compile_sat (twoGraphKit hQE)
    (fun C μ => TwoGraphValidAt M C μ y) M 0 y
  · intro W' U' C' a μ' hv
    obtain ⟨r, s, hy, hrUnique, hsUnique, hr, hs⟩ := hv
    exact twoGraphLeaf_sat hQE C' a M μ' r s y hrUnique hsUnique hr hs hy
  · intro W' U' C' μ' hv a _ha
    exact twoGraphValidAt_lift M C' μ' y a hv
  · exact hφ
  · exact hdb
  · exact hvalid

end

end RV.Extensions.RQC.Syntax.Compiler
