module

public import Extensions.UniformTC0.Model.IndexedCircuit

@[expose] public section

/-!
# Evaluation of topologically numbered threshold DAGs

The edge-order invariant makes the relational gate equations in
`IndexedCircuit.IsEvaluation` total and deterministic.  These lemmas construct
the valuation by well-founded recursion and prove its uniqueness.  No
well-formedness hypothesis is needed: it controls intended gate shapes, while
acyclicity alone controls evaluation.
-/

namespace RV.Extensions.UniformTC0.Model.IndexedCircuit

variable {n : Nat} (C : IndexedCircuit n)

theorem trueFanIn_congr_of_lt {u v : Fin C.gateCount → Bool}
    (gate : Fin C.gateCount)
    (h : ∀ child, child.val < gate.val → u child = v child) :
    C.trueFanIn u gate = C.trueFanIn v gate := by
  unfold trueFanIn
  apply Finset.sum_congr rfl
  intro child _
  cases hedge : C.edge gate child with
  | false => simp [hedge]
  | true =>
      have hlt : child.val < gate.val := C.edge_lt hedge
      simp [hedge, h child hlt]

/-- The canonical valuation, recursively using only lower-numbered children. -/
noncomputable def evaluation (input : Fin n → Bool) :
    Fin C.gateCount → Bool :=
  WellFounded.fix
    (WellFounded.onFun Nat.lt_wfRel.wf
      (f := fun gate : Fin C.gateCount => gate.val))
    (fun gate recurse =>
      match C.kind gate with
      | .input index => input index
      | .const value => value
      | .neg =>
          decide (C.trueFanIn
            (fun child => if h : child.val < gate.val then recurse child h else false)
            gate = 0)
      | .threshold cutoff =>
          decide (cutoff ≤ C.trueFanIn
            (fun child => if h : child.val < gate.val then recurse child h else false)
            gate))

theorem trueFanIn_evaluation_eq (input : Fin n → Bool)
    (gate : Fin C.gateCount) :
    C.trueFanIn
      (fun child => if h : child.val < gate.val then C.evaluation input child else false)
      gate = C.trueFanIn (C.evaluation input) gate := by
  apply C.trueFanIn_congr_of_lt gate
  intro child hlt
  simp [hlt]

theorem evaluation_eq (input : Fin n → Bool) (gate : Fin C.gateCount) :
    C.evaluation input gate =
      match C.kind gate with
      | .input index => input index
      | .const value => value
      | .neg =>
          decide (C.trueFanIn
            (fun child => if h : child.val < gate.val then
              C.evaluation input child else false)
            gate = 0)
      | .threshold cutoff =>
          decide (cutoff ≤ C.trueFanIn
            (fun child => if h : child.val < gate.val then
              C.evaluation input child else false)
            gate) := by
  conv_lhs =>
    unfold evaluation
    rw [WellFounded.fix_eq]
  rfl

theorem evaluation_isEvaluation (input : Fin n → Bool) :
    C.IsEvaluation input (C.evaluation input) := by
  intro gate
  unfold GateEquation
  rw [C.evaluation_eq input gate]
  cases hk : C.kind gate with
  | input index => simp only [hk]
  | const value => simp only [hk]
  | neg =>
      simp only [hk]
      rw [C.trueFanIn_evaluation_eq input gate]
  | threshold cutoff =>
      simp only [hk]
      rw [C.trueFanIn_evaluation_eq input gate]

theorem eq_of_isEvaluation {input : Fin n → Bool}
    {u v : Fin C.gateCount → Bool}
    (hu : C.IsEvaluation input u) (hv : C.IsEvaluation input v) : u = v := by
  funext gate
  have h : ∀ k, ∀ gate : Fin C.gateCount,
      gate.val = k → u gate = v gate := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro j ih gate hgate
    have hfan : C.trueFanIn u gate = C.trueFanIn v gate := by
      apply C.trueFanIn_congr_of_lt gate
      intro child hlt
      exact ih child.val (by simpa [hgate] using hlt) child rfl
    have hu' := hu gate
    have hv' := hv gate
    unfold GateEquation at hu'
    unfold GateEquation at hv'
    rw [hfan] at hu'
    exact hu'.trans hv'.symm
  exact h gate.val gate rfl

theorem existsUnique_evaluation (input : Fin n → Bool) :
    ∃! valuation, C.IsEvaluation input valuation := by
  refine ⟨C.evaluation input, C.evaluation_isEvaluation input, ?_⟩
  intro valuation hvaluation
  exact (C.eq_of_isEvaluation (C.evaluation_isEvaluation input) hvaluation).symm

end RV.Extensions.UniformTC0.Model.IndexedCircuit
