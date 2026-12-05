module

public import Extensions.UniformTC0.Model.Evaluation
public import Extensions.UniformTC0.Model.BinaryDirectConnection
public import Extensions.Route3.Circuits

@[expose] public section

/-!
# Unrolling indexed threshold DAGs

A constant-depth indexed DAG can be unfolded to the repository's existing
tree-shaped `ThresholdCircuit` model.  The fuel measures remaining path depth,
not the numeric gate identifier.  Sharing is lost, but at fixed depth the
resulting tree still has polynomial size.
-/

namespace RV.Extensions.UniformTC0.Model

open RV.Extensions.ThresholdCircuit

namespace IndexedCircuit

variable {n : Nat} (C : IndexedCircuit n)

/-- No path of `fuel + 1` edges starts at `gate`. -/
def NoPathLongerThan (fuel : Nat) (gate : Fin C.gateCount) : Prop :=
  ∀ endpoint, ¬ C.EdgePath (fuel + 1) gate endpoint

/-- Unfold a gate for a bounded remaining path depth.  Nonedges are padded by
false constants, so every threshold gate has the uniform arity `gateCount`. -/
def unroll (C : IndexedCircuit n) : Nat → Fin C.gateCount → ThresholdCircuit n
  | 0, gate =>
      match C.kind gate with
      | .input index => .input index
      | .const value => .const value
      | .neg => .const true
      | .threshold cutoff => .const (decide (cutoff = 0))
  | fuel + 1, gate =>
      let children : Fin C.gateCount → ThresholdCircuit n := fun child =>
        if C.edge gate child then C.unroll fuel child else .const false
      match C.kind gate with
      | .input index => .input index
      | .const value => .const value
      | .neg => .neg (orMany children)
      | .threshold cutoff => .threshold C.gateCount cutoff children

theorem noEdge_of_noPathLongerThan_zero {gate child : Fin C.gateCount}
    (h : C.NoPathLongerThan 0 gate) : C.edge gate child = false := by
  cases hedge : C.edge gate child with
  | false => rfl
  | true =>
      exfalso
      exact h child (by
        simpa using EdgePath.cons (C := C) hedge (EdgePath.nil (C := C) child))

theorem noPathLongerThan_child {fuel : Nat}
    {gate child : Fin C.gateCount}
    (h : C.NoPathLongerThan (fuel + 1) gate)
    (hedge : C.edge gate child = true) :
    C.NoPathLongerThan fuel child := by
  intro endpoint path
  exact h endpoint (by
    simpa [Nat.add_assoc] using EdgePath.cons (C := C) hedge path)

theorem noPathLongerThan_of_depthAtMost {depth : Nat}
    (h : C.DepthAtMost depth) (gate : Fin C.gateCount) :
    C.NoPathLongerThan depth gate := h gate

/-- A canonical evaluation characterizes the relational acceptance predicate. -/
theorem accepts_iff_evaluation_output (input : Fin n → Bool) :
    C.Accepts input ↔ C.evaluation input C.output = true := by
  constructor
  · rintro ⟨valuation, hvaluation, hout⟩
    have heq := C.eq_of_isEvaluation hvaluation (C.evaluation_isEvaluation input)
    simpa [← heq] using hout
  · intro hout
    exact ⟨C.evaluation input, C.evaluation_isEvaluation input, hout⟩

/-- Unrolling through every possible outgoing path preserves the canonical
indexed-circuit evaluation. -/
theorem eval_unroll (input : Fin n → Bool) {fuel : Nat}
    {gate : Fin C.gateCount} (h : C.NoPathLongerThan fuel gate) :
    (C.unroll fuel gate).eval input = C.evaluation input gate := by
  induction fuel generalizing gate with
  | zero =>
      have hedge : ∀ child, C.edge gate child = false := fun child =>
        C.noEdge_of_noPathLongerThan_zero h
      have hfan : C.trueFanIn (C.evaluation input) gate = 0 := by
        unfold trueFanIn
        apply Finset.sum_eq_zero
        intro child _
        simp [hedge child]
      rw [C.evaluation_eq input gate]
      cases hk : C.kind gate with
      | input index => simp only [unroll, hk, ThresholdCircuit.eval]
      | const value => simp only [unroll, hk, ThresholdCircuit.eval]
      | neg =>
          simp only [unroll, hk, ThresholdCircuit.eval]
          rw [C.trueFanIn_evaluation_eq input gate, hfan]
          simp
      | threshold cutoff =>
          simp only [unroll, hk, ThresholdCircuit.eval]
          rw [C.trueFanIn_evaluation_eq input gate, hfan]
          simp
  | succ fuel ih =>
      let children : Fin C.gateCount → ThresholdCircuit n := fun child =>
        if C.edge gate child then C.unroll fuel child else .const false
      have hchild : ∀ child, (children child).eval input =
          (if C.edge gate child then C.evaluation input child else false) := by
        intro child
        unfold children
        split <;> rename_i hedge
        · rw [ih (C.noPathLongerThan_child h hedge)]
        · simp [ThresholdCircuit.eval]
      have hsum : (∑ child : Fin C.gateCount,
          if (children child).eval input then 1 else 0) =
          C.trueFanIn (C.evaluation input) gate := by
        unfold trueFanIn
        apply Finset.sum_congr rfl
        intro child _
        rw [hchild child]
        cases C.edge gate child <;> rfl
      rw [C.evaluation_eq input gate]
      cases hk : C.kind gate with
      | input index => simp only [unroll, hk, ThresholdCircuit.eval]
      | const value => simp only [unroll, hk, ThresholdCircuit.eval]
      | neg =>
          simp only [unroll, hk, ThresholdCircuit.eval, orMany]
          rw [hsum, C.trueFanIn_evaluation_eq input gate]
          cases C.trueFanIn (C.evaluation input) gate <;> simp
      | threshold cutoff =>
          simp only [unroll, hk, ThresholdCircuit.eval]
          rw [hsum, C.trueFanIn_evaluation_eq input gate]

/-- Coarse depth bound for the unfolded tree. -/
theorem depth_unroll_le (fuel : Nat) (gate : Fin C.gateCount) :
    (C.unroll fuel gate).depth ≤ 2 * fuel := by
  induction fuel generalizing gate with
  | zero =>
      cases hk : C.kind gate <;> simp [unroll, hk, ThresholdCircuit.depth]
  | succ fuel ih =>
      cases hk : C.kind gate with
      | input index => simp [unroll, hk, ThresholdCircuit.depth]
      | const value => simp [unroll, hk, ThresholdCircuit.depth]
      | neg =>
          simp only [unroll, hk, depth_orMany, ThresholdCircuit.depth]
          have hsup : Finset.univ.sup (fun child =>
              (if C.edge gate child then C.unroll fuel child
                else .const false).depth) ≤ 2 * fuel := by
            apply Finset.sup_le
            intro child _
            split
            · exact ih child
            · simp [ThresholdCircuit.depth]
          omega
      | threshold cutoff =>
          simp only [unroll, hk, ThresholdCircuit.depth]
          have hsup : Finset.univ.sup (fun child =>
              (if C.edge gate child then C.unroll fuel child
                else .const false).depth) ≤ 2 * fuel := by
            apply Finset.sup_le
            intro child _
            split
            · exact ih child
            · simp [ThresholdCircuit.depth]
          omega

/-- Polynomial-at-fixed-depth size bound for the unfolded tree. -/
theorem size_unroll_le (fuel : Nat) (gate : Fin C.gateCount) :
    (C.unroll fuel gate).size ≤ (C.gateCount + 2) ^ (fuel + 1) := by
  induction fuel generalizing gate with
  | zero =>
      cases hk : C.kind gate <;> simp [unroll, hk, ThresholdCircuit.size]
  | succ fuel ih =>
      have hone : 1 ≤ (C.gateCount + 2) ^ (fuel + 1) :=
        Nat.one_le_pow _ _ (by omega)
      have hchild : ∀ child, (if C.edge gate child then C.unroll fuel child
          else .const false).size ≤ (C.gateCount + 2) ^ (fuel + 1) := by
        intro child
        split
        · exact ih child
        · simpa [ThresholdCircuit.size] using hone
      have hsum : (∑ child : Fin C.gateCount,
          (if C.edge gate child then C.unroll fuel child
            else .const false).size) ≤
          C.gateCount * (C.gateCount + 2) ^ (fuel + 1) := by
        calc
          _ ≤ ∑ _child : Fin C.gateCount,
              (C.gateCount + 2) ^ (fuel + 1) := by
                gcongr with child
                exact hchild child
          _ = _ := by simp
      cases hk : C.kind gate with
      | input index =>
          simp only [unroll, hk, ThresholdCircuit.size]
          exact Nat.one_le_pow _ _ (by omega)
      | const value =>
          simp only [unroll, hk, ThresholdCircuit.size]
          exact Nat.one_le_pow _ _ (by omega)
      | neg =>
          simp only [unroll, hk, ThresholdCircuit.size, size_orMany]
          rw [pow_succ]
          nlinarith
      | threshold cutoff =>
          simp only [unroll, hk, ThresholdCircuit.size]
          rw [pow_succ]
          nlinarith

end IndexedCircuit

/-- Forgetting the timed direct-connection machine and unfolding the bounded
depth DAG gives a family in the repository's existing nonuniform tree-circuit
model. -/
theorem InBinaryDirectConnectionUniformTC0.toNonuniform
    {L : List Bool → Prop} (h : InBinaryDirectConnectionUniformTC0 L) :
    RV.Extensions.InNonuniformTC0 L := by
  rcases h with ⟨family, _huniform, depth, exponent, coefficient,
    hcoefficient, _hwellFormed, hdepth, hgateCount, hcorrect⟩
  refine ⟨2 * depth, exponent * (depth + 1),
    (coefficient + 2) ^ (depth + 1), by positivity, ?_⟩
  intro n
  let C := family n
  let tree := C.unroll depth C.output
  refine ⟨tree, ?_, ?_, ?_⟩
  · exact C.depth_unroll_le depth C.output
  · have hp : 1 ≤ (n + 1) ^ exponent :=
      Nat.one_le_pow _ _ (by omega)
    have hbase : C.gateCount + 2 ≤
        (coefficient + 2) * (n + 1) ^ exponent := by
      dsimp [C]
      have hg := hgateCount n
      nlinarith
    calc
      tree.size ≤ (C.gateCount + 2) ^ (depth + 1) :=
        C.size_unroll_le depth C.output
      _ ≤ ((coefficient + 2) * (n + 1) ^ exponent) ^ (depth + 1) :=
        Nat.pow_le_pow_left hbase _
      _ = (coefficient + 2) ^ (depth + 1) *
          (n + 1) ^ (exponent * (depth + 1)) := by
        rw [mul_pow, ← pow_mul]
  · intro input
    have hpaths := C.noPathLongerThan_of_depthAtMost (hdepth n) C.output
    rw [show tree.eval input = C.evaluation input C.output from
      C.eval_unroll input hpaths]
    rw [← C.accepts_iff_evaluation_output input]
    exact hcorrect n input

end RV.Extensions.UniformTC0.Model
