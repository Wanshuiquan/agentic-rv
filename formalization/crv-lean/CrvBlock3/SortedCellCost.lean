module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.RankMerge
public import CrvBlock3.SortedCells

@[expose] public section

namespace CRV

/-! Sparse sample lanes and a balanced Boolean reduction. A run of equal
roots contributes only its first root and the gap to the next distinct root. -/

private abbrev SampleLane := Option ℚ × Option ℚ

private def sampleLane : Option ℚ → Option ℚ → SampleLane
  | none, none => (some 0, none)
  | none, some right => (some (right - 1), some right)
  | some left, none => (some (left + 1), none)
  | some left, some right =>
      if left = right then (none, none) else (some ((left + right) / 2), some right)

private def lanePoints (lane : SampleLane) : List ℚ := lane.1.toList ++ lane.2.toList

private def sampleLanes (previous : Option ℚ) : List ℚ → List SampleLane
  | [] => [sampleLane previous none]
  | point :: rest => sampleLane previous (some point) :: sampleLanes (some point) rest

private def indexedSampleLane (roots : Array ℚ) (i : Nat) : SampleLane :=
  sampleLane (if i = 0 then none else roots[i - 1]?) roots[i]?

private theorem indexedSampleLane_list (previous : Option ℚ) (roots : List ℚ) :
    ((List.range (roots.length + 1)).map fun i =>
      sampleLane (if i = 0 then previous else roots[i - 1]?) roots[i]?) =
      sampleLanes previous roots := by
  induction roots generalizing previous with
  | nil => simp [sampleLanes]
  | cons point rest ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.getElem?_cons_zero, ↓reduceIte, sampleLanes]
    congr 1
    rw [← ih (some point)]
    apply List.map_congr_left
    intro i _
    cases i <;> simp

private theorem indexedSampleLane_array (roots : Array ℚ) :
    ((List.range' 0 (roots.size + 1)).map (indexedSampleLane roots)) =
      sampleLanes none roots.toList := by
  rw [List.range'_eq_map_range]
  simp only [Nat.zero_add, List.map_id']
  change ((List.range (roots.size + 1)).map fun i =>
    sampleLane (if i = 0 then none else roots[i - 1]?) roots[i]?) = _
  simpa only [Array.length_toList, Array.getElem?_toList] using
    indexedSampleLane_list none roots.toList

private theorem sampleLanes_tail (a : ℚ) (rs : List ℚ) :
    (sampleLanes (some a) rs).flatMap lanePoints = sampleTailK a (dedupAfter a rs) := by
  induction rs generalizing a with
  | nil => simp [sampleLanes, sampleLane, lanePoints, sampleTailK, dedupAfter]
  | cons b rs ih =>
      by_cases h : a = b
      · subst b
        simp [sampleLanes, sampleLane, lanePoints, dedupAfter, ih]
      · simp [sampleLanes, sampleLane, lanePoints, sampleTailK, dedupAfter, h, ih]

private theorem sampleLanes_points (rs : List ℚ) :
    (sampleLanes none rs).flatMap lanePoints = samplePointsK (dedupSorted rs) := by
  cases rs <;> simp [sampleLanes, sampleLane, lanePoints, samplePointsK, dedupSorted, sampleLanes_tail]

private def reduceLanes (leaf : Nat → Bool × Cost) (start : Nat) :
    (count : Nat) → Bool × Cost
  | 0 => (false, Cost.zero)
  | 1 => leaf start
  | n + 2 =>
    let count := n + 2
    let left := count / 2
    let a := reduceLanes leaf start left
    let b := reduceLanes leaf (start + left) (count - left)
    (a.1 || b.1, (a.2.par b.2).seq Cost.step)
termination_by count => count
decreasing_by all_goals omega

private theorem reduceLanes_spec (leaf : Nat → Bool × Cost) (span : Nat)
    (hleaf : ∀ i, (leaf i).2.span ≤ span) (start count : Nat) :
    (reduceLanes leaf start count).1 = (List.range' start count).any (fun i => (leaf i).1) ∧
    (reduceLanes leaf start count).2.work ≤
      ((List.range' start count).map (fun i => (leaf i).2.work)).sum + (count - 1) ∧
    (reduceLanes leaf start count).2.span ≤ span + Nat.clog 2 count := by
  induction count using Nat.strong_induction_on generalizing start with
  | ind count ih =>
    match count with
    | 0 => simp [reduceLanes]
    | 1 => simp [reduceLanes, hleaf]
    | n + 2 =>
      let left := (n + 2) / 2
      let right := n + 2 - left
      have hl : left < n + 2 := by dsimp [left]; omega
      have hr : right < n + 2 := by dsimp [right, left]; omega
      have hsum : left + right = n + 2 := by dsimp [right, left]; omega
      have splitRange : List.range' start (n + 2) =
          List.range' start left ++ List.range' (start + left) right := by
        rw [List.range'_append_1, hsum]
      obtain ⟨v₁, w₁, s₁⟩ := ih left hl start
      obtain ⟨v₂, w₂, s₂⟩ := ih right hr (start + left)
      rw [reduceLanes, splitRange]
      change ((reduceLanes leaf start left).1 || (reduceLanes leaf (start + left) right).1) = _ ∧
        (((reduceLanes leaf start left).2.par (reduceLanes leaf (start + left) right).2).seq
          Cost.step).work ≤ _ ∧ _
      simp only [List.any_append, v₁, v₂, List.map_append, List.sum_append, Cost.seq_work,
        Cost.par_work, Cost.step_work, Cost.seq_span, Cost.par_span, Cost.step_span, true_and]
      constructor
      · have : 0 < left ∧ 0 < right := by dsimp [left, right]; omega
        omega
      · have hl' : left ≤ (n + 2 + 2 - 1) / 2 := by dsimp [left]; omega
        have hr' : right ≤ (n + 2 + 2 - 1) / 2 := by dsimp [right, left]; omega
        have hs₁ := Nat.clog_mono_right 2 hl'
        have hs₂ := Nat.clog_mono_right 2 hr'
        have hb := max_le (by omega : (reduceLanes leaf start left).2.span ≤
          span + Nat.clog 2 ((n + 2 + 2 - 1) / 2))
          (by omega : (reduceLanes leaf (start + left) right).2.span ≤
            span + Nat.clog 2 ((n + 2 + 2 - 1) / 2))
        change max (reduceLanes leaf start left).2.span
          (reduceLanes leaf (start + left) right).2.span + 1 ≤ span + Nat.clog 2 (n + 2)
        rw [Nat.clog_of_one_lt (b := 2) (by decide) (by omega : 1 < n + 2)]
        omega

namespace BoolLRA

/-- Matrix size and depth count atom, guard, and Boolean operator nodes. -/
def nodeCount : BoolLRA K V → Nat
  | .atom _ | .guard _ => 1
  | .neg p => p.nodeCount + 1
  | .conj p q | .disj p q => p.nodeCount + q.nodeCount + 1

def depth : BoolLRA K V → Nat
  | .atom _ | .guard _ => 1
  | .neg p => p.depth + 1
  | .conj p q | .disj p q => max p.depth q.depth + 1

end BoolLRA

private def evalMatrixCost (z : ℚ) : BoolLRA ℚ V → Bool × Cost
  | .atom a => (decide (a.op.eval (a.A * z) a.B), Cost.step 2 2)
  | .guard b => (b, Cost.step)
  | .neg p => let a := evalMatrixCost z p; (!a.1, a.2.seq Cost.step)
  | .conj p q =>
      let a := evalMatrixCost z p
      let b := evalMatrixCost z q
      (a.1 && b.1, (a.2.par b.2).seq Cost.step)
  | .disj p q =>
      let a := evalMatrixCost z p
      let b := evalMatrixCost z q
      (a.1 || b.1, (a.2.par b.2).seq Cost.step)

private theorem evalMatrixCost_spec (z : ℚ) (f : BoolLRA ℚ V) :
    (evalMatrixCost z f).1 = evalBoolLRAQ f z ∧
    (evalMatrixCost z f).2.work ≤ 2 * f.nodeCount ∧
    (evalMatrixCost z f).2.span ≤ 2 * f.depth := by
  induction f with
  | atom a => simp [evalMatrixCost, BoolLRA.evalBoolLRAQ, BoolLRA.nodeCount, BoolLRA.depth]
  | guard b => simp [evalMatrixCost, BoolLRA.evalBoolLRAQ, BoolLRA.nodeCount, BoolLRA.depth]
  | neg p ih =>
      obtain ⟨hb, hw, hs⟩ := ih
      simp [evalMatrixCost, BoolLRA.evalBoolLRAQ, BoolLRA.nodeCount, BoolLRA.depth, hb]
      omega
  | conj p q ihp ihq | disj p q ihp ihq =>
      obtain ⟨hb, hw, hs⟩ := ihp
      obtain ⟨hb', hw', hs'⟩ := ihq
      simp [evalMatrixCost, BoolLRA.evalBoolLRAQ, BoolLRA.nodeCount, BoolLRA.depth, hb, hb']
      omega

private def evalOptional (f : BoolLRA ℚ V) : Option ℚ → Bool × Cost
  | none => (false, Cost.zero)
  | some z => evalMatrixCost z f

private def evalLane (f : BoolLRA ℚ V) (lane : SampleLane) : Bool × Cost :=
  let a := evalOptional f lane.1
  let b := evalOptional f lane.2
  (a.1 || b.1, (Cost.step 8 8).seq ((a.2.par b.2).seq Cost.step))

private theorem evalOptional_spec (f : BoolLRA ℚ V) (z : Option ℚ) :
    (evalOptional f z).1 = z.toList.any (evalBoolLRAQ f) ∧
    (evalOptional f z).2.work ≤ 2 * f.nodeCount * z.toList.length ∧
    (evalOptional f z).2.span ≤ 2 * f.depth := by
  cases z with
  | none => simp [evalOptional]
  | some z => simpa [evalOptional] using evalMatrixCost_spec z f

private theorem evalLane_spec (f : BoolLRA ℚ V) (lane : SampleLane) :
    (evalLane f lane).1 = (lanePoints lane).any (evalBoolLRAQ f) ∧
    (evalLane f lane).2.work ≤ 9 + 2 * f.nodeCount * (lanePoints lane).length ∧
    (evalLane f lane).2.span ≤ 9 + 2 * f.depth := by
  obtain ⟨ha, wa, sa⟩ := evalOptional_spec f lane.1
  obtain ⟨hb, wb, sb⟩ := evalOptional_spec f lane.2
  simp [evalLane, lanePoints, ha, hb, Nat.mul_add]
  omega

private theorem lanes_work (f : BoolLRA ℚ V) (lanes : List SampleLane) :
    (lanes.map (fun lane => (evalLane f lane).2.work)).sum ≤
      9 * lanes.length + 2 * f.nodeCount * (lanes.flatMap lanePoints).length := by
  induction lanes with
  | nil => simp
  | cons lane lanes ih =>
      have h := (evalLane_spec f lane).2.1
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
        List.length_append, Nat.mul_add, Nat.mul_one]
      omega

private theorem lanes_any (f : BoolLRA ℚ V) (lanes : List SampleLane) :
    lanes.any (fun lane => (evalLane f lane).1) =
      (lanes.flatMap lanePoints).any (evalBoolLRAQ f) := by
  induction lanes with
  | nil => rfl
  | cons lane lanes ih => simp [ih, (evalLane_spec f lane).1]

/-- At an instantiated matrix's circuit boundary the rational roots are already
available as an indexed vector, with one entry per nonzero boundary occurrence. -/
structure SortedCellCircuit (V : Type) where
  matrix : BoolLRA ℚ V
  boundaries : Array ℚ
  boundaries_eq : boundaries.toList = matrix.rootsOf

def SortedCellCircuit.ofMatrix (f : BoolLRA ℚ V) : SortedCellCircuit V :=
  ⟨f, f.rootsOf.toArray, by simp⟩

/-- Sort the boundary ports, evaluate only the distinct-root and gap samples,
and reduce their truth values in parallel. Costs count rational operations and
array accesses as unit operations. -/
@[no_expose] def sortedCellEvalWithCost (input : SortedCellCircuit V) : Bool × Cost :=
  let sorted := parallelRootSort input.boundaries
  let leaf := fun i => evalLane input.matrix (indexedSampleLane sorted.1 i)
  let result := reduceLanes leaf 0 (sorted.1.size + 1)
  (result.1, sorted.2.seq result.2)

private theorem sortedCell_kernel (f : BoolLRA ℚ V) (roots : Array ℚ) :
    let m := roots.size
    let s := (sortDedup roots.toList).length
    let sorted := (parallelRootSort roots).1
    let result := reduceLanes (fun i => evalLane f (indexedSampleLane sorted i)) 0 (sorted.size + 1)
    result.1 = (samplePointsQ roots.toList).any (evalBoolLRAQ f) ∧
    result.2.work ≤ 10 * (m + 1) + 2 * f.nodeCount * (2 * s + 1) ∧
    result.2.span ≤ 9 + 2 * f.depth + Nat.clog 2 (m + 1) := by
  dsimp only
  let sorted := (parallelRootSort roots).1
  let leaf := fun i => evalLane f (indexedSampleLane sorted i)
  have sortedSpec : sorted.toList = roots.toList.mergeSort (fun a b => decide (a ≤ b)) :=
    parallelRootSort_fst roots
  have sortedSize : sorted.size = roots.size := by
    simpa using congrArg List.length sortedSpec
  have points : (sampleLanes none sorted.toList).flatMap lanePoints = samplePointsQ roots.toList := by
    rw [sampleLanes_points, sortedSpec]
    rfl
  have lanesLength : (sampleLanes none sorted.toList).length = sorted.size + 1 := by
    rw [← indexedSampleLane_array]
    simp
  obtain ⟨b, w, s⟩ := reduceLanes_spec leaf (9 + 2 * f.depth)
    (fun i => (evalLane_spec f (indexedSampleLane sorted i)).2.2) 0 (sorted.size + 1)
  change (reduceLanes leaf 0 (sorted.size + 1)).1 = _ ∧
    (reduceLanes leaf 0 (sorted.size + 1)).2.work ≤ _ ∧
    (reduceLanes leaf 0 (sorted.size + 1)).2.span ≤ _
  refine ⟨?_, ?_, s.trans (by rw [sortedSize])⟩
  · rw [b, ← points, ← lanes_any, ← indexedSampleLane_array, List.any_map]
    rfl
  · have total := lanes_work f (sampleLanes none sorted.toList)
    rw [points, lanesLength, samplePointsQ_length] at total
    change (reduceLanes leaf 0 (sorted.size + 1)).2.work ≤ _
    have hw : ((List.range' 0 (sorted.size + 1)).map fun i => (leaf i).2.work).sum ≤
        9 * (sorted.size + 1) + 2 * f.nodeCount * (2 * (sortDedup roots.toList).length + 1) := by
      rw [← indexedSampleLane_array, List.map_map] at total
      exact total
    rw [← sortedSize]
    omega

theorem sortedCellEvalWithCost_fst (input : SortedCellCircuit V) :
    (sortedCellEvalWithCost input).1 =
      (samplePointsQ input.matrix.rootsOf).any (evalBoolLRAQ input.matrix) := by
  simpa only [sortedCellEvalWithCost, input.boundaries_eq] using
    (sortedCell_kernel input.matrix input.boundaries).1

theorem sortedCell_cost_bound (input : SortedCellCircuit V) :
    let p := input.matrix.nodeCount
    let d := input.matrix.depth
    let m := input.boundaries.size
    let s := (sortDedup input.boundaries.toList).length
    let cost := (sortedCellEvalWithCost input).2
    s ≤ m ∧ ∃ c : Nat, c = 40 ∧
      cost.work ≤ c * (m * (Nat.clog 2 (m + 2) + 1)^2 + (2 * s + 1) * p + 1) ∧
      cost.span ≤ c * ((Nat.clog 2 (m + 2) + 1)^2 + d + Nat.clog 2 (s + 2) + 1) := by
  dsimp only
  refine ⟨by simpa using sortDedup_length_le input.boundaries.toList, 40, rfl, ?_, ?_⟩
  · obtain ⟨_, rfl, ws, _⟩ := parallelRootSort_cost input.boundaries
    have we := (sortedCell_kernel input.matrix input.boundaries).2.1
    let m := input.boundaries.size
    let l := Nat.clog 2 (m + 2) + 1
    have hl : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ (by dsimp [l]; omega)
    have hm : m ≤ m * l ^ 2 := by simpa using Nat.mul_le_mul_left m hl
    simp only [sortedCellEvalWithCost, Cost.seq_work]
    rw [Nat.mul_comm (2 * (sortDedup input.boundaries.toList).length + 1) input.matrix.nodeCount]
    change _ ≤ 40 * (m * l ^ 2 + _ + 1)
    change _ ≤ 20 * m * l ^ 2 at ws
    rw [Nat.mul_assoc] at ws we
    omega
  · obtain ⟨_, rfl, _, ss⟩ := parallelRootSort_cost input.boundaries
    have se := (sortedCell_kernel input.matrix input.boundaries).2.2
    let m := input.boundaries.size
    let l := Nat.clog 2 (m + 2) + 1
    have hc := Nat.clog_mono_right 2 (show m + 1 ≤ m + 2 by omega)
    have hl : l ≤ l ^ 2 := by
      rw [pow_two]
      have hn : 1 ≤ l := by dsimp [l]; omega
      simpa using Nat.mul_le_mul_left l hn
    simp only [sortedCellEvalWithCost, Cost.seq_span]
    change _ ≤ 40 * (l ^ 2 + _ + _ + 1)
    change _ ≤ 20 * l ^ 2 at ss
    have hm : Nat.clog 2 (input.boundaries.size + 1) ≤ l := hc.trans (Nat.le_succ _)
    omega

end CRV
