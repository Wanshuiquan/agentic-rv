module

public import CrvBase
public import CrvBlock2.HellyRQC

@[expose] public section

namespace CRV

/-- Reduce a contiguous range by splitting it at its midpoint. Each indexed leaf and
each binary combine costs one unit. The two children of a combine run in parallel. -/
private def reduceRange (combine : β → β → β) (empty : β) (leaf : Nat → β)
    (start : Nat) : (count : Nat) → β × Cost
  | 0 => (empty, Cost.zero)
  | 1 => (leaf start, Cost.step)
  | n + 2 =>
      let count := n + 2
      let left := count / 2
      let a := reduceRange combine empty leaf start left
      let b := reduceRange combine empty leaf (start + left) (count - left)
      (combine a.1 b.1, (a.2.par b.2).seq Cost.step)
termination_by count => count
decreasing_by all_goals omega

/-- Balanced reduction over indexed leaves in the unit-operation cost model.
List inputs are represented as arrays at the evaluator boundary. The span models
the reduction on indexed data, with each array read and leaf operation run together. -/
@[no_expose] def treeReduce (combine : β → β → β) (empty : β) (project : α → β)
    (xs : Array α) : β × Cost :=
  reduceRange combine empty (fun i => (xs[i]?.map project).getD empty) 0 xs.size

private theorem reduceRange_fst (combine : β → β → β) (empty : β) (leaf : Nat → β)
    (assoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (leftId : ∀ a, combine empty a = a) (rightId : ∀ a, combine a empty = a)
    (start count : Nat) :
    (reduceRange combine empty leaf start count).1 =
      ((List.range' start count).map leaf).foldl combine empty := by
  let : Std.Associative combine := ⟨assoc⟩
  induction count using Nat.strong_induction_on generalizing start with
  | ind count ih =>
    match count with
    | 0 => simp [reduceRange]
    | 1 => simp [reduceRange, List.range'_succ, leftId]
    | n + 2 =>
      let k := (n + 2) / 2
      have hk : k < n + 2 := by dsimp [k]; omega
      have hr : n + 2 - k < n + 2 := by dsimp [k]; omega
      have splitRange : List.range' start (n + 2) =
          List.range' start k ++ List.range' (start + k) (n + 2 - k) := by
        rw [List.range'_append_1, Nat.add_sub_of_le (Nat.le_of_lt hk)]
      rw [reduceRange]
      change combine (reduceRange combine empty leaf start k).1
          (reduceRange combine empty leaf (start + k) (n + 2 - k)).1 = _
      rw [ih k hk start, ih (n + 2 - k) hr (start + k)]
      rw [splitRange, List.map_append, List.foldl_append]
      simpa only [rightId] using (List.foldl_assoc (op := combine)
        (l := (List.range' (start + k) (n + 2 - k)).map leaf)
        (a₁ := ((List.range' start k).map leaf).foldl combine empty) (a₂ := empty)).symm

private theorem treeReduce_fst (combine : β → β → β) (empty : β) (project : α → β)
    (assoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (leftId : ∀ a, combine empty a = a) (rightId : ∀ a, combine a empty = a)
    (xs : List α) :
    (treeReduce combine empty project xs.toArray).1 = (xs.map project).foldl combine empty := by
  rw [treeReduce, reduceRange_fst _ _ _ assoc leftId rightId, List.size_toArray]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < xs.length := by simpa using h₂
    simp [List.getElem_range', List.getElem?_eq_getElem hi]

private theorem reduceRange_cost (combine : β → β → β) (empty : β) (leaf : Nat → β)
    (start count : Nat) :
    (reduceRange combine empty leaf start count).2.work ≤ 2 * count - 1 ∧
      (reduceRange combine empty leaf start count).2.span ≤ Nat.clog 2 count + 1 := by
  induction count using Nat.strong_induction_on generalizing start with
  | ind count ih =>
    match count with
    | 0 => simp [reduceRange]
    | 1 => simp [reduceRange]
    | n + 2 =>
      let k := (n + 2) / 2
      let j := n + 2 - k
      have hk : k < n + 2 := by dsimp [k]; omega
      have hj : j < n + 2 := by dsimp [j, k]; omega
      have hk0 : 0 < k := by dsimp [k]; omega
      have hj0 : 0 < j := by dsimp [j, k]; omega
      obtain ⟨wk, sk⟩ := ih k hk start
      obtain ⟨wj, sj⟩ := ih j hj (start + k)
      have hk' : k ≤ (n + 2 + 2 - 1) / 2 := by dsimp [k]; omega
      have hj' : j ≤ (n + 2 + 2 - 1) / 2 := by dsimp [j, k]; omega
      rw [reduceRange]
      change _ ∧ _ ≤ Nat.clog 2 (n + 2) + 1
      simp only [Cost.seq_work, Cost.par_work, Cost.step_work,
        Cost.seq_span, Cost.par_span, Cost.step_span]
      constructor
      · change (reduceRange combine empty leaf start k).2.work +
            (reduceRange combine empty leaf (start + k) j).2.work + 1 ≤ _
        dsimp [j] at wj ⊢
        omega
      · rw [Nat.clog_of_one_lt (b := 2) (by decide) (by omega : 1 < n + 2)]
        have hkSpan := Nat.clog_mono_right 2 hk'
        have hjSpan := Nat.clog_mono_right 2 hj'
        have hmax : max (reduceRange combine empty leaf start k).2.span
            (reduceRange combine empty leaf (start + k) j).2.span ≤
              Nat.clog 2 ((n + 2 + 2 - 1) / 2) + 1 :=
          max_le (by omega) (by omega)
        exact Nat.add_le_add_right hmax 1

private theorem treeReduce_cost (combine : β → β → β) (empty : β) (project : α → β)
    (xs : List α) :
    (treeReduce combine empty project xs.toArray).2.work ≤ 2 * xs.length ∧
      (treeReduce combine empty project xs.toArray).2.span ≤ Nat.clog 2 xs.length + 1 := by
  simpa only [treeReduce, List.size_toArray] using
    (reduceRange_cost combine empty (fun i => (xs.toArray[i]?.map project).getD empty)
      0 xs.length).imp (fun h => h.trans (Nat.sub_le ..)) id

private theorem foldl_and (project : α → Bool) (xs : List α) (init : Bool) :
    (xs.map project).foldl (· && ·) init = (init && xs.all project) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

private theorem foldl_or (project : α → Bool) (xs : List α) (init : Bool) :
    (xs.map project).foldl (· || ·) init = (init || xs.any project) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.or_assoc]

private theorem guardTree_fst (G : List Bool) :
    (treeReduce (· && ·) true id G.toArray).1 = G.all id := by
  rw [treeReduce_fst _ _ _ Bool.and_assoc Bool.true_and Bool.and_true, foldl_and]
  simp

private theorem lowerTree_fst (L : List (LowerBound ℚ)) :
    (treeReduce maxLower .negInf id L.toArray).1 = L.foldl maxLower .negInf := by
  rw [treeReduce_fst _ _ _ maxLower_assoc maxLower_left_id maxLower_right_id, List.map_id]

private theorem upperTree_fst (U : List (UpperBound ℚ)) :
    (treeReduce minUpper .posInf id U.toArray).1 = U.foldl minUpper .posInf := by
  rw [treeReduce_fst _ _ _ minUpper_assoc minUpper_left_id minUpper_right_id, List.map_id]

private theorem excludedTree_fst (E : List ℚ) (l : ℚ) :
    (treeReduce (· || ·) false (fun q => l == q) E.toArray).1 = E.contains l := by
  rw [treeReduce_fst _ _ _ Bool.or_assoc Bool.false_or Bool.or_false, foldl_or,
    List.contains_eq_any_beq]
  simp

private def boundsWithCost (L : LowerBound ℚ) (U : UpperBound ℚ) (E : List ℚ) :
    Bool × Cost :=
  match L, U with
  | .negInf, _ => (true, Cost.step 4 4)
  | _, .posInf => (true, Cost.step 4 4)
  | .finite l ls, .finite u us =>
      if l < u then (true, Cost.step 4 4)
      else if u < l then (false, Cost.step 4 4)
      else if ls || us then (false, Cost.step 4 4)
      else
        let excluded := treeReduce (· || ·) false (fun q => l == q) E.toArray
        (!excluded.1, (Cost.step 4 4).seq excluded.2)

private theorem boundsWithCost_fst (L : LowerBound ℚ) (U : UpperBound ℚ) (E : List ℚ) :
    (boundsWithCost L U E).1 = hellyDecideBounds L U (fun x => E.contains x) := by
  cases L <;> cases U <;> try rfl
  rename_i l ls u us
  by_cases hlt : l < u
  · simp [boundsWithCost, hellyDecideBounds, hlt]
  · by_cases hgt : u < l
    · simp [boundsWithCost, hellyDecideBounds, hlt, hgt]
    · cases ls <;> cases us <;> simp [boundsWithCost, hellyDecideBounds, hlt, hgt,
        excludedTree_fst]

private theorem boundsWithCost_cost (L : LowerBound ℚ) (U : UpperBound ℚ) (E : List ℚ) :
    (boundsWithCost L U E).2.work ≤ 2 * E.length + 4 ∧
      (boundsWithCost L U E).2.span ≤ Nat.clog 2 E.length + 5 := by
  cases L <;> cases U <;> simp only [boundsWithCost]
  all_goals try (simp only [Cost.step_work, Cost.step_span]; omega)
  rename_i l ls u us
  by_cases hlt : l < u
  · simp only [ite_eq_left hlt, Cost.step_work, Cost.step_span]; omega
  · by_cases hgt : u < l
    · simp only [ite_eq_right hlt, ite_eq_left hgt, Cost.step_work, Cost.step_span]; omega
    · by_cases hs : (ls || us) = true
      · simp only [ite_eq_right hlt, ite_eq_right hgt, ite_eq_left hs, Cost.step_work, Cost.step_span]; omega
      · obtain ⟨hw, ht⟩ := treeReduce_cost (· || ·) false (fun q => l == q) E
        simp only [ite_eq_right hlt, ite_eq_right hgt, ite_eq_right hs, Cost.seq_work, Cost.step_work,
          Cost.seq_span, Cost.step_span]
        omega

/-- Decide the guarded conjunction with balanced reductions. The guard and the
two extrema can run in parallel. The exclusion tree is evaluated only after
these reductions and only in the closed singleton case. -/
@[no_expose] def hellyEvalWithCost (G0 : List Bool) (L : List (LowerBound ℚ))
    (U : List (UpperBound ℚ)) (E : List ℚ) : Bool × Cost :=
  let guards := treeReduce (· && ·) true id G0.toArray
  let lower := treeReduce maxLower .negInf id L.toArray
  let upper := treeReduce minUpper .posInf id U.toArray
  let result := if guards.1 then boundsWithCost lower.1 upper.1 E else (false, Cost.step 4 4)
  (result.1, (guards.2.par (lower.2.par upper.2)).seq result.2)

theorem hellyEvalWithCost_fst_eq (G0 : List Bool) (L : List (LowerBound ℚ))
    (U : List (UpperBound ℚ)) (E : List ℚ) :
    (hellyEvalWithCost G0 L U E).1 = hellyDecideQ (G0.all id) L U E := by
  simp only [hellyEvalWithCost, guardTree_fst, lowerTree_fst, upperTree_fst]
  unfold hellyDecideQ hellyDecideK
  split
  · rw [boundsWithCost_fst]
  · rfl

theorem hellyEvalWithCost_work_le (G0 : List Bool) (L : List (LowerBound ℚ))
    (U : List (UpperBound ℚ)) (E : List ℚ) :
    (hellyEvalWithCost G0 L U E).2.work ≤
      4 * (G0.length + L.length + U.length + E.length + 1) := by
  have hg := (treeReduce_cost (· && ·) true id G0).1
  have hl := (treeReduce_cost maxLower .negInf id L).1
  have hu := (treeReduce_cost minUpper .posInf id U).1
  simp only [hellyEvalWithCost, Cost.seq_work, Cost.par_work]
  split
  · have hb := (boundsWithCost_cost (treeReduce maxLower .negInf id L.toArray).1
      (treeReduce minUpper .posInf id U.toArray).1 E).1
    omega
  · simp only [Cost.step_work]; omega

theorem hellyEvalWithCost_span_le (G0 : List Bool) (L : List (LowerBound ℚ))
    (U : List (UpperBound ℚ)) (E : List ℚ) :
    (hellyEvalWithCost G0 L U E).2.span ≤
      4 * (Nat.clog 2 (G0.length + L.length + U.length + E.length + 2) + 1) := by
  let n := G0.length + L.length + U.length + E.length + 2
  have hg := (treeReduce_cost (· && ·) true id G0).2
  have hl := (treeReduce_cost maxLower .negInf id L).2
  have hu := (treeReduce_cost minUpper .posInf id U).2
  have hg' := Nat.clog_mono_right 2 (show G0.length ≤ n by dsimp [n]; omega)
  have hl' := Nat.clog_mono_right 2 (show L.length ≤ n by dsimp [n]; omega)
  have hu' := Nat.clog_mono_right 2 (show U.length ≤ n by dsimp [n]; omega)
  have he' := Nat.clog_mono_right 2 (show E.length ≤ n by dsimp [n]; omega)
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by dsimp [n]; omega)
  have hinitial : max (treeReduce (· && ·) true id G0.toArray).2.span
      (max (treeReduce maxLower .negInf id L.toArray).2.span
        (treeReduce minUpper .posInf id U.toArray).2.span) ≤ Nat.clog 2 n + 1 :=
    max_le (by omega) (max_le (by omega) (by omega))
  change (hellyEvalWithCost G0 L U E).2.span ≤ 4 * (Nat.clog 2 n + 1)
  simp only [hellyEvalWithCost, Cost.seq_span, Cost.par_span]
  split
  · have hb := (boundsWithCost_cost (treeReduce maxLower .negInf id L.toArray).1
      (treeReduce minUpper .posInf id U.toArray).1 E).2
    exact (Nat.add_le_add_right hinitial _).trans (by omega)
  · simp only [Cost.step_span]
    exact (Nat.add_le_add_right hinitial _).trans (by omega)

theorem hellyEvalWithCost_skips_E_when_open (G0 : List Bool) (L : List (LowerBound ℚ))
    (U : List (UpperBound ℚ)) (E E' : List ℚ)
    (openInterval : L.foldl maxLower .negInf = .negInf ∨ U.foldl minUpper .posInf = .posInf ∨
      ∃ (l u : ℚ) (ls us : Bool), L.foldl maxLower .negInf = .finite l ls ∧
        U.foldl minUpper .posInf = .finite u us ∧ l < u) :
    (hellyEvalWithCost G0 L U E).2.work = (hellyEvalWithCost G0 L U E').2.work := by
  simp only [hellyEvalWithCost, lowerTree_fst, upperTree_fst]
  split
  · rcases openInterval with hl | hu | ⟨l, u, ls, us, hl, hu, hlu⟩
    · rw [hl]; rfl
    · rw [hu]; cases L.foldl maxLower .negInf <;> rfl
    · rw [hl, hu]; simp [boundsWithCost, hlu]
  · rfl

end CRV
