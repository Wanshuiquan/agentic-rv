module

public import Extensions.UniformTC0.Routes.Composition.Negation

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Composition

open Model Model.IndexedCircuit

noncomputable section

variable {n : Nat}

theorem edgePath_prefix_of_le (C : IndexedCircuit n) {a length : Nat}
    {parent child : Fin C.gateCount}
    (path : C.EdgePath length parent child) (hle : a ≤ length) :
    ∃ middle, C.EdgePath a parent middle := by
  induction path generalizing a with
  | nil =>
      have : a = 0 := by omega
      subst a
      exact ⟨_, .nil _⟩
  | @cons length parent middle child hedge rest ih =>
      cases a with
      | zero => exact ⟨parent, .nil parent⟩
      | succ a =>
          obtain ⟨endpoint, shorter⟩ := ih (a := a) (by omega)
          exact ⟨endpoint, .cons hedge shorter⟩

theorem depthAtMost_mono (C : IndexedCircuit n) {d e : Nat}
    (h : C.DepthAtMost d) (hle : d ≤ e) : C.DepthAtMost e := by
  intro parent child path
  obtain ⟨middle, shorter⟩ := edgePath_prefix_of_le C path (show d + 1 ≤ e + 1 by omega)
  exact h parent middle shorter

theorem edgePath_zero_eq (C : IndexedCircuit n) {parent child : Fin C.gateCount}
    (path : C.EdgePath 0 parent child) : parent = child := by
  cases path
  rfl

theorem edgePath_succ_inv (C : IndexedCircuit n) {length : Nat}
    {parent child : Fin C.gateCount}
    (path : C.EdgePath (length + 1) parent child) :
    ∃ middle, C.edge parent middle = true ∧ C.EdgePath length middle child := by
  cases path with
  | @cons _ _ middle _ hedge rest => exact ⟨middle, hedge, rest⟩

theorem edgePath_left (C D : IndexedCircuit n) {length : Nat}
    {parent child : Fin C.gateCount}
    (path : C.EdgePath length parent child) :
    (binaryThreshold C D cutoff).EdgePath length
      (leftGate C D parent) (leftGate C D child) := by
  induction path with
  | nil => exact .nil _
  | cons hedge _ ih => exact .cons (by simpa using hedge) ih

theorem edgePath_right (C D : IndexedCircuit n) {length : Nat}
    {parent child : Fin D.gateCount}
    (path : D.EdgePath length parent child) :
    (binaryThreshold C D cutoff).EdgePath length
      (rightGate C D parent) (rightGate C D child) := by
  induction path with
  | nil => exact .nil _
  | cons hedge _ ih => exact .cons (by simpa using hedge) ih

private theorem edge_from_left {C D : IndexedCircuit n} {cutoff : Nat}
    {parent : Fin C.gateCount}
    {child : Fin (C.gateCount + D.gateCount + 1)}
    (h : (binaryThreshold C D cutoff).edge (leftGate C D parent) child = true) :
    ∃ q, child = leftGate C D q ∧ C.edge parent q = true := by
  rcases gate_cases C D child with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
  · exact ⟨q, rfl, by simpa using h⟩
  · have : C.gateCount ≤ (rightGate C D q).val := by simp
    rw [binaryThreshold_edge_left_other C D cutoff parent _ this] at h
    contradiction
  · have : C.gateCount ≤ (binaryRoot C D).val := by simp
    rw [binaryThreshold_edge_left_other C D cutoff parent _ this] at h
    contradiction

private theorem edge_from_right {C D : IndexedCircuit n} {cutoff : Nat}
    {parent : Fin D.gateCount}
    {child : Fin (C.gateCount + D.gateCount + 1)}
    (h : (binaryThreshold C D cutoff).edge (rightGate C D parent) child = true) :
    ∃ q, child = rightGate C D q ∧ D.edge parent q = true := by
  rcases gate_cases C D child with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
  · rw [binaryThreshold_edge_right_other C D cutoff parent _ (Or.inl q.isLt)] at h
    contradiction
  · exact ⟨q, rfl, by simpa using h⟩
  · rw [binaryThreshold_edge_right_other C D cutoff parent _
      (Or.inr (by simp))] at h
    contradiction

theorem edgePath_left_region (C D : IndexedCircuit n) {cutoff length}
    {source child : Fin (C.gateCount + D.gateCount + 1)}
    (path : (binaryThreshold C D cutoff).EdgePath length source child)
    (hsource : source.val < C.gateCount) :
    ∃ hs : child.val < C.gateCount,
      C.EdgePath length ⟨source.val, hsource⟩ ⟨child.val, hs⟩ := by
  induction length generalizing source child with
  | zero =>
      have heq := edgePath_zero_eq _ path
      subst child
      exact ⟨hsource, .nil _⟩
  | succ length ih =>
      obtain ⟨middle, hedge, rest⟩ := edgePath_succ_inv _ path
      change binaryEdge C D source middle = true at hedge
      have hmiddle : middle.val < C.gateCount := by
        unfold binaryEdge at hedge
        simp only [dif_pos hsource] at hedge
        split at hedge
        next hm => exact hm
        next => simp at hedge
      have hedgeC : C.edge ⟨source.val, hsource⟩ ⟨middle.val, hmiddle⟩ = true := by
        simpa [binaryEdge, hsource, hmiddle] using hedge
      obtain ⟨hchild, projected⟩ := ih rest hmiddle
      exact ⟨hchild, .cons hedgeC projected⟩

theorem edgePath_right_region (C D : IndexedCircuit n) {cutoff length}
    {source child : Fin (C.gateCount + D.gateCount + 1)}
    (path : (binaryThreshold C D cutoff).EdgePath length source child)
    (hsource0 : C.gateCount ≤ source.val)
    (hsource1 : source.val < C.gateCount + D.gateCount) :
    ∃ (hchild0 : C.gateCount ≤ child.val)
      (hchild1 : child.val < C.gateCount + D.gateCount),
      D.EdgePath length
        ⟨source.val - C.gateCount, by omega⟩
        ⟨child.val - C.gateCount, by omega⟩ := by
  induction length generalizing source child with
  | zero =>
      have heq := edgePath_zero_eq _ path
      subst child
      exact ⟨hsource0, hsource1, .nil _⟩
  | succ length ih =>
      obtain ⟨middle, hedge, rest⟩ := edgePath_succ_inv _ path
      change binaryEdge C D source middle = true at hedge
      have hmiddle0 : C.gateCount ≤ middle.val := by
        unfold binaryEdge at hedge
        simp only [dif_neg (show ¬source.val < C.gateCount by omega), dif_pos hsource1] at hedge
        split at hedge
        next hm => exact hm
        next => simp at hedge
      have hmiddle1 : middle.val < C.gateCount + D.gateCount := by
        unfold binaryEdge at hedge
        simp only [dif_neg (show ¬source.val < C.gateCount by omega), dif_pos hsource1,
          dif_pos hmiddle0] at hedge
        split at hedge
        next hm => exact hm
        next => simp at hedge
      have hedgeD : D.edge
          ⟨source.val - C.gateCount, by omega⟩
          ⟨middle.val - C.gateCount, by omega⟩ = true := by
        simpa [binaryEdge, show ¬source.val < C.gateCount by omega, hsource1,
          hmiddle0, hmiddle1] using hedge
      obtain ⟨hchild0, hchild1, projected⟩ := ih rest hmiddle0 hmiddle1
      exact ⟨hchild0, hchild1, .cons hedgeD projected⟩

theorem binaryThreshold_depthAtMost (C D : IndexedCircuit n) (cutoff : Nat)
    {dC dD : Nat} (hC : C.DepthAtMost dC) (hD : D.DepthAtMost dD) :
    (binaryThreshold C D cutoff).DepthAtMost (Nat.max dC dD + 1) := by
  have hCmax : C.DepthAtMost (Nat.max dC dD) :=
    depthAtMost_mono C hC (Nat.le_max_left _ _)
  have hDmax : D.DepthAtMost (Nat.max dC dD) :=
    depthAtMost_mono D hD (Nat.le_max_right _ _)
  intro parent child path
  rcases gate_cases C D parent with ⟨p, rfl⟩ | ⟨p, rfl⟩ | rfl
  · obtain ⟨hfinal, projected⟩ := edgePath_left_region C D path p.isLt
    obtain ⟨endpoint, shorter⟩ := edgePath_prefix_of_le C projected
      (show Nat.max dC dD + 1 ≤ Nat.max dC dD + 1 + 1 by omega)
    exact hCmax p endpoint shorter
  · obtain ⟨hfinal0, hfinal1, projected⟩ := edgePath_right_region C D path (by simp) (by simp)
    obtain ⟨endpoint, shorter⟩ := edgePath_prefix_of_le D projected
      (show Nat.max dC dD + 1 ≤ Nat.max dC dD + 1 + 1 by omega)
    apply hDmax p endpoint
    simpa [rightGate] using shorter
  · obtain ⟨middle, hedge, rest⟩ := edgePath_succ_inv _ path
    change binaryEdge C D (binaryRoot C D) middle = true at hedge
    have hpC : ¬(binaryRoot C D).val < C.gateCount := by simp
    have hpD : ¬(binaryRoot C D).val < C.gateCount + D.gateCount := by simp
    simp only [binaryEdge, dif_neg hpC, dif_neg hpD, decide_eq_true_eq] at hedge
    rcases hedge with hleft | hright
    · subst middle
      obtain ⟨hfinal, projected⟩ := edgePath_left_region C D rest C.output.isLt
      exact hCmax C.output _ projected
    · subst middle
      obtain ⟨hfinal0, hfinal1, projected⟩ := edgePath_right_region C D rest (by simp) (by simp)
      apply hDmax D.output _
      simpa [rightGate] using projected

private theorem neg_edge_from_gate {C : IndexedCircuit n}
    {parent : Fin C.gateCount} {child : Fin (C.gateCount + 1)}
    (h : (negate C).edge (unaryGate C parent) child = true) :
    ∃ q, child = unaryGate C q ∧ C.edge parent q = true := by
  rcases unary_gate_cases C child with ⟨q, rfl⟩ | rfl
  · exact ⟨q, rfl, by simpa using h⟩
  · rw [negate_edge_gate_root] at h
    contradiction

theorem neg_edgePath_gate_region (C : IndexedCircuit n) {length}
    {source child : Fin (C.gateCount + 1)}
    (path : (negate C).EdgePath length source child)
    (hsource : source.val < C.gateCount) :
    ∃ hs : child.val < C.gateCount,
      C.EdgePath length ⟨source.val, hsource⟩ ⟨child.val, hs⟩ := by
  induction length generalizing source child with
  | zero =>
      have heq := edgePath_zero_eq _ path
      subst child
      exact ⟨hsource, .nil _⟩
  | succ length ih =>
      obtain ⟨middle, hedge, rest⟩ := edgePath_succ_inv _ path
      change negEdge C source middle = true at hedge
      have hmiddle : middle.val < C.gateCount := by
        unfold negEdge at hedge
        simp only [dif_pos hsource] at hedge
        split at hedge
        next hm => exact hm
        next => simp at hedge
      have hedgeC : C.edge ⟨source.val, hsource⟩ ⟨middle.val, hmiddle⟩ = true := by
        simpa [negEdge, hsource, hmiddle] using hedge
      obtain ⟨hchild, projected⟩ := ih rest hmiddle
      exact ⟨hchild, .cons hedgeC projected⟩

theorem negate_depthAtMost (C : IndexedCircuit n) {depth : Nat}
    (hC : C.DepthAtMost depth) : (negate C).DepthAtMost (depth + 1) := by
  intro parent child path
  rcases unary_gate_cases C parent with ⟨p, rfl⟩ | rfl
  · obtain ⟨hfinal, projected⟩ := neg_edgePath_gate_region C path p.isLt
    obtain ⟨endpoint, shorter⟩ := edgePath_prefix_of_le C projected
      (show depth + 1 ≤ depth + 1 + 1 by omega)
    exact hC p endpoint shorter
  · obtain ⟨middle, hedge, rest⟩ := edgePath_succ_inv _ path
    change negEdge C (unaryRoot C) middle = true at hedge
    have hp : ¬(unaryRoot C).val < C.gateCount := by simp
    simp only [negEdge, dif_neg hp, decide_eq_true_eq] at hedge
    subst middle
    obtain ⟨hfinal, projected⟩ := neg_edgePath_gate_region C rest C.output.isLt
    exact hC C.output _ projected

end
end RV.Extensions.UniformTC0.Routes.Composition
