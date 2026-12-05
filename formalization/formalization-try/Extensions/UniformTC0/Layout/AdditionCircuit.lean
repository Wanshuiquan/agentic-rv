module

public import Extensions.UniformTC0.Layout.AdditionSpec
public import Extensions.UniformTC0.Model.Evaluation

@[expose] public section

namespace RV.Extensions.UniformTC0.Layout.AdditionSpec

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

noncomputable section

/-- Last column, reserved for the final carry. -/
def finalColumn (a b : Nat) : Fin (columns a b) :=
  ⟨max a b, by simp [columns]⟩

/-- Gate interpretation for the explicit tuple names.  Noncanonical padded
names are harmless threshold gates or false constants; only canonical
negation names are interpreted as negations. -/
def gateKind (a b : Nat) (g : Gate a b) : GateKind (a + b) :=
  match g.tag.val with
  | 0 => if h : g.column.val < a then
      .input ((⟨g.column.val, h⟩ : Fin a).castAdd b) else .const false
  | 1 => if h : g.column.val < b then
      .input ((⟨g.column.val, h⟩ : Fin b).natAdd a) else .const false
  | 2 => .threshold 2
  | 3 => .threshold 1
  | 4 => .threshold (g.column.val - g.source.val)
  | 5 => .threshold 1
  | 6 => .neg
  | 7 => .neg
  | 8 => .neg
  | 9 => .threshold 3
  | 10 => .threshold 1
  | _ => .const false

/-- Lexicographic tag order is respected by the arithmetic rank. -/
theorem rank_lt_of_tag_lt {a b : Nat} {g h : Gate a b}
    (htag : g.tag.val < h.tag.val) : (rank g).val < (rank h).val := by
  let C := columns a b
  let D := C * C * 4
  let tail (x : Gate a b) :=
    (x.column.val * C + x.source.val) * 4 + x.variant.val
  have hD : 0 < D := by
    dsimp [D, C]
    exact Nat.mul_pos (Nat.mul_pos (columns_pos a b) (columns_pos a b)) (by omega)
  have htail (x : Gate a b) : tail x < D := by
    have hs : x.column.val * C + x.source.val < C * C := by
      calc
        x.column.val * C + x.source.val < x.column.val * C + C := by
          exact Nat.add_lt_add_left x.source.isLt _
        _ = (x.column.val + 1) * C := by ring
        _ ≤ C * C := Nat.mul_le_mul_right C (by omega)
    dsimp [tail, D]
    calc
      (x.column.val * C + x.source.val) * 4 + x.variant.val <
          (x.column.val * C + x.source.val) * 4 + 4 := by
        exact Nat.add_lt_add_left x.variant.isLt _
      _ = (x.column.val * C + x.source.val + 1) * 4 := by ring
      _ ≤ C * C * 4 := Nat.mul_le_mul_right 4 (by omega)
  have hrank (x : Gate a b) : (rank x).val = x.tag.val * D + tail x := by
    rw [rank_val]
    dsimp [D, C, tail]
    ring
  rw [hrank, hrank]
  have hg := htail g
  have hstep : (g.tag.val + 1) * D ≤ h.tag.val * D :=
    Nat.mul_le_mul_right D (by omega)
  calc
    g.tag.val * D + tail g < g.tag.val * D + D := Nat.add_lt_add_left hg _
    _ = (g.tag.val + 1) * D := by ring
    _ ≤ h.tag.val * D := hstep
    _ ≤ h.tag.val * D + tail h := Nat.le_add_right _ _

/-- Every actual edge strictly decreases the fixed tag. -/
theorem connected_tag_lt {a b : Nat} {e : Arc a b} (h : Connected e) :
    e.child.tag.val < e.parent.tag.val := by
  rcases h with h | h | h | h | h | h | h | h | h
  · rcases h with ⟨j, hp, hc⟩
    rcases hc with hc | hc <;> rw [hp, hc] <;>
      simp [generateGate, leftGate, rightGate, mkGate]
  · rcases h with ⟨j, hp, hc⟩
    rcases hc with hc | hc <;> rw [hp, hc] <;>
      simp [propagateGate, leftGate, rightGate, mkGate]
  · rcases h with ⟨j,i,hij,hp,hc⟩
    rcases hc with hc | ⟨u,hiu,huj,hc⟩ <;> rw [hp, hc] <;>
      simp [intervalGate, generateGate, propagateGate, mkGate]
  · rcases h with ⟨j,i,hij,hp,hc⟩
    rw [hp,hc]; simp [carryGate,intervalGate,mkGate]
  · rcases h with ⟨hp,hc⟩; rw [hc, hp]; simp [leftGate,mkGate]
  · rcases h with ⟨hp,hc⟩; rw [hc, hp]; simp [rightGate,mkGate]
  · rcases h with ⟨hp,hc⟩; rw [hc, hp]; simp [carryGate,mkGate]
  · rcases h with ⟨j,v,slot,hp,hc⟩
    rw [hp,hc]
    fin_cases slot <;>
      cases hb : (oddMask v).testBit _ <;>
      simp [parityGate,literalGate,hb,leftGate,rightGate,carryGate,
        negLeftGate,negRightGate,negCarryGate,mkGate]
  · rcases h with ⟨j,v,hp,hc⟩; rw [hp,hc]; simp [outputGate,parityGate,mkGate]


/-- The tuple specification as an actual finite indexed threshold DAG. -/
def circuit (a b : Nat) : IndexedCircuit (a + b) where
  gateCount := gateCount a b
  kind q := gateKind a b (unrank q)
  edge parent child := by
    classical
    exact decide (Connected ⟨unrank parent, unrank child⟩)
  output := rank (outputGate a b (finalColumn a b))
  edge_lt := by
    classical
    intro parent child hedge
    have hconn : Connected ⟨unrank parent, unrank child⟩ :=
      of_decide_eq_true hedge
    have htag := connected_tag_lt hconn
    rw [← rank_unrank parent, ← rank_unrank child]
    exact rank_lt_of_tag_lt htag

@[simp] theorem circuit_gateCount (a b : Nat) :
    (circuit a b).gateCount = gateCount a b := rfl

@[simp] theorem circuit_output (a b : Nat) :
    (circuit a b).output = rank (outputGate a b (finalColumn a b)) := rfl



@[simp] theorem circuit_edge_eq_true_iff (a b : Nat)
    (parent child : Fin (gateCount a b)) :
    (circuit a b).edge parent child = true ↔
      Connected ⟨unrank parent, unrank child⟩ := by
  classical
  simp [circuit]

 theorem connected_parent_tag {a b : Nat} {e : Arc a b}
    (h : Connected e) : 2 ≤ e.parent.tag.val ∧ e.parent.tag.val ≤ 10 := by
  rcases h with h | h | h | h | h | h | h | h | h
  · rcases h with ⟨j,hp,_⟩; rw [hp]; simp [generateGate,mkGate]
  · rcases h with ⟨j,hp,_⟩; rw [hp]; simp [propagateGate,mkGate]
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp]; simp [intervalGate,mkGate]
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp]; simp [carryGate,mkGate]
  · omega
  · omega
  · omega
  · rcases h with ⟨j,v,slot,hp,_⟩; rw [hp]; simp [parityGate,mkGate]
  · rcases h with ⟨j,v,hp,_⟩; rw [hp]; simp [outputGate,mkGate]

theorem connected_child_of_tag_six {a b : Nat} {e : Arc a b}
    (h : Connected e) (ht : e.parent.tag.val = 6) :
    e.child = leftGate a b e.parent.column := by
  rcases h with h | h | h | h | h | h | h | h | h
  · rcases h with ⟨j,hp,_⟩; rw [hp] at ht; simp [generateGate,mkGate] at ht
  · rcases h with ⟨j,hp,_⟩; rw [hp] at ht; simp [propagateGate,mkGate] at ht
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp] at ht; simp [intervalGate,mkGate] at ht
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp] at ht; simp [carryGate,mkGate] at ht
  · exact h.2
  · omega
  · omega
  · rcases h with ⟨j,v,slot,hp,_⟩; rw [hp] at ht; simp [parityGate,mkGate] at ht
  · rcases h with ⟨j,v,hp,_⟩; rw [hp] at ht; simp [outputGate,mkGate] at ht

theorem connected_child_of_tag_seven {a b : Nat} {e : Arc a b}
    (h : Connected e) (ht : e.parent.tag.val = 7) :
    e.child = rightGate a b e.parent.column := by
  rcases h with h | h | h | h | h | h | h | h | h
  · rcases h with ⟨j,hp,_⟩; rw [hp] at ht; simp [generateGate,mkGate] at ht
  · rcases h with ⟨j,hp,_⟩; rw [hp] at ht; simp [propagateGate,mkGate] at ht
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp] at ht; simp [intervalGate,mkGate] at ht
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp] at ht; simp [carryGate,mkGate] at ht
  · omega
  · exact h.2
  · omega
  · rcases h with ⟨j,v,slot,hp,_⟩; rw [hp] at ht; simp [parityGate,mkGate] at ht
  · rcases h with ⟨j,v,hp,_⟩; rw [hp] at ht; simp [outputGate,mkGate] at ht

theorem connected_child_of_tag_eight {a b : Nat} {e : Arc a b}
    (h : Connected e) (ht : e.parent.tag.val = 8) :
    e.child = carryGate a b e.parent.column := by
  rcases h with h | h | h | h | h | h | h | h | h
  · rcases h with ⟨j,hp,_⟩; rw [hp] at ht; simp [generateGate,mkGate] at ht
  · rcases h with ⟨j,hp,_⟩; rw [hp] at ht; simp [propagateGate,mkGate] at ht
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp] at ht; simp [intervalGate,mkGate] at ht
  · rcases h with ⟨j,i,_,hp,_⟩; rw [hp] at ht; simp [carryGate,mkGate] at ht
  · omega
  · omega
  · exact h.2
  · rcases h with ⟨j,v,slot,hp,_⟩; rw [hp] at ht; simp [parityGate,mkGate] at ht
  · rcases h with ⟨j,v,hp,_⟩; rw [hp] at ht; simp [outputGate,mkGate] at ht

/-- The explicit tuple DAG satisfies all structural side conditions. -/
theorem circuit_wellFormed (a b : Nat) : (circuit a b).WellFormed := by
  classical
  constructor
  · intro gate index hkind child
    apply Bool.eq_false_iff.mpr
    intro hedge
    have hc := (circuit_edge_eq_true_iff a b gate child).mp hedge
    have ht := connected_parent_tag hc
    change gateKind a b (unrank gate) = .input index at hkind
    simp only [gateKind] at hkind
    split at hkind <;> simp_all <;> omega
  constructor
  · intro gate value hkind child
    apply Bool.eq_false_iff.mpr
    intro hedge
    have hc := (circuit_edge_eq_true_iff a b gate child).mp hedge
    have ht := connected_parent_tag hc
    change gateKind a b (unrank gate) = .const value at hkind
    simp only [gateKind] at hkind
    split at hkind <;> simp_all <;> omega
  constructor
  · intro gate hkind
    let g := unrank gate
    change gateKind a b g = .neg at hkind
    have htagBound := g.tag.isLt
    have htag : g.tag.val = 6 ∨ g.tag.val = 7 ∨ g.tag.val = 8 := by
      interval_cases ht : g.tag.val <;>
        simp [gateKind, ht] at hkind ⊢ <;> split at hkind <;> simp_all
    rcases htag with h6 | h7 | h8
    · let child := rank (leftGate a b g.column)
      refine ⟨child, ?_, ?_⟩
      · apply (circuit_edge_eq_true_iff a b gate child).mpr
        simpa [g, child, Connected, h6]
      · intro other hother
        have hc := (circuit_edge_eq_true_iff a b gate other).mp hother
        have hu := connected_child_of_tag_six hc (by simpa [g] using h6)
        change unrank other = leftGate a b g.column at hu
        have hr := rank_unrank other
        rw [hu] at hr
        simpa [child] using hr.symm
    · let child := rank (rightGate a b g.column)
      refine ⟨child, ?_, ?_⟩
      · apply (circuit_edge_eq_true_iff a b gate child).mpr
        simpa [g, child, Connected, h7]
      · intro other hother
        have hc := (circuit_edge_eq_true_iff a b gate other).mp hother
        have hu := connected_child_of_tag_seven hc (by simpa [g] using h7)
        change unrank other = rightGate a b g.column at hu
        have hr := rank_unrank other
        rw [hu] at hr
        simpa [child] using hr.symm
    · let child := rank (carryGate a b g.column)
      refine ⟨child, ?_, ?_⟩
      · apply (circuit_edge_eq_true_iff a b gate child).mpr
        simpa [g, child, Connected, h8]
      · intro other hother
        have hc := (circuit_edge_eq_true_iff a b gate other).mp hother
        have hu := connected_child_of_tag_eight hc (by simpa [g] using h8)
        change unrank other = carryGate a b g.column at hu
        have hr := rank_unrank other
        rw [hu] at hr
        simpa [child] using hr.symm
  · intro gate cutoff hkind
    change gateKind a b (unrank gate) = .threshold cutoff at hkind
    have hcol : (unrank gate).column.val ≤ gateCount a b := by
      have := (unrank gate).column.isLt
      unfold gateCount
      have hc := columns_pos a b
      nlinarith
    have hthree : 3 ≤ gateCount a b + 1 := by
      unfold gateCount
      have hc := columns_pos a b
      nlinarith
    have hdiff : (unrank gate).column.val - (unrank gate).source.val ≤ gateCount a b :=
      (Nat.sub_le _ _).trans hcol
    have htagBound := (unrank gate).tag.isLt
    have hcut : cutoff = 2 ∨ cutoff = 1 ∨
        cutoff = (unrank gate).column.val - (unrank gate).source.val ∨ cutoff = 3 := by
      interval_cases ht : (unrank gate).tag.val <;> simp [gateKind, ht] at hkind
      all_goals try split at hkind <;> simp_all
      all_goals omega
    change cutoff ≤ gateCount a b + 1
    rcases hcut with hcut | hcut | hcut | hcut <;> subst cutoff <;> omega

/-- The same explicit DAG with an arbitrary sum-bit column selected as output. -/
def circuitAt (a b : Nat) (j : Fin (columns a b)) : IndexedCircuit (a+b) :=
  { circuit a b with output := rank (outputGate a b j) }

@[simp] theorem circuitAt_gateCount (a b : Nat) (j : Fin (columns a b)) :
    (circuitAt a b j).gateCount = gateCount a b := rfl

@[simp] theorem circuitAt_output (a b : Nat) (j : Fin (columns a b)) :
    (circuitAt a b j).output = rank (outputGate a b j) := rfl

@[simp] theorem circuitAt_kind (a b : Nat) (j : Fin (columns a b)) :
    (circuitAt a b j).kind = (circuit a b).kind := rfl

@[simp] theorem circuitAt_edge (a b : Nat) (j : Fin (columns a b)) :
    (circuitAt a b j).edge = (circuit a b).edge := rfl

/-- Along an edge path, every edge consumes at least one of the sixteen
explicit tag levels. -/
theorem edgePath_length_le_tag {a b length : Nat}
    {parent child : Fin (circuit a b).gateCount}
    (path : (circuit a b).EdgePath length parent child) :
    length ≤ (unrank parent).tag.val := by
  induction path with
  | nil => simp
  | @cons length parent middle child hedge path ih =>
      have hconn : Connected ⟨unrank parent, unrank middle⟩ := by
        apply (circuit_edge_eq_true_iff a b parent middle).mp
        exact hedge
      have htag := connected_tag_lt hconn
      change (unrank middle).tag.val < (unrank parent).tag.val at htag
      omega

/-- The explicit addition DAG has a size-independent depth bound. -/
theorem circuit_depthAtMost (a b : Nat) : (circuit a b).DepthAtMost 15 := by
  intro parent child path
  have hlen := edgePath_length_le_tag path
  have htag := (unrank parent).tag.isLt
  omega

@[simp] theorem circuitAt_wellFormed (a b : Nat) (j : Fin (columns a b)) :
    (circuitAt a b j).WellFormed := circuit_wellFormed a b

theorem circuitAt_edgePath_to_circuit {a b : Nat} {j : Fin (columns a b)}
    {length : Nat} {parent child : Fin (circuitAt a b j).gateCount}
    (path : (circuitAt a b j).EdgePath length parent child) :
    (circuit a b).EdgePath length parent child := by
  induction path with
  | nil => exact EdgePath.nil (C := circuit a b) _
  | cons hedge path ih =>
      exact EdgePath.cons (C := circuit a b) (by simpa [circuitAt] using hedge) ih

@[simp] theorem circuitAt_depthAtMost (a b : Nat) (j : Fin (columns a b)) :
    (circuitAt a b j).DepthAtMost 15 := by
  intro parent child path
  exact circuit_depthAtMost a b parent child (circuitAt_edgePath_to_circuit path)

end

end RV.Extensions.UniformTC0.Layout.AdditionSpec
