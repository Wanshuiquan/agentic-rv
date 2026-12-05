module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapFamily
public import Extensions.UniformTC0.Layout.AdditionEvaluation
public import Extensions.UniformTC0.Model.Unroll

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapSemantics
open RV.Extensions ThresholdCircuit UniformTC0.Model
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open AdditionGapDescriptor AdditionGapDescriptorQuery
noncomputable section
attribute [local instance] Classical.propDecidable

theorem eval_neg_unique {n : Nat} (C : IndexedCircuit n) (input : Fin n → Bool)
    (gate child : Fin C.gateCount) (hk : C.kind gate = .neg)
    (hedge : ∀ other, C.edge gate other = true ↔ other = child) :
    C.evaluation input gate = !(C.evaluation input child) := by
  have he := C.evaluation_isEvaluation input gate
  unfold IndexedCircuit.GateEquation at he
  rw [hk, trueFanIn_one C _ gate child hedge] at he
  cases h : C.evaluation input child <;> simp [h] at he ⊢ <;> exact he

/-- Padding the child rectangle with false circuits preserves the evaluation of
one genuine addition gate. -/
theorem eval_realize_gate {a b cap fuel : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) (input : Fin (a+b) → Bool)
    (hpath : (circuit a b).NoPathLongerThan fuel (gateIndex g)) :
    (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
      (.gate fuel g)).eval input =
      (circuit a b).evaluation input (gateIndex g) := by
  induction fuel generalizing g with
  | zero =>
      have he := (circuit a b).evaluation_isEvaluation input (gateIndex g)
      unfold IndexedCircuit.GateEquation at he
      cases hk : (circuit a b).kind (gateIndex g) with
      | input i =>
          rw [hk] at he
          rw [AdditionGapDescriptor.realize.eq_1, hk]
          simpa [directSystem,directLeaf,ThresholdCircuit.eval] using he.symm
      | const value =>
          rw [hk] at he
          rw [AdditionGapDescriptor.realize.eq_1, hk]
          simpa [ThresholdCircuit.eval] using he.symm
      | neg =>
          rw [hk] at he
          have hz : (circuit a b).trueFanIn ((circuit a b).evaluation input)
              (gateIndex g) = 0 := by
            unfold IndexedCircuit.trueFanIn
            apply Finset.sum_eq_zero
            intro child _
            have hedge := IndexedCircuit.noEdge_of_noPathLongerThan_zero
              (C := circuit a b) (gate := gateIndex g) (child := child) hpath
            simp [hedge]
          rw [AdditionGapDescriptor.realize.eq_1, hk]
          simpa [ThresholdCircuit.eval,hz] using he.symm
      | threshold cutoff =>
          rw [hk] at he
          have hz : (circuit a b).trueFanIn ((circuit a b).evaluation input)
              (gateIndex g) = 0 := by
            unfold IndexedCircuit.trueFanIn
            apply Finset.sum_eq_zero
            intro child _
            have hedge := IndexedCircuit.noEdge_of_noPathLongerThan_zero
              (C := circuit a b) (gate := gateIndex g) (child := child) hpath
            simp [hedge]
          rw [AdditionGapDescriptor.realize.eq_1, hk]
          simpa [ThresholdCircuit.eval,hz] using he.symm
  | succ fuel ih =>
      cases hk : (circuit a b).kind (gateIndex g) with
      | input i =>
          have he := (circuit a b).evaluation_isEvaluation input (gateIndex g)
          unfold IndexedCircuit.GateEquation at he
          rw [hk] at he
          rw [AdditionGapDescriptor.realize.eq_2, hk]
          simpa [directSystem,directLeaf,ThresholdCircuit.eval] using he.symm
      | const value =>
          have he := (circuit a b).evaluation_isEvaluation input (gateIndex g)
          unfold IndexedCircuit.GateEquation at he
          rw [hk] at he
          rw [AdditionGapDescriptor.realize.eq_2, hk]
          simpa [directSystem,directLeaf,ThresholdCircuit.eval] using he.symm
      | neg =>
          have htag : g.tag.val = 6 ∨ g.tag.val = 7 ∨ g.tag.val = 8 := by
            have ht := g.tag.isLt
            interval_cases h : g.tag.val <;>
              simp [circuit_kind_gateIndex,gateKind,h] at hk ⊢ <;> split at hk <;> simp_all
          rcases htag with h6 | h7 | h8
          · have hedge : (circuit a b).edge (gateIndex g)
                (gateIndex (leftGate a b g.column)) = true := by
              rw [circuit_edge_gateIndex_iff]
              simpa [Connected,h6]
            have hp := IndexedCircuit.noPathLongerThan_child (C := circuit a b) hpath hedge
            rw [AdditionGapDescriptor.realize.eq_2, hk]
            simp only [ThresholdCircuit.eval]
            rw [show negChild a b g = leftGate a b g.column by simp [negChild,h6]]
            rw [ih (leftGate a b g.column) hp]
            exact (eval_neg_unique (circuit a b) input (gateIndex g)
              (gateIndex (leftGate a b g.column)) hk ((by
                obtain ⟨u,hu,huniq⟩ := (circuit_wellFormed a b).2.2.1 (gateIndex g) hk
                have heq := huniq (gateIndex (leftGate a b g.column)) hedge
                intro other
                constructor
                · intro ho
                  exact (huniq other ho).trans heq.symm
                · rintro rfl
                  exact hedge))).symm
          · have hedge : (circuit a b).edge (gateIndex g)
                (gateIndex (rightGate a b g.column)) = true := by
              rw [circuit_edge_gateIndex_iff]
              simpa [Connected,h7]
            have hp := IndexedCircuit.noPathLongerThan_child (C := circuit a b) hpath hedge
            rw [AdditionGapDescriptor.realize.eq_2, hk]
            simp only [ThresholdCircuit.eval]
            rw [show negChild a b g = rightGate a b g.column by simp [negChild,h7]]
            rw [ih (rightGate a b g.column) hp]
            exact (eval_neg_unique (circuit a b) input (gateIndex g)
              (gateIndex (rightGate a b g.column)) hk ((by
                obtain ⟨u,hu,huniq⟩ := (circuit_wellFormed a b).2.2.1 (gateIndex g) hk
                have heq := huniq (gateIndex (rightGate a b g.column)) hedge
                intro other
                constructor
                · intro ho
                  exact (huniq other ho).trans heq.symm
                · rintro rfl
                  exact hedge))).symm
          · have hedge : (circuit a b).edge (gateIndex g)
                (gateIndex (carryGate a b g.column)) = true := by
              rw [circuit_edge_gateIndex_iff]
              simpa [Connected,h8]
            have hp := IndexedCircuit.noPathLongerThan_child (C := circuit a b) hpath hedge
            rw [AdditionGapDescriptor.realize.eq_2, hk]
            simp only [ThresholdCircuit.eval]
            rw [show negChild a b g = carryGate a b g.column by simp [negChild,h8]]
            rw [ih (carryGate a b g.column) hp]
            exact (eval_neg_unique (circuit a b) input (gateIndex g)
              (gateIndex (carryGate a b g.column)) hk ((by
                obtain ⟨u,hu,huniq⟩ := (circuit_wellFormed a b).2.2.1 (gateIndex g) hk
                have heq := huniq (gateIndex (carryGate a b g.column)) hedge
                intro other
                constructor
                · intro ho
                  exact (huniq other ho).trans heq.symm
                · rintro rfl
                  exact hedge))).symm
      | threshold cutoff =>
          rw [AdditionGapDescriptor.realize.eq_2, hk]
          simp only
          let original : Fin (paddedGateCount cap) → ThresholdCircuit (a+b) := fun slot =>
            match h : decode (a := a) (b := b) slot with
            | none => .const false
            | some child => if (circuit a b).edge (gateIndex g) (gateIndex child) then
                AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
                  (.gate fuel child) else .const false
          let ch : Fin (circuit a b).gateCount → ThresholdCircuit (a+b) := fun child =>
            if (circuit a b).edge (gateIndex g) child then
              AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
                (.gate fuel (unrank child)) else .const false
          have hchildren : original = AdditionGapDescriptor.paddedChildren ch := by
            funext slot
            simp only [original,AdditionGapDescriptor.paddedChildren,
              AdditionGapDescriptor.decodeIndex,ch]
            cases hd : decode (a := a) (b := b) slot with
            | none => simp [hd]
            | some child =>
              simp only [hd,Option.map_some]
              by_cases hc : Connected {parent := g, child := child}
              · have hec := (circuit_edge_gateIndex_iff g child).mpr hc
                simp [hc,hec,gateIndex]
              · have hec : (circuit a b).edge (gateIndex g) (gateIndex child) = false := by
                  apply Bool.eq_false_iff.mpr
                  intro he
                  exact hc ((circuit_edge_gateIndex_iff g child).mp he)
                simp [hc,hec,gateIndex]
          change (ThresholdCircuit.threshold (paddedGateCount cap) cutoff original).eval input = _
          rw [hchildren, AdditionGapDescriptor.eval_threshold_padding hcap ch cutoff input]
          have he := (circuit a b).evaluation_isEvaluation input (gateIndex g)
          unfold IndexedCircuit.GateEquation at he
          rw [hk] at he
          rw [he]
          simp only [ThresholdCircuit.eval, IndexedCircuit.trueFanIn]
          congr 2
          apply Finset.sum_congr rfl
          intro child _
          cases hedge : (circuit a b).edge (gateIndex g) child with
          | false => simp [ch,hedge,ThresholdCircuit.eval]
          | true =>
              have hp := IndexedCircuit.noPathLongerThan_child (C := circuit a b) hpath hedge
              have hp' : (circuit a b).NoPathLongerThan fuel
                  (gateIndex (unrank child)) := by simpa [gateIndex] using hp
              have hi := ih (unrank child) hp'
              have hi' : (AdditionGapDescriptor.realize hcap (directSystem (a+b))
                  (directLeaf a b) (.gate fuel (unrank child))).eval input =
                  (circuit a b).evaluation input child := by
                simpa [gateIndex] using hi
              simp [ch,hedge,hi']

/-- The canonical padded source computes the selected full-adder output bit. -/
theorem eval_root {a b cap : Nat} (hcap : columns a b ≤ cap)
    (q : Fin (columns a b)) (input : Fin (a+b) → Bool) :
    (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
      (AdditionGapDescriptor.root a b cap _ q)).eval input =
      RV.Extensions.UniformTC0.Layout.AdditionArithmetic.boolSumBit
        (leftWord a b input) (rightWord a b input) q.val := by
  change (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
    (.gate 15 (outputGate a b q))).eval input = _
  rw [eval_realize_gate hcap (outputGate a b q) input
    (IndexedCircuit.noPathLongerThan_of_depthAtMost
      (C := circuit a b) (circuit_depthAtMost a b) (gateIndex (outputGate a b q)))]
  exact circuitAt_output_eq_boolSumBit a b input q


/-- Substituting environment-dependent operand bits preserves the exact sum-bit
semantics. This is the bridge consumed by packed polynomial families. -/
theorem eval_substituted_root {w a b cap : Nat} (hcap : columns a b ≤ cap)
    (q : Fin (columns a b)) (feed : Fin (a+b) → ThresholdCircuit w)
    (input : Fin w → Bool) :
    (ThresholdCircuit.subst feed
      (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
        (AdditionGapDescriptor.root a b cap _ q))).eval input =
      RV.Extensions.UniformTC0.Layout.AdditionArithmetic.boolSumBit
        (leftWord a b (fun i => (feed i).eval input))
        (rightWord a b (fun i => (feed i).eval input)) q.val := by
  rw [ThresholdCircuit.eval_subst]
  exact eval_root hcap q (fun i => (feed i).eval input)

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapSemantics
