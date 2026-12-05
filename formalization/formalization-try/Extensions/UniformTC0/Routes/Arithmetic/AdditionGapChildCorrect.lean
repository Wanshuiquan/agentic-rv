module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapChildBasic
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapEdgeCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
open RV.Extensions Machines.NumericExpression AdditionGapDescriptor AdditionGapCoordinates
open RV.Extensions.UniformTC0.Layout.AdditionSpec
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

@[simp] theorem evaluate_child_predecessor (s : State) (i : Nat) :
    childEnv.evaluate (.predecessor (.field 4) : CE) (s,i) = s.fuel-1 := rfl

theorem child_encode {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (p g : Gate a b)
    (h6 : p.tag.val ≠ 6) (h7 : p.tag.val ≠ 7) (h8 : p.tag.val ≠ 8) :
    child (ofGate level (fuel+1) p) (encode hcap g).val =
      ⟨level,a,b,if Connected ⟨p,g⟩ then 0 else 2,fuel,g.tag.val,g.column.val,
        g.source.val,g.variant.val,truncatedGap g.column.val g.source.val,0⟩ := by
  classical
  have hn : childEnv.evaluate cNegTag (ofGate level (fuel+1) p,(encode hcap g).val) = 0 := by
    rw [evaluate_cNegTag_ofGate]
    simp [h6,h7,h8]
  have hv := evaluate_cValid_encode hpow hcap p g (fuel := fuel+1)
  have he := evaluate_edgeBit_encode hpow hcap p g (fuel := fuel+1)
  apply State.ext <;>
    simp only [child,nextStage,nextTag,nextColumn,nextSource,nextVariant,nextGap,
      evaluate_eqE,evaluate_literal,hn,hv,he,connectedBit,
      evaluate_cTag hpow hcap,evaluate_cColumn hpow hcap,
      evaluate_cSource hpow hcap,evaluate_cVariant hpow hcap,evaluate_cGap hpow hcap,
      evaluate_child_predecessor]
  all_goals simp [ofGate,Nat.add_sub_cancel_right]

theorem child_encode_connected {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (p g : Gate a b)
    (h6 : p.tag.val ≠ 6) (h7 : p.tag.val ≠ 7) (h8 : p.tag.val ≠ 8)
    (h : Connected ⟨p,g⟩) :
    child (ofGate level (fuel+1) p) (encode hcap g).val = ofGate level fuel g := by
  rw [child_encode hpow hcap p g h6 h7 h8]
  simp [h,ofGate]

theorem child_encode_disconnected {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (p g : Gate a b)
    (h6 : p.tag.val ≠ 6) (h7 : p.tag.val ≠ 7) (h8 : p.tag.val ≠ 8)
    (h : ¬ Connected ⟨p,g⟩) :
    (child (ofGate level (fuel+1) p) (encode hcap g).val).stage = 2 := by
  rw [child_encode hpow hcap p g h6 h7 h8]
  simp [h]

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
