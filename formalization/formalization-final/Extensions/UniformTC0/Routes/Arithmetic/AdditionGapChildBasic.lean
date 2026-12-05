module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapCoordinates

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
open RV.Extensions Machines.NumericExpression AdditionGapDescriptor AdditionGapCoordinates
open RV.Extensions.UniformTC0.Layout.AdditionSpec
noncomputable section
set_option backward.isDefEq.respectTransparency false

@[simp] theorem child_leftWidth (s : State) (i : Nat) : (child s i).leftWidth = s.leftWidth := rfl
@[simp] theorem child_rightWidth (s : State) (i : Nat) : (child s i).rightWidth = s.rightWidth := rfl
@[simp] theorem child_value (s : State) (i : Nat) : (child s i).value = 0 := rfl

theorem evaluate_cNegTag_ofGate {a b : Nat} (level fuel slot : Nat) (p : Gate a b) :
    childEnv.evaluate cNegTag (ofGate level fuel p,slot) =
      if p.tag.val = 6 then 1 else if p.tag.val = 7 then 1 else if p.tag.val = 8 then 1 else 0 := by
  rfl

private theorem evalEq (a b y z : CE) (q : State × Nat) :
    childEnv.evaluate (eqE a b y z) q =
      if childEnv.evaluate a q = childEnv.evaluate b q then
        childEnv.evaluate y q else childEnv.evaluate z q := rfl
private theorem evalLit (j : Nat) (q : State × Nat) :
    childEnv.evaluate (.literal j : CE) q = j := rfl
private theorem evalLt (a b y z : CE) (q : State × Nat) :
    childEnv.evaluate (ltE a b y z) q =
      if childEnv.evaluate a q < childEnv.evaluate b q then
        childEnv.evaluate y q else childEnv.evaluate z q := rfl
private theorem evalAdd (a b : CE) (q : State × Nat) :
    childEnv.evaluate (.add a b) q = childEnv.evaluate a q + childEnv.evaluate b q := rfl
private theorem evalTag (s : State) (j : Nat) :
    childEnv.evaluate (.field 5 : CE) (s,j) = s.tag := rfl
private theorem evalColumn (s : State) (j : Nat) :
    childEnv.evaluate (.field 6 : CE) (s,j) = s.column := rfl
private theorem evalPred (s : State) (j : Nat) :
    childEnv.evaluate (.predecessor (.field 4) : CE) (s,j) = s.fuel-1 := rfl

theorem child_neg {a b level fuel slot : Nat} (p : Gate a b)
    (h : p.tag.val = 6 ∨ p.tag.val = 7 ∨ p.tag.val = 8) :
    child (ofGate level (fuel+1) p) slot = ofGate level fuel (negChild a b p) := by
  have hn : childEnv.evaluate cNegTag (ofGate level (fuel+1) p,slot) = 1 := by
    rw [evaluate_cNegTag_ofGate]
    rcases h with h | h | h <;> simp [h]
  apply State.ext <;>
    simp only [child,nextStage,nextTag,nextColumn,nextSource,nextVariant,nextGap,
      evalEq,evalLit,evalTag,evalColumn,evalPred,hn]
  all_goals simp only [ofGate,Nat.add_sub_cancel_right]
  all_goals rcases h with h | h | h
  all_goals simp [negChild,h,leftGate,rightGate,carryGate,mkGate,truncatedGap,zeroColumn,zeroVariant]

theorem padded_cGap {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (g : PaddedGate cap) :
    childEnv.evaluate cGap (ofGate level fuel p,(paddedEquiv g).val) = g.gap.val := by
  simp [childEnv,Environment.evaluate,Expr.eval,cGap,fields,ofGate,paddedEquiv_val,←hpow]
  change pack cap g.tag.val g.column.val g.source.val g.variant.val g.gap.val % cap = _
  exact pack_gap _ _ _ _ _ _ (by rw [hpow]; positivity) g.gap.isLt

theorem padded_cVariant {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (g : PaddedGate cap) :
    childEnv.evaluate cVariant (ofGate level fuel p,(paddedEquiv g).val) = g.variant.val := by
  simp [childEnv,Environment.evaluate,Expr.eval,cVariant,cAfterGap,fields,ofGate,paddedEquiv_val,←hpow]
  change pack cap g.tag.val g.column.val g.source.val g.variant.val g.gap.val / cap % 4 = _
  exact pack_variant _ _ _ _ _ _ (by rw [hpow]; positivity) g.gap.isLt g.variant.isLt

theorem padded_cSource {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (g : PaddedGate cap) :
    childEnv.evaluate cSource (ofGate level fuel p,(paddedEquiv g).val) = g.source.val := by
  simp [childEnv,Environment.evaluate,Expr.eval,cSource,cAfterVariant,cAfterGap,
    fields,ofGate,paddedEquiv_val,←hpow]
  change pack cap g.tag.val g.column.val g.source.val g.variant.val g.gap.val / cap / 4 % cap = _
  exact pack_source _ _ _ _ _ _ (by rw [hpow]; positivity) g.gap.isLt g.variant.isLt g.source.isLt

theorem padded_cColumn {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (g : PaddedGate cap) :
    childEnv.evaluate cColumn (ofGate level fuel p,(paddedEquiv g).val) = g.column.val := by
  simp [childEnv,Environment.evaluate,Expr.eval,cColumn,cAfterSource,cAfterVariant,cAfterGap,
    fields,ofGate,paddedEquiv_val,←hpow]
  change pack cap g.tag.val g.column.val g.source.val g.variant.val g.gap.val / cap / 4 / cap % cap = _
  exact pack_column _ _ _ _ _ _ (by rw [hpow]; positivity)
    g.gap.isLt g.variant.isLt g.source.isLt g.column.isLt

theorem padded_cTag {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (g : PaddedGate cap) :
    childEnv.evaluate cTag (ofGate level fuel p,(paddedEquiv g).val) = g.tag.val := by
  simp [childEnv,Environment.evaluate,Expr.eval,cTag,cAfterSource,cAfterVariant,cAfterGap,
    fields,ofGate,paddedEquiv_val,←hpow]
  change pack cap g.tag.val g.column.val g.source.val g.variant.val g.gap.val / cap / 4 / cap / cap = _
  exact pack_tag _ _ _ _ _ _ (by rw [hpow]; positivity)
    g.gap.isLt g.variant.isLt g.source.isLt g.column.isLt

 theorem padded_cColumns {a b cap level fuel : Nat} (p : Gate a b) (g : PaddedGate cap) :
    childEnv.evaluate cColumns (ofGate level fuel p,(paddedEquiv g).val) = columns a b := by
  change (if a < b then b+1 else a+1) = max a b+1
  by_cases h : a < b
  · simp [h,max_eq_right (Nat.le_of_lt h)]
  · simp [h,max_eq_left (Nat.le_of_not_gt h)]

 theorem padded_cValid {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (g : PaddedGate cap) :
    childEnv.evaluate cValid (ofGate level fuel p,(paddedEquiv g).val) =
      if g.column.val < columns a b then
        if g.source.val < columns a b then if validGap g then 1 else 0 else 0 else 0 := by
  simp only [cValid,cValidGap,evalEq,evalLt,evalLit,evalAdd,
    padded_cTag hpow,padded_cColumn hpow,padded_cSource hpow,padded_cGap hpow,
    padded_cColumns,g.tag.isLt,ite_true]
  by_cases h : g.source.val < g.column.val <;> simp [validGap,h]

 theorem evaluate_cValid_none {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (i : Fin (paddedGateCount cap)) (hi : decode (a := a) (b := b) i = none) :
    childEnv.evaluate cValid (ofGate level fuel p,i.val) = 0 := by
  let g := paddedEquiv.symm i
  have hg : paddedEquiv g = i := paddedEquiv.apply_symm_apply i
  have hi' : decode (a := a) (b := b) (paddedEquiv g) = none := by rw [hg]; exact hi
  rw [← hg,padded_cValid hpow p g]
  by_cases hc : g.column.val < columns a b
  · by_cases hs : g.source.val < columns a b
    · by_cases hv : validGap g = true
      · simp [decode,hc,hs,hv] at hi'
      · simp [hc,hs,hv]
    · simp [hc,hs]
  · simp [hc]

 theorem child_decode_none {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (p : Gate a b) (i : Fin (paddedGateCount cap)) (hi : decode (a := a) (b := b) i = none)
    (h6 : p.tag.val ≠ 6) (h7 : p.tag.val ≠ 7) (h8 : p.tag.val ≠ 8) :
    (child (ofGate level (fuel+1) p) i.val).stage = 2 := by
  have hn : childEnv.evaluate cNegTag (ofGate level (fuel+1) p,i.val) = 0 := by
    rw [evaluate_cNegTag_ofGate]
    simp [h6,h7,h8]
  have hv := evaluate_cValid_none hpow p i hi (fuel := fuel+1)
  simp only [child,nextStage,evalEq,evalLit,hn,hv]
  rfl

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
