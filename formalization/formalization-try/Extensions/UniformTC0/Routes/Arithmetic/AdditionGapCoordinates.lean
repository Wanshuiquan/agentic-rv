module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapSource

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapCoordinates

open RV.Extensions
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open AdditionGapDescriptor AdditionGapDescriptorQuery
open Machines.NumericExpression
noncomputable section

def pack (cap tag column source variant gap : Nat) : Nat :=
  ((((tag*cap+column)*cap+source)*4+variant)*cap+gap)

@[simp] theorem pack_gap (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) :
    pack cap tag column source variant gap % cap = gap := by
  simp [pack, Nat.add_mod, Nat.mod_eq_of_lt hgap]

theorem drop_gap (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) :
    pack cap tag column source variant gap / cap =
      (((tag*cap+column)*cap+source)*4+variant) := by
  simp [pack, Nat.add_div, Nat.mul_div_left, Nat.div_eq_of_lt hgap, hcap]
  exact Nat.mod_lt _ hcap

@[simp] theorem pack_variant (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) (hv : variant < 4) :
    (pack cap tag column source variant gap / cap) % 4 = variant := by
  rw [drop_gap cap tag column source variant gap hcap hgap]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hv]

theorem drop_variant (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) (hv : variant < 4) :
    pack cap tag column source variant gap / cap / 4 =
      ((tag*cap+column)*cap+source) := by
  rw [drop_gap cap tag column source variant gap hcap hgap]
  simp [Nat.add_div, Nat.div_eq_of_lt hv]
  exact Nat.mod_lt _ (by omega)

@[simp] theorem pack_source (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) (hv : variant < 4)
    (hs : source < cap) :
    (pack cap tag column source variant gap / cap / 4) % cap = source := by
  rw [drop_variant cap tag column source variant gap hcap hgap hv]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hs]

theorem drop_source (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) (hv : variant < 4)
    (hs : source < cap) :
    pack cap tag column source variant gap / cap / 4 / cap = tag*cap+column := by
  rw [drop_variant cap tag column source variant gap hcap hgap hv]
  simp [Nat.add_div, Nat.mul_div_left, Nat.div_eq_of_lt hs, hcap]
  exact Nat.mod_lt _ hcap

@[simp] theorem pack_column (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) (hv : variant < 4)
    (hs : source < cap) (hc : column < cap) :
    (pack cap tag column source variant gap / cap / 4 / cap) % cap = column := by
  rw [drop_source cap tag column source variant gap hcap hgap hv hs]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hc]

@[simp] theorem pack_tag (cap tag column source variant gap : Nat)
    (hcap : 0 < cap) (hgap : gap < cap) (hv : variant < 4)
    (hs : source < cap) (hc : column < cap) :
    pack cap tag column source variant gap / cap / 4 / cap / cap = tag := by
  rw [drop_source cap tag column source variant gap hcap hgap hv hs]
  simp [Nat.add_div, Nat.mul_div_left, Nat.div_eq_of_lt hc, hcap]
  exact Nat.mod_lt _ hcap

private theorem gap_lt_cap {a b cap : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) : truncatedGap g.column.val g.source.val < cap :=
  lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le g.column.isLt hcap)

@[simp] theorem evaluate_cGap {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate cGap (ofGate level fuel parent, (encode hcap child).val) =
      truncatedGap child.column.val child.source.val := by
  simp [childEnv, Environment.evaluate, Expr.eval, cGap, fields, ofGate,
    encode, paddedEquiv_val, embed, hpow]
  change pack (2^level) child.tag.val child.column.val child.source.val child.variant.val
    (truncatedGap child.column.val child.source.val) % (2^level) = _
  exact pack_gap _ _ _ _ _ _ (by positivity) (by simpa [← hpow] using gap_lt_cap hcap child)

@[simp] theorem evaluate_cVariant {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate cVariant (ofGate level fuel parent, (encode hcap child).val) =
      child.variant.val := by
  simp [childEnv, Environment.evaluate, Expr.eval, cVariant, cAfterGap, fields, ofGate,
    encode, paddedEquiv_val, embed, hpow]
  change (pack (2^level) child.tag.val child.column.val child.source.val child.variant.val
    (truncatedGap child.column.val child.source.val) / (2^level)) % 4 = _
  exact pack_variant _ _ _ _ _ _ (by positivity)
    (by simpa [← hpow] using gap_lt_cap hcap child) child.variant.isLt

@[simp] theorem evaluate_cSource {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate cSource (ofGate level fuel parent, (encode hcap child).val) =
      child.source.val := by
  simp [childEnv, Environment.evaluate, Expr.eval, cSource, cAfterVariant, cAfterGap,
    fields, ofGate, encode, paddedEquiv_val, embed, hpow]
  change (pack (2^level) child.tag.val child.column.val child.source.val child.variant.val
    (truncatedGap child.column.val child.source.val) / (2^level) / 4) % (2^level) = _
  exact pack_source _ _ _ _ _ _ (by positivity)
    (by simpa [← hpow] using gap_lt_cap hcap child) child.variant.isLt
    (by simpa [← hpow] using lt_of_lt_of_le child.source.isLt hcap)

@[simp] theorem evaluate_cColumn {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate cColumn (ofGate level fuel parent, (encode hcap child).val) =
      child.column.val := by
  simp [childEnv, Environment.evaluate, Expr.eval, cColumn, cAfterSource, cAfterVariant,
    cAfterGap, fields, ofGate, encode, paddedEquiv_val, embed, hpow]
  change (pack (2^level) child.tag.val child.column.val child.source.val child.variant.val
    (truncatedGap child.column.val child.source.val) / (2^level) / 4 / (2^level)) % (2^level) = _
  exact pack_column _ _ _ _ _ _ (by positivity)
    (by simpa [← hpow] using gap_lt_cap hcap child) child.variant.isLt
    (by simpa [← hpow] using lt_of_lt_of_le child.source.isLt hcap)
    (by simpa [← hpow] using lt_of_lt_of_le child.column.isLt hcap)

@[simp] theorem evaluate_cTag {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate cTag (ofGate level fuel parent, (encode hcap child).val) = child.tag.val := by
  simp [childEnv, Environment.evaluate, Expr.eval, cTag, cAfterSource, cAfterVariant,
    cAfterGap, fields, ofGate, encode, paddedEquiv_val, embed, hpow]
  change pack (2^level) child.tag.val child.column.val child.source.val child.variant.val
    (truncatedGap child.column.val child.source.val) / (2^level) / 4 /
      (2^level) / (2^level) = _
  exact pack_tag _ _ _ _ _ _ (by positivity)
    (by simpa [← hpow] using gap_lt_cap hcap child) child.variant.isLt
    (by simpa [← hpow] using lt_of_lt_of_le child.source.isLt hcap)
    (by simpa [← hpow] using lt_of_lt_of_le child.column.isLt hcap)

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapCoordinates
