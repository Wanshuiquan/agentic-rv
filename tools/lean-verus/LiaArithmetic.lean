import CrvBlock5.LiaSignSplit
import Emit
import NumericLower

/-! Transform positive integer floor and ceiling, comparison reversal, and
LIA sign-split correctness statements into their existing Rust interfaces. -/

namespace LeanVerus.LiaArithmetic

open Lean Meta
open LeanVerus.Numeric

theorem floor_div_pos_contract (b d q : Int) (hd : d > 0) (hq : q = CRV.floorDivPos b d) :
    d * q ≤ b ∧ b < d * (q + 1) := by
  subst q
  exact ⟨(CRV.mul_le_iff_le_floorDivPos hd).mpr le_rfl,
    lt_of_not_ge fun h => by
      have := (CRV.mul_le_iff_le_floorDivPos hd).mp h
      omega⟩

theorem ceil_div_pos_contract (b d q : Int) (hd : d > 0) (hq : q = CRV.ceilDivPos b d) :
    d * (q - 1) < b ∧ b ≤ d * q := by
  subst q
  exact ⟨lt_of_not_ge fun h => by
      have := (CRV.le_mul_iff_ceilDivPos_le hd).mp h
      omega,
    (CRV.le_mul_iff_ceilDivPos_le hd).mpr le_rfl⟩

private theorem floor_pair_unique {b d q r : Int} (hd : d > 0)
    (hdiv : b = d * q + r) (hr : 0 ≤ r ∧ r < d) :
    b / d = q ∧ b % d = r :=
  (Int.ediv_emod_unique hd).mpr ⟨by omega, hr⟩

theorem lemma_floor_div_pos_iff (b d q r z : Int)
    (hd : d > 0) (hdiv : b = d * q + r) (hr : 0 ≤ r ∧ r < d) :
    (d * z ≤ b) ↔ (z ≤ q) := by
  have he := (floor_pair_unique hd hdiv hr).1
  simpa [CRV.floorDivPos, he] using (CRV.mul_le_iff_le_floorDivPos (b := b) (z := z) hd)

theorem lemma_ceil_div_pos_iff (b d q_neg r_neg z : Int)
    (hd : d > 0) (hdiv : -b = d * q_neg + r_neg) (hr : 0 ≤ r_neg ∧ r_neg < d) :
    (b ≤ d * z) ↔ (-q_neg ≤ z) := by
  have he := (floor_pair_unique hd hdiv hr).1
  simpa [CRV.ceilDivPos, he] using (CRV.le_mul_iff_ceilDivPos_le (b := b) (z := z) hd)

theorem lemma_pos_mul_eq_iff (b d q r z : Int)
    (hd : d > 0) (hdiv : b = d * q + r) (hr : 0 ≤ r ∧ r < d) :
    (d * z = b) ↔ (r = 0 ∧ z = q) := by
  have ⟨hq, hm⟩ := floor_pair_unique hd hdiv hr
  simpa [hq, hm] using (CRV.mul_eq_iff_divisible_pos (s := b) (z := z) hd)

theorem lemma_cmp_neg_flip (a b z : Int) (op : CRV.CmpOp) (_ha : a < 0) :
    op.rev.eval ((-a) * z) (-b) ↔ op.eval (a * z) b := by
  cases op <;> simp [CRV.CmpOp.rev, CRV.CmpOp.eval]

private def boundCut (a : CRV.LiaSplitBound) : Int := a.cutOf.getD 0

/-- Two bounds denoting the same integer predicate have the same constructor
and cut. Checking each cut and its immediate neighbors separates the cases. -/
theorem liaSplitBound_ext (a b : CRV.LiaSplitBound)
    (h : ∀ z, a.holds z ↔ b.holds z) : a = b := by
  let c := boundCut a
  let d := boundCut b
  have hc := h c
  have hc1 := h (c - 1)
  have hc2 := h (c + 1)
  have hd := h d
  have hd1 := h (d - 1)
  have hd2 := h (d + 1)
  clear h
  cases a <;> cases b <;>
    simp_all [c, d, boundCut, CRV.LiaSplitBound.cutOf, CRV.LiaSplitBound.holds] <;> omega

theorem lia_sign_split_result_iff (a b : Int) (op : CRV.CmpOp) (r : CRV.LiaSplitBound) :
    (∀ z, r.holds z ↔ op.eval (a * z) b) ↔ r = CRV.liaSignSplit a b op := by
  constructor
  · intro h
    exact liaSplitBound_ext _ _ fun z => (h z).trans (CRV.liaSignSplit_sound a b op z).symm
  · rintro rfl
    exact CRV.liaSignSplit_sound a b op

private def intType : Expr := mkConst ``Int
private def cmpType : Expr := mkConst ``CRV.CmpOp

private def lowerLia : Extension := fun _ emit e => do
  let args := e.getAppArgs
  if e.isAppOfArity ``CRV.floorDivPos 2 || e.isAppOfArity ``CRV.ceilDivPos 2 then
    -- The definitions are nonrecursive, so one unfolding exposes integer /.
    return some (← emit (← unfoldDefinition e))
  if e.isAppOfArity ``CRV.CmpOp.rev 1 then
    let x ← emit args[0]!
    return some ⟨x.atPrec 90 ++ ".rev_spec()", 90⟩
  if e.isAppOfArity ``CRV.CmpOp.eval 6 then
    unless ← isDefEq args[0]! intType do throwError "expected integer comparison: {e}"
    let canonical ← mkAppM ``CRV.CmpOp.eval (args.extract 3 6)
    unless ← isDefEq e canonical do throwError "nonstandard integer comparison instance: {e}"
    let actuals ← (args.extract 3 6).mapM fun a => do return (← emit a).code
    return some ⟨"cmp_eval_int_spec(" ++ String.intercalate ", " actuals.toList ++ ")", 100⟩
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
    return some (← emit args[1]!)
  return none

private def renderLia := translateWith lowerLia

private def splitConjunction (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then e.getAppArgs else #[e]

private def emitDivision (name : String) (decl source : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo decl).type fun xs body => do
    unless xs.size == 5 do throwError "unexpected division correctness statement: {decl}"
    let scope : Scope := [(xs[0]!.fvarId!, "b.view_int()"), (xs[1]!.fvarId!, "d.view_int()"),
      (xs[2]!.fvarId!, "res.view_int()")]
    let head ← renderLia scope (← inferType xs[3]!)
    let eq ← renderLia scope (← inferType xs[4]!)
    let post ← (splitConjunction body).mapM fun e => do return (← renderLia scope e).code
    let header := "pub fn " ++ name ++ "(b: &ExactInt, d: &ExactInt) -> (res: ExactInt)"
    LeanVerus.emit "lia_rqc" "" name "exec" source.toString
      (header ++ contract "requires" #[head.code] ++ contract "ensures" (#[eq.code] ++ post))

private def emitProof (decl : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo decl).type fun xs body => do
    let mut scope : Scope := []
    let mut args := #[]
    let mut pre := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then pre := pre.push (← renderLia scope t).code
      else
        let rustTy ←
          if ← isDefEq t intType then pure "int"
          else if ← isDefEq t cmpType then pure "CmpOp"
          else throwError "unsupported LIA lemma parameter {x} : {t}"
        let name ← requireVarName (← x.fvarId!.getDecl).userName
        scope := scope ++ [(x.fvarId!, name)]
        args := args.push (name ++ ": " ++ rustTy)
    unless body.isAppOfArity ``Iff 2 do throwError "expected an equivalence for {decl}"
    let sides := body.getAppArgs
    let lhs ← renderLia scope sides[0]!
    let rhs ← renderLia scope sides[1]!
    let post := lhs.atPrec 85 ++ " <==> " ++ rhs.atPrec 85
    let name := decl.getString!
    let header := "pub proof fn " ++ name ++ "(" ++ String.intercalate ", " args.toList ++ ")"
    LeanVerus.emit "lia_rqc" "" name "proof" decl.toString
      (header ++ contract "requires" pre ++ contract "ensures" #[post])

private def holdsCases : List (Name × (String × String)) := [
  (``CRV.LiaSplitBound.guard, ("Guard", "b")), (``CRV.LiaSplitBound.lower, ("Lower", "l")),
  (``CRV.LiaSplitBound.upper, ("Upper", "u")), (``CRV.LiaSplitBound.exact, ("Exact", "c")),
  (``CRV.LiaSplitBound.neq, ("Neq", "c"))]

private def emitHolds : MetaM Unit := do
  let decl := ``CRV.LiaSplitBound.holds
  let .inductInfo ty ← getConstInfo ``CRV.LiaSplitBound | failure
  unless ty.ctors == holdsCases.map Prod.fst do throwError "LIA constructors do not match the Rust view"
  let some eqs ← getEqnsFor? decl | throwError "missing equations for LIA result interpretation"
  let mut seen : List Name := []
  let mut arms := ""
  for eq in eqs do
    let (ctor, arm) ← forallTelescope (← getConstInfo eq).type fun xs body => do
      unless xs.size == 2 && body.isAppOfArity ``Eq 3 do
        throwError "expected equation for LIA result interpretation: {body}"
      let args := body.getAppArgs
      let lhs := args[1]!
      unless lhs.isAppOfArity decl 2 do throwError "expected holds application in LIA interpretation: {lhs}"
      let lhsArgs := lhs.getAppArgs
      let pattern := lhsArgs[0]!
      let z := lhsArgs[1]!
      let some ctor := pattern.getAppFn.constName? | throwError "expected LIA bound constructor: {pattern}"
      let some (rustVariant, binding) := holdsCases.lookup ctor | throwError "unknown LIA bound constructor: {ctor}"
      let payload := pattern.getAppArgs.back!
      unless pattern.getAppNumArgs == 1 && xs.contains z && xs.contains payload && z != payload do
        throwError "unsupported LIA interpretation binders: {lhs}"
      let isGuard := ctor == ``CRV.LiaSplitBound.guard
      requireType z intType
      requireType payload (if isGuard then mkConst ``Bool else intType)
      let view := binding ++ if isGuard then "" else ".view_int()"
      let scope : Scope := [(z.fvarId!, "z"), (payload.fvarId!, view)]
      let term ← renderLia scope args[2]!
      return (ctor, "        LiaSplitBound::" ++ rustVariant ++ "(" ++ binding ++ ") => " ++ term.code ++ ",\n")
    if seen.contains ctor then throwError "duplicate LIA interpretation equation for {ctor}"
    seen := seen ++ [ctor]
    arms := arms ++ arm
  unless seen == ty.ctors do throwError "missing or reordered LIA interpretation equations"
  let code := "pub open spec fn holds_int_spec(&self, z: int) -> bool {\n" ++
    "    match *self {\n" ++ arms ++ "    }\n}"
  LeanVerus.emit "lia_rqc" "LiaSplitBound" "holds_int_spec" "spec" decl.toString code

private def emitSignSplit : MetaM Unit := do
  let decl := ``CRV.liaSignSplit_sound
  forallTelescope (← getConstInfo decl).type fun xs body => do
    unless xs.size == 4 && body.isAppOfArity ``Iff 2 do
      throwError "unsupported sign-split soundness statement: {body}"
    let lhs := body.getAppArgs[0]!
    unless lhs.isAppOfArity ``CRV.LiaSplitBound.holds 2 do throwError "expected sign-split result interpretation"
    let lhsArgs := lhs.getAppArgs
    let result := lhsArgs[0]!
    unless result.isAppOfArity ``CRV.liaSignSplit 3 && result.getAppArgs == xs.extract 0 3
        && lhsArgs[1]! == xs[3]! do
      throwError "expected sign-split correctness for the declared function and inputs"
    let scope : Scope := [(xs[0]!.fvarId!, "a.view_int()"), (xs[1]!.fvarId!, "b.view_int()"),
      (xs[2]!.fvarId!, "op"), (xs[3]!.fvarId!, "z")]
    let rhs ← renderLia scope body.getAppArgs[1]!
    let header := "pub fn lia_sign_split_bound(a: &ExactInt, b: &ExactInt, op: CmpOp) -> (res: LiaSplitBound)"
    LeanVerus.emit "lia_rqc" "" "lia_sign_split_bound" "exec" decl.toString
      (header ++ contract "ensures" #["forall|z: int| (#[trigger] res.holds_int_spec(z)) <==> " ++ rhs.code])

run_meta do
  let proofs := [``lemma_floor_div_pos_iff, ``lemma_ceil_div_pos_iff,
    ``lemma_pos_mul_eq_iff, ``lemma_cmp_neg_flip]
  let audited := proofs ++ [``floor_div_pos_contract, ``ceil_div_pos_contract, ``CRV.liaSignSplit_sound,
    ``liaSplitBound_ext, ``lia_sign_split_result_iff]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in audited do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitDivision "floor_div_pos" ``floor_div_pos_contract ``CRV.floorDivPos
  emitDivision "ceil_div_pos" ``ceil_div_pos_contract ``CRV.ceilDivPos
  proofs.forM emitProof
  emitHolds
  emitSignSplit

end LeanVerus.LiaArithmetic
