import Emit
import NumericLower
import LiaPhillyModels

/-! Emit the affine scaling, period, and checked-LCM specifications from their
Lean definitions and the statements proved in `LiaPhillyModels`. -/

namespace LeanVerus.LiaPhilly

open Lean Meta
open LeanVerus.Numeric

private def intType : Expr := mkConst ``Int
private def cmpType : Expr := mkConst ``CRV.CmpOp

private partial def render (scope : Scope) (raw : Expr) : MetaM Numeric.Term :=
  translateWith (fun _ emit e => do
    let args := e.getAppArgs
    if e.isAppOfArity ``CRV.CmpOp.eval 6 then
      unless ← isDefEq args[0]! intType do throwError "expected integer comparison: {e}"
      let canonical ← mkAppM ``CRV.CmpOp.eval (args.extract 3 6)
      unless ← isDefEq e canonical do throwError "nonstandard integer comparison instance: {e}"
      let actuals ← (args.extract 3 6).mapM fun a => do return (← emit a).code
      return some ⟨"cmp_eval_int_spec(" ++ String.intercalate ", " actuals.toList ++ ")", 100⟩
    if e.isAppOfArity ``CRV.CmpOp.rev 1 then
      return some ⟨(← emit args[0]!).atPrec 90 ++ ".rev_spec()", 90⟩
    if e.isAppOfArity ``scaled_cmp_flip_spec 2 then
      return some ⟨"scaled_cmp_flip_spec(" ++ (← emit args[0]!).code ++ ", " ++ (← emit args[1]!).code ++ ")", 100⟩
    if e.isAppOfArity ``positive_common_multiple 3 then
      let emitted ← args.mapM fun a => do return (← emit a).code
      return some ⟨"positive_common_multiple(" ++ String.intercalate ", " emitted.toList ++ ")", 100⟩
    if e.isAppOfArity ``Decidable.decide 2 then return some (← emit args[0]!)
    if e.isConstOf ``Bool.true then return some ⟨"true", 100⟩
    if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
      return some (← emit args[1]!)
    if e.isAppOfArity ``ite 5 then
      unless (← isDefEq (← inferType e) intType) || (← isDefEq (← inferType e) cmpType) do
        throwError "unsupported affine conditional: {e}"
      let pred ← emit args[1]!
      let yes ← emit args[3]!
      let no ← emit args[4]!
      return some ⟨"if " ++ pred.code ++ " { " ++ yes.code ++ " } else { " ++ no.code ++ " }", 1⟩
    if e.isForall then
      forallTelescope e fun xs body => do
        unless xs.size == 2 do throwError "expected a common-multiple universal: {e}"
        let k := xs[0]!
        requireType k intType
        let hyp ← inferType xs[1]!
        unless hyp.isAppOfArity ``positive_common_multiple 3 && hyp.getAppArgs[0]! == k do
          throwError "expected common-multiple hypothesis: {hyp}"
        let child := (k.fvarId!, "k") :: scope
        let hyp ← render child hyp
        let result ← render child body
        return some ⟨"(forall|k: int| #[trigger] " ++ hyp.code ++ " ==> " ++ result.code ++ ")", 100⟩
    else if e.isAppOfArity ``Exists 2 then
      lambdaTelescope args[1]! fun xs body => do
        unless xs.size == 1 && body.isAppOfArity ``And 2 do
          throwError "expected a common-multiple existential: {e}"
        let k := xs[0]!
        requireType k intType
        let ys := body.getAppArgs
        unless ys[1]!.isAppOfArity ``positive_common_multiple 3 && ys[1]!.getAppArgs[0]! == k do
          throwError "expected common-multiple witness predicate: {ys[1]!}"
        let child := (k.fvarId!, "k") :: scope
        let lhs ← render child ys[0]!
        let rhs ← render child ys[1]!
        return some ⟨"(exists|k: int|\n            " ++ lhs.code ++ " && #[trigger] " ++ rhs.code ++ ")", 100⟩
    else
      return none) scope raw

private def renderPre (scope : Scope) (e : Expr) : MetaM String := do
  if e.isAppOfArity ``Iff 2 then
    let args := e.getAppArgs
    return (← render scope args[0]!).atPrec 85 ++ " <==> " ++ (← render scope args[1]!).atPrec 85
  return (← render scope e).code

private def emitProof (decl : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo decl).type fun xs body => do
    let mut scope : Scope := []
    let mut params : Array String := #[]
    let mut pre : Array String := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then pre := pre.push (← renderPre scope t)
      else
        let name ← requireVarName (← x.fvarId!.getDecl).userName
        let ty ← if ← isDefEq t intType then pure "int"
          else if ← isDefEq t cmpType then pure "CmpOp"
          else throwError "unsupported affine proof parameter: {t}"
        scope := scope ++ [(x.fvarId!, name)]
        params := params.push (name ++ ": " ++ ty)
    let post := (← render scope body).code
    let name := decl.getString!
    let argText := String.intercalate ", " params.toList
    let multiline := params.size > 4
    let header := "pub proof fn " ++ name ++ (if multiline then "(\n    " else "(") ++ argText ++
      (if multiline then ",\n)" else ")")
    LeanVerus.emit "lia_rqc_philly" "" name "proof" decl.toString
      (header ++ contract "requires" pre ++ contract "ensures" #[post])

private def emitSpecs : MetaM Unit := do
  let flip ← withBody ``scaled_cmp_flip_spec ["coeff_neg", "op"] render
  LeanVerus.emit "lia_rqc_philly" "" "scaled_cmp_flip_spec" "spec" (``scaled_cmp_flip_spec).toString
    ("pub open spec fn scaled_cmp_flip_spec(coeff_neg: bool, op: CmpOp) -> CmpOp {\n    " ++ flip.code ++ "\n}")
  let pcm ← withBody ``positive_common_multiple ["value", "a", "b"] render
  LeanVerus.emit "lia_rqc_philly" "" "positive_common_multiple" "spec" (``positive_common_multiple).toString
    ("pub open spec fn positive_common_multiple(value: int, a: int, b: int) -> bool {\n    " ++ pcm.code ++ "\n}")
  -- This bound is a Rust resource policy, separate from the semantics of
  -- sampling with the mathematical period.
  let cap ← withBody ``period_within_budget ["period", "16_384"] render
  LeanVerus.emit "lia_rqc_philly" "" "period_within_budget_spec" "spec" (``period_within_budget).toString
    ("pub open spec fn period_within_budget_spec(period: usize) -> bool {\n    " ++ cap.code ++ "\n}")
  let candidate ← withBody ``least_multiple ["a", "b", "lcm as int"] render
  let skipped ← withBody ``no_representable_multiple ["a", "b", "usize::MAX as int"] render
  let body := "    match res {\n        Some(lcm) => " ++ candidate.code.replace " && " "\n            && " ++
    ",\n        None => " ++ skipped.code ++ ",\n    }"
  LeanVerus.emit "lia_rqc_philly" "" "checked_lcm_u128_spec" "spec" (``least_multiple).toString
    ("pub open spec fn checked_lcm_u128_spec(a: int, b: int, res: Option<usize>) -> bool {\n" ++ body ++ "\n}")

run_meta do
  let proofs := [``lemma_scaled_cmp_pos, ``lemma_scaled_cmp_neg,
    ``lemma_scaled_cmp_unit_reconstruct, ``lemma_scaled_congr_unit_reconstruct,
    ``lemma_period_multiple_mod_invariant, ``lemma_unit_cut_order_invariant]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in proofs ++ [``least_multiple_unique, ``no_representable_multiple_iff] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitSpecs
  proofs.forM emitProof

end LeanVerus.LiaPhilly
