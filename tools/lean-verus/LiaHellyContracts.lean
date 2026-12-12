import CrvBlock5.LiaHelly
import Emit
import NumericLower

/-! Specifications for discrete Helly evaluation and whether it probes excluded
values. The probe flag describes the control path that scans exclusions,
independently of operand bit lengths, elapsed time and other loop work. -/

namespace LeanVerus.LiaHelly

open Lean Meta
open LeanVerus.Numeric

def containsInt (xs : List Int) (x : Int) : Prop := x ∈ xs

theorem containsInt_iff_index (xs : List Int) (x : Int) :
    containsInt xs x ↔ ∃ i : Fin xs.length, xs.get i = x :=
  List.mem_iff_get

theorem all_mem_iff_index (xs : List Int) (p : Int → Prop) :
    (∀ x ∈ xs, p x) ↔ ∀ i : Fin xs.length, p (xs.get i) := by
  constructor
  · intro h i
    exact h _ (List.mem_iff_get.mpr ⟨i, rfl⟩)
  · intro h x hx
    rcases List.mem_iff_get.mp hx with ⟨i, rfl⟩
    exact h i

def probeCondition (guards : Bool) (lowerCount upperCount : Int)
    (lowerMax upperMin excludedCount : Int) : Prop :=
  guards = true ∧ lowerCount > 0 ∧ upperCount > 0 ∧ lowerMax ≤ upperMin ∧
    upperMin - lowerMax < excludedCount

theorem probeCondition_iff (guards : Bool) (lowers uppers excluded : List Int) :
    (CRV.liaHellyDecideWithProbe guards lowers uppers excluded).2 = true ↔
      probeCondition guards lowers.length uppers.length
        ((CRV.maxOptionInt lowers).getD 0) ((CRV.minOptionInt uppers).getD 0) excluded.length := by
  cases guards with
  | false => simp [probeCondition, CRV.liaHellyDecideWithProbe]
  | true =>
    have hl := CRV.maxOptionInt_eq_none_iff lowers
    have hu := CRV.minOptionInt_eq_none_iff uppers
    cases hm : CRV.maxOptionInt lowers <;> cases hn : CRV.minOptionInt uppers <;>
      simp only [hm, hn, Option.some_ne_none, false_iff, true_iff] at hl hu
    · subst lowers
      simp [probeCondition, CRV.liaHellyDecideWithProbe, CRV.maxOptionInt]
    · subst lowers
      simp [probeCondition, CRV.liaHellyDecideWithProbe, CRV.maxOptionInt]
    · subst uppers
      simp [probeCondition, CRV.liaHellyDecideWithProbe, CRV.minOptionInt, hm]
    · have hposL : 0 < (lowers.length : Int) := by simpa using List.length_pos_iff.mpr hl
      have hposU : 0 < (uppers.length : Int) := by simpa using List.length_pos_iff.mpr hu
      simp only [probeCondition, hposL, hposU, CRV.liaHellyDecideWithProbe, hm, hn,
        Bool.not_true, Bool.false_eq_true, reduceIte, Option.getD_some, true_and]
      split_ifs <;> simp_all

private def intType : Expr := mkConst ``Int
private def boolType : Expr := mkConst ``Bool
private def listInt : Expr := mkApp (mkConst ``List [.zero]) intType

private def membership (e : Expr) : MetaM (Expr × Expr) := do
  unless e.isAppOfArity ``Membership.mem 5 do throwError "expected integer list membership: {e}"
  let args := e.getAppArgs
  let xs := args[3]!
  let x := args[4]!
  requireType xs listInt
  requireType x intType
  let canonical ← mkAppM ``Membership.mem #[xs, x]
  unless ← isDefEq e canonical do throwError "nonstandard membership instance: {e}"
  return (xs, x)

private partial def render (scope : Scope) (raw : Expr) : MetaM Numeric.Term :=
  translateWith (fun _ emit e => do
    let args := e.getAppArgs
    if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool then
      if args[2]!.isConstOf ``Bool.true then
        return some (← emit args[1]!)
      if args[2]!.isConstOf ``Bool.false then
        return some ⟨"!" ++ (← emit args[1]!).atPrec 81, 80⟩
      throwError "expected Boolean comparison with a literal: {e}"
    if e.isAppOfArity ``CRV.satisfiesLiaConj 4 then
      return some (← emit (← unfoldDefinition e))
    if e.isAppOfArity ``Exists 2 then
      lambdaTelescope args[1]! fun xs body => do
        unless xs.size == 1 do throwError "unsupported existential binder: {e}"
        let x := xs[0]!
        requireType x intType
        let name ← requireVarName (← x.fvarId!.getDecl).userName
        let body ← render ((x.fvarId!, name) :: scope) body
        return some ⟨"exists|" ++ name ++ ": int|\n        " ++
          body.code.replace " && " "\n            && ", 15⟩
    else if e.isForall then
      forallTelescope e fun xs body => do
        unless xs.size == 2 do throwError "unsupported list-bounded universal: {e}"
        let elem := xs[0]!
        let hyp := xs[1]!
        let (list, member) ← membership (← inferType hyp)
        unless member == elem do throwError "list quantifier does not bind membership element: {e}"
        let l ← emit list
        if body.isAppOfArity ``Ne 3 && body.getAppArgs[2]! == elem then
          let x ← emit body.getAppArgs[1]!
          return some ⟨"!contains_int_elem(" ++ l.code ++ ", " ++ x.code ++ ")", 100⟩
        let i := if l.code == "lowers" then "i" else if l.code == "uppers" then "j" else "idx"
        let view := "(#[trigger] " ++ l.code ++ "[" ++ i ++ "]).view_int()"
        let post ← render ((elem.fvarId!, view) :: scope) body
        return some ⟨"(forall|" ++ i ++ ": int| 0 <= " ++ i ++ " < " ++ l.code ++
          ".len() ==> " ++ post.code ++ ")", 100⟩
    else
      return none) scope raw

private def hellyTheorem : Name := ``CRV.liaHellyDecide_iff_exists

private def renderSpec : MetaM String := do
  forallTelescope (← getConstInfo hellyTheorem).type fun xs body => do
    unless xs.size == 4 && body.isAppOfArity ``Iff 2 do
      throwError "expected verdict correctness theorem: {body}"
    let args := body.getAppArgs
    let lhs := args[0]!
    unless lhs.isAppOfArity ``Eq 3 && lhs.getAppArgs[2]!.isConstOf ``Bool.true
        && lhs.getAppArgs[1]!.isAppOfArity ``CRV.liaHellyDecide 4
        && lhs.getAppArgs[1]!.getAppArgs == xs do
      throwError "verdict theorem does not refer to liaHellyDecide at its own inputs"
    let names := ["guards", "lowers", "uppers", "excluded"]
    requireType xs[0]! boolType
    (xs.extract 1 4).forM fun x => requireType x listInt
    let scope : Scope := (xs.toList.map Expr.fvarId!).zip names
    return (← render scope args[1]!).code

private def emitContains : MetaM Unit := do
  let body ← withBody ``containsInt ["xs", "x"] fun scope e => do
    let (list, x) ← membership e
    let list ← render scope list
    let x ← render scope x
    return "    exists|k: int| 0 <= k < " ++ list.code ++ ".len() && (#[trigger] " ++
      list.code ++ "[k]).view_int() == " ++ x.code
  LeanVerus.emit "lia_rqc" "" "contains_int_elem" "spec" (``containsInt).toString
    ("pub open spec fn contains_int_elem(xs: Seq<ExactInt>, x: int) -> bool {\n" ++ body ++ "\n}")

private def emitDeciders : MetaM Unit := do
  let verdict := "lia_helly_spec(guards, lowers@, uppers@, excluded@)"
  let inputHeader := "(\n    guards: bool,\n    lowers: &[ExactInt],\n    uppers: &[ExactInt],\n    excluded: &[ExactInt],\n)"
  let probe ← withBody ``probeCondition ["guards", "lowers@.len()", "uppers@.len()",
    "seq_max_int(lowers@)", "seq_min_int(uppers@)", "excluded@.len() as int"] render
  LeanVerus.emit "lia_rqc" "" "lia_helly_decide" "exec" hellyTheorem.toString
    ("pub fn lia_helly_decide" ++ inputHeader ++ " -> (res: bool)" ++
      contract "ensures" #["res == " ++ verdict])
  LeanVerus.emit "lia_rqc" "" "lia_helly_decide_with_probe" "exec" (``probeCondition_iff).toString
    ("pub fn lia_helly_decide_with_probe" ++ inputHeader ++ " -> (res: (bool, bool))" ++
      contract "ensures" #["res.0 == " ++ verdict,
        "res.1 <==> (\n            " ++ probe.code.replace " && " "\n            && " ++ "\n        )"])

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``containsInt_iff_index, ``all_mem_iff_index, ``probeCondition_iff, hellyTheorem] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitContains
  let spec ← renderSpec
  LeanVerus.emit "lia_rqc" "" "lia_helly_spec" "spec" hellyTheorem.toString
    ("pub open spec fn lia_helly_spec(\n    guards: bool,\n    lowers: Seq<ExactInt>,\n    uppers: Seq<ExactInt>,\n    excluded: Seq<ExactInt>,\n) -> bool {\n    " ++ spec ++ "\n}")
  emitDeciders

end LeanVerus.LiaHelly
