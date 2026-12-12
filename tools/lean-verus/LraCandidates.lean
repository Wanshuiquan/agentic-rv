import Emit
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.LraCandidates

def encodeSlots {V : Type} (ix : V → Nat) (k : Nat) : Sum (Fin k) V → Nat
  | .inl i => i.val
  | .inr v => k + ix v

def encodeUnderBinder {α : Type} (ix : α → Nat) : Option α → Nat
  | none => 0
  | some v => ix v + 1

/-- Slot zero becomes the innermost binder. Older slots and free variables are
shifted by the newly introduced binder, so their flattened index is preserved. -/
theorem peelSlot_index {V : Type} (ix : V → Nat) (k : Nat) (v : Sum (Fin (k + 1)) V) :
    encodeUnderBinder (encodeSlots ix k) (CRV.lraPeelSlot v) = encodeSlots ix (k + 1) v := by
  cases v with
  | inl i =>
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  | inr v =>
    simp [CRV.lraPeelSlot, encodeUnderBinder, encodeSlots]
    omega

theorem noSlots_index {V : Type} (ix : V → Nat) (v : Sum (Fin 0) V) :
    ix (v.elim Fin.elim0 id) = encodeSlots ix 0 v := by
  cases v with
  | inl i => exact Fin.elim0 i
  | inr v => simp [encodeSlots]

/-- At the outermost atom, erasing the bound target removes one index and
inserting the template's slots adds back exactly the number of slots. -/
theorem initialErasure_index {V : Type} (ix : V → Nat) (k : Nat) (v : V) :
    encodeSlots ix k ((CRV.initialLraSlotErasure k V).project (some v) rfl) =
      encodeUnderBinder ix (some v) + k - 1 := by
  simp [CRV.initialLraSlotErasure, encodeSlots, encodeUnderBinder]
  omega

private def expectApplication (e : Expr) (f : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless e.isAppOfArity f arity do throwError "expected {f} with {arity} arguments, found {e}"
  return e.getAppArgs

private def requireSame (x y : Expr) : MetaM Unit := do
  unless ← isDefEq x y do throwError "expected {x} to agree with {y}"

private def zeroRename {V : Type} : Sum (Fin 0) V → V := Sum.elim Fin.elim0 id

private def readBindEquation (eqn : Name) : MetaM (Bool × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    let eq ← expectApplication goal ``Eq 3
    let args ← expectApplication eq[1]! ``CRV.lraBindActiveSlots 4
    let slotCount := args[1]!
    let typ := args[2]!
    let formula := args[3]!
    let actual := eq[2]!
    if ← isDefEq slotCount (mkNatLit 0) then
      let rename ← expectApplication actual ``CRV.CoreFormula.rename 5
      requireSame rename[4]! formula
      requireSame rename[3]! (mkApp (mkConst ``zeroRename) typ)
      return (false, "f")
    let succ ← expectApplication slotCount ``Nat.succ 1
    let step ← expectApplication actual ``CRV.lraBindActiveSlots 4
    requireSame step[1]! succ[0]!
    let quantified ← expectApplication step[3]! ``CRV.CoreFormula.exAdom 3
    let rename ← expectApplication quantified[2]! ``CRV.CoreFormula.rename 5
    requireSame rename[3]! (mkApp2 (mkConst ``CRV.lraPeelSlot) succ[0]! typ)
    requireSame rename[4]! formula
    return (true, "lra_bind_active_slots((slots - 1) as nat, lra_ex_adom(f))")

private def emitBind : MetaM Unit := do
  let source := ``CRV.lraBindActiveSlots
  let some eqns ← getEqnsFor? source | throwError "missing active-slot binding equations"
  unless eqns.size == 2 do throwError "expected zero and successor active-slot equations"
  let branches ← eqns.toList.mapM readBindEquation
  let some zero := branches.lookup false | throwError "missing zero slot case"
  let some succ := branches.lookup true | throwError "missing successor slot case"
  let code := "pub open spec fn lra_bind_active_slots(slots: nat, f: LraFormula) -> LraFormula\n" ++
    "    decreases slots,\n{\n    if slots == 0 { " ++ zero ++ " } else { " ++ succ ++ " }\n}"
  LeanVerus.emit "lra_rqc_philly" "" "lra_bind_active_slots" "spec" source.toString code

private partial def expandLets (input : Expr) : Expr :=
  let e := input.consumeMData
  if let .letE _ _ value body _ := e then expandLets (body.instantiate1 value) else e

private def readCandidateMap (body templates typ input : Expr) (after : Bool) : MetaM Unit := do
  let map ← expectApplication body ``List.map 4
  requireSame map[3]! templates
  lambdaTelescope map[2]! fun xs expr => do
    unless xs.size == 1 do throwError "expected one template parameter"
    let t := xs[0]!
    let slots := mkApp2 (mkConst ``CRV.LraTemplate.slots) typ t
    let bound := mkApp2 (mkConst ``CRV.LraTemplate.poly) typ t
    let bind ← expectApplication expr ``CRV.lraBindActiveSlots 4
    requireSame bind[1]! slots
    requireSame bind[2]! typ
    let sub ← expectApplication bind[3]! ``CRV.substLraVirtualPt 6
    requireSame sub[3]! (mkApp2 (mkConst ``CRV.initialLraSlotErasure) slots typ)
    requireSame sub[5]! input
    let pointName := if after then ``CRV.LraVirtualPt.after else ``CRV.LraVirtualPt.exact
    let point ← expectApplication sub[4]! pointName 2
    requireSame point[1]! bound

private def readCandidates : MetaM Unit := do
  let source := ``CRV.lraCandidatesCore
  let some value := (← getConstInfo source).value? | throwError "missing candidate source {source}"
  lambdaTelescope value fun xs body => do
    unless xs.size == 3 do throwError "unsupported candidate input {body}"
    let typ := xs[1]!
    let input := xs[2]!
    let erase := mkApp (mkConst ``CRV.LraErasure.opt) typ
    let body := expandLets body
    let append ← expectApplication body ``HAppend.hAppend 6
    requireSame body (← mkAppM ``HAppend.hAppend #[append[4]!, append[5]!])
    let cons ← expectApplication append[4]! ``List.cons 3
    let neg ← expectApplication cons[1]! ``CRV.substLraVirtualPt 6
    requireSame neg[3]! erase
    requireSame neg[4]! (mkApp (mkConst ``CRV.LraVirtualPt.negInf) typ)
    requireSame neg[5]! input
    let exact ← expectApplication cons[2]! ``List.map 4
    let templates := exact[3]!
    let extracted ← expectApplication templates ``CRV.collectLraTemplates 5
    requireSame extracted[3]! erase
    requireSame extracted[4]! input
    readCandidateMap cons[2]! templates typ input false
    readCandidateMap append[5]! templates typ input true

private def emitCandidate : IO Unit := do
  let code := "pub open spec fn lra_template_candidate(f: LraFormula, template: LraTemplate, after: bool) -> LraFormula {\n" ++
    "    let point = if after { LraVirtualPoint::After(template.boundary) } else { LraVirtualPoint::Exact(template.boundary) };\n" ++
    "    lra_bind_active_slots(template.slots, lra_subst_virtual_point(f, point, template.slots, 0))\n}"
  LeanVerus.emit "lra_rqc_philly" "" "lra_template_candidate" "spec"
    (``CRV.lraCandidatesCore).toString code

private def emitElimination : MetaM Unit := do
  let source := ``CRV.elimOneExR_philly
  let some value := (← getConstInfo source).value? | throwError "missing elimination source {source}"
  lambdaTelescope value fun xs body => do
    unless xs.size == 4 do throwError "unsupported elimination interface {body}"
    let disjunction ← expectApplication body ``CRV.lraDisjoinCore 3
    let candidates ← expectApplication disjunction[2]! ``CRV.lraCandidatesCore 3
    let sep ← expectApplication candidates[2]! ``CRV.separateLraDBWith 5
    requireSame sep[1]! xs[0]!
    requireSame sep[3]! (mkApp (mkConst ``CRV.LraTargeting.here) xs[2]!)
    requireSame sep[4]! xs[3]!
  let code := "pub open spec fn lra_elim_one_ex_r(sep_tp: bool, f: LraFormula) -> LraFormula {\n" ++
    "    let body = lra_separate_db(f, 0, sep_tp);\n" ++
    "    let templates = lra_collect_templates(body, 0);\n" ++
    "    let neg_inf = lra_subst_virtual_point(body, LraVirtualPoint::NegInf, 0, 0);\n" ++
    "    let exact = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], false));\n" ++
    "    let after = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], true));\n" ++
    "    lra_disjoin(seq![neg_inf] + exact + after)\n}"
  LeanVerus.emit "lra_rqc_philly" "" "lra_elim_one_ex_r" "spec" source.toString code

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``peelSlot_index, ``noSlots_index, ``initialErasure_index, ``CRV.lraBindActiveSlots,
      ``CRV.lraCandidatesCore, ``CRV.elimOneExR_philly] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitBind
  readCandidates
  emitCandidate
  emitElimination

end LeanVerus.LraCandidates
