import Emit
import CrvBlock6.CertifiedIntervalFilter

open Lean Meta

namespace LeanVerus.NraPrimitives

open CRV

private def application (term : Expr) (name : Name) (arity : Nat) : MetaM (Array Expr) := do
  let e := term.consumeMData
  unless e.isAppOfArity name arity do throwError "expected {name}, found {e}"
  return e.getAppArgs

private def same (a b : Expr) : MetaM Unit := do
  unless ← isDefEq a b do throwError "unexpected NRA expression {a}, expected {b}"

private def equations (name : Name) (num : Nat) : MetaM (Array Name) := do
  let some all ← getEqnsFor? name | throwError "no equations for {name}"
  unless all.size == num do throwError "expected {num} equations for {name}"
  return all

private noncomputable def zeroReal : ℝ := 0

private noncomputable def standardComparison (op : CmpOp) (l r : ℝ) : Prop :=
  op.eval l r

private noncomputable def unfoldHorner (z : ℝ) (q : ℚ) (rest : List ℚ) : ℝ :=
  (q : ℝ) + z * evalPolyR z rest

private def emitHorner : MetaM Unit := do
  let source := ``evalPolyR
  let eqs ← equations source 2
  let seen ← eqs.toList.mapM fun name => do
    let info ← getConstInfo name
    forallTelescope info.type fun _ goal => do
      let eq ← application goal ``Eq 3
      let lhs ← application eq[1]! source 2
      if lhs[1]!.isAppOfArity ``List.nil 1 then
        same eq[2]! (mkConst ``zeroReal)
        return false
      let cons ← application lhs[1]! ``List.cons 3
      same eq[2]! (mkApp3 (mkConst ``unfoldHorner) lhs[0]! cons[1]! cons[2]!)
      return true
  unless seen.contains false && seen.contains true do throwError "missing Horner case"
  let code := String.intercalate "\n" [
    "pub open spec fn nra_eval_poly_spec(coeffs: Seq<ExactRat>, z: real) -> real",
    "    decreases coeffs.len(),", "{", "    if coeffs.len() == 0 {", "        0 as real",
    "    } else {", "        crate::lra_rqc_philly::lra_rat_value(coeffs[0].view_rat())",
    "            + z * nra_eval_poly_spec(coeffs.drop_first(), z)", "    }", "}"]
  LeanVerus.emit "nra_rqc" "" "nra_eval_poly_spec" "spec" source.toString code

private def trimConsModel (a : ℚ) (tail : List ℚ) : List ℚ :=
  if tail.isEmpty && a == 0 then tail else a :: tail

theorem consTrim_model (a : ℚ) (tail : List ℚ) : consTrimQ a tail = trimConsModel a tail := by
  cases tail with
  | nil => by_cases h : a = 0 <;> simp [consTrimQ, trimConsModel, h]
  | cons b bs => rfl

private def tailModel (p : List ℚ) (positive : Bool) : Sign3 :=
  let trimmed := trimPolyQ p
  if h : trimmed = [] then .zero
  else
    let leading := Sign3.ofRat (trimmed.getLast h)
    if positive || decide ((trimmed.length - 1) % 2 = 0) then leading
    else Sign3.mul .neg leading

theorem tailModel_eq (p : List ℚ) (positive : Bool) :
    tailModel p positive = if positive then tailPosSignQ p else tailNegSignQ p := by
  cases positive <;> simp [tailModel, tailPosSignQ, tailNegSignQ]

private def emitTailPoly : MetaM Unit := do
  let eqs ← equations ``trimPolyQ 2
  let seen ← eqs.toList.mapM fun name => do
    let info ← getConstInfo name
    forallTelescope info.type fun _ goal => do
      let eq ← application goal ``Eq 3
      let lhs ← application eq[1]! ``trimPolyQ 1
      if lhs[0]!.isAppOfArity ``List.nil 1 then
        same eq[2]! lhs[0]!
        return false
      let cons ← application lhs[0]! ``List.cons 3
      let rhs ← application eq[2]! ``consTrimQ 2
      same rhs[0]! cons[1]!
      same rhs[1]! (mkApp (mkConst ``trimPolyQ) cons[2]!)
      return true
  unless seen.contains false && seen.contains true do throwError "missing trailing-zero case"
  let trim := String.intercalate "\n" [
    "pub open spec fn nra_trim_coeffs_spec(coeffs: Seq<ExactRat>) -> Seq<ExactRat>",
    "    decreases coeffs.len(),", "{", "    if coeffs.len() == 0 {", "        coeffs",
    "    } else {", "        let tail = nra_trim_coeffs_spec(coeffs.drop_first());",
    "        if tail.len() == 0 && rat_eq(coeffs[0].view_rat(), rat_zero()) {", "            tail",
    "        } else {", "            seq![coeffs[0]] + tail", "        }", "    }", "}"]
  let sign := String.intercalate "\n" [
    "pub open spec fn nra_tail_sign_poly_spec(coeffs: Seq<ExactRat>, positive_inf: bool) -> Sign3 {",
    "    let trimmed = nra_trim_coeffs_spec(coeffs);", "    if trimmed.len() == 0 {", "        Sign3::Zero",
    "    } else {", "        let leading = sign_of_rat_spec(trimmed.last().view_rat());",
    "        if positive_inf || (trimmed.len() - 1) % 2 == 0 {", "            leading", "        } else {",
    "            neg_sign_spec(leading)", "        }", "    }", "}"]
  LeanVerus.emit "nra_interval_filter" "" "nra_trim_coeffs_spec" "spec" (``trimPolyQ).toString trim
  LeanVerus.emit "nra_interval_filter" "" "nra_tail_sign_poly_spec" "spec" (``tailModel_eq).toString sign

private inductive Mode where
  | eval | pos | neg | wf
  deriving BEq

private def Mode.source : Mode → Name
  | .eval => ``CRV.BoolNRA.eval
  | .pos => ``evalTailSignPos
  | .neg => ``evalTailSignNeg
  | .wf => ``CRV.BoolNRA.polysOf

private def Mode.rustName : Mode → String
  | .eval => "bool_nra_eval_spec"
  | .pos | .neg => "tail_sign_spec"
  | .wf => "bool_nra_wf_spec"

private def Mode.param : Mode → String
  | .eval => ", z: real"
  | .pos | .neg => ", positive_inf: bool"
  | .wf => ""

private def Mode.argument : Mode → String
  | .eval => ", z"
  | .pos | .neg => ", positive_inf"
  | .wf => ""

private def Mode.call (m : Mode) (f : String) : String := s!"{m.rustName}(*{f}{m.argument})"

private def recursive (m : Mode) (tag child e : Expr) : MetaM Unit := do
  let args ← application e m.source (if m == .eval then 2 else 1)
  same args.back! child
  if m == .eval then same args[0]! tag

private def eqZeroReal (e : Expr) : MetaM Unit := same e (mkConst ``zeroReal)

private def constructorArm (mode : Mode) (eqn : Name) : MetaM (Name × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    let eq ← application goal ``Eq 3
    let args ← application eq[1]! mode.source (if mode == .eval then 2 else 1)
    let input := args.back!
    let tag := if mode == .eval then args[0]! else input
    let result := eq[2]!
    let some ctor := input.getAppFn.constName? | throwError "expected BoolNRA constructor {input}"
    let fields := input.getAppArgs
    if ctor == ``CRV.BoolNRA.guard && fields.size == 1 then
      if mode == .eval then
        let actual ← application result ``Eq 3
        same actual[1]! fields[0]!
        same actual[2]! (mkConst ``Bool.true)
      else if mode == .wf then
        let _ ← application result ``List.nil 1
      else
        same result fields[0]!
      return (ctor, if mode == .wf then "        BoolNRA::Guard(_) => true," else "        BoolNRA::Guard(b) => b,")
    if ctor == ``CRV.BoolNRA.atom && fields.size == 2 then
      if mode == .wf then
        let item ← application result ``List.cons 3
        same item[1]! fields[0]!
        let _ ← application item[2]! ``List.nil 1
        return (ctor, "        BoolNRA::Atom { poly, .. } =>\n" ++
          "            forall|i: int| 0 <= i < poly.coeffs@.len() ==> (#[trigger] poly.coeffs@[i]).wf(),")
      if mode == .eval then
        let eval ← application result ``CmpOp.eval 6
        same result (mkApp3 (mkConst ``standardComparison) eval[3]! eval[4]! eval[5]!)
        let poly ← application eval[4]! ``evalPolyR 2
        same poly[0]! tag
        same poly[1]! fields[0]!
        same eval[3]! fields[1]!
        eqZeroReal eval[5]!
        let code := String.intercalate "\n" [
          "        BoolNRA::Atom { poly, op } => {", "            let v = nra_eval_poly_spec(poly.coeffs@, z);",
          "            cmp_holds_sign_spec(op, if v < 0 as real {", "                Sign3::Neg",
          "            } else if v == 0 as real {", "                Sign3::Zero", "            } else {",
          "                Sign3::Pos", "            })", "        },"]
        return (ctor, code)
      let holds ← application result ``CmpOp.holdsSign 2
      same holds[0]! fields[1]!
      let sign ← application holds[1]! (if mode == .pos then ``tailPosSignQ else ``tailNegSignQ) 1
      same sign[0]! fields[0]!
      return (ctor, "        BoolNRA::Atom { poly, op } => cmp_holds_sign_spec(op, nra_tail_sign_poly_spec(poly.coeffs@, positive_inf)),")
    if ctor == ``CRV.BoolNRA.neg && fields.size == 1 then
      let inner ← if mode == .wf then pure result else do
        let head := if mode == .eval then ``Not else ``Bool.not
        pure (← application result head 1)[0]!
      recursive mode tag fields[0]! inner
      let negation := if mode == .wf then "" else "!"
      return (ctor, s!"        BoolNRA::Neg(p) => {negation}{mode.call "p"},")
    if (ctor == ``CRV.BoolNRA.conj || ctor == ``CRV.BoolNRA.disj) && fields.size == 2 then
      let isConj := ctor == ``CRV.BoolNRA.conj
      let source := if mode == .wf then ``HAppend.hAppend else if mode == .eval then
        (if isConj then ``And else ``Or) else if isConj then ``Bool.and else ``Bool.or
      let recursiveArgs ← application result source (if mode == .wf then 6 else 2)
      if mode == .wf then
        let expected ← mkAppM ``HAppend.hAppend #[recursiveArgs[4]!, recursiveArgs[5]!]
        same result expected
      recursive mode tag fields[0]! recursiveArgs[recursiveArgs.size - 2]!
      recursive mode tag fields[1]! recursiveArgs.back!
      let rustCtor := if isConj then "Conj" else "Disj"
      let op := if isConj || mode == .wf then "&&" else "||"
      return (ctor, s!"        BoolNRA::{rustCtor}(p, q) => {mode.call "p"} {op} {mode.call "q"},")
    throwError "unsupported formula equation {goal}"

private def nraArms (mode : Mode) : MetaM (List String) := do
  let eqns ← equations mode.source 5
  let rows ← eqns.toList.mapM (constructorArm mode)
  let .inductInfo domain ← getConstInfo ``BoolNRA | throwError "expected BoolNRA inductive type"
  let names := rows.map Prod.fst
  unless names.length == domain.ctors.length && names.Nodup && domain.ctors.all names.contains do
    throwError "incomplete BoolNRA mapping {mode.source}"
  return rows.map Prod.snd

private def emitFormula (mode : Mode) : MetaM Unit := do
  let rows ← nraArms mode
  if mode == .pos then
    unless rows == (← nraArms .neg) do throwError "positive and negative tails do not share control flow"
  let code := String.intercalate "\n" ([
    s!"pub open spec fn {mode.rustName}(phi: BoolNRA{mode.param}) -> bool",
    "    decreases phi,", "{", "    match phi {"] ++ rows ++ ["    }", "}"])
  LeanVerus.emit (if mode == .pos then "nra_interval_filter" else "nra_rqc") "" mode.rustName "spec"
    mode.source.toString code

private def emitDecision : MetaM Unit := do
  let src := ``nraDecide1_sound
  forallTelescope (← getConstInfo src).type fun xs goal => do
    unless xs.size == 1 do throwError "unexpected decision theorem parameters"
    let sides ← application goal ``Iff 2
    let left ← application sides[0]! ``Eq 3
    same left[1]! (mkApp (mkConst ``nraDecide1) xs[0]!)
    same left[2]! (mkConst ``Bool.true)
    let ex ← application sides[1]! ``Exists 2
    same ex[0]! (mkConst ``Real)
    lambdaTelescope ex[1]! fun zs body => do
      unless zs.size == 1 do throwError "expected one real witness"
      same body (mkApp2 (mkConst ``CRV.BoolNRA.eval) zs[0]! xs[0]!)
  LeanVerus.emit "nra_rqc" "" "nra_decide_1_spec" "spec" src.toString
    "pub open spec fn nra_decide_1_spec(phi: BoolNRA) -> bool {\n    exists|z: real| bool_nra_eval_spec(phi, z)\n}"

private def emitWfContracts : IO Unit := do
  let ensures := "\n    ensures\n        b == bool_nra_wf_spec("
  LeanVerus.emit "nra_rqc" "BoolNRA" "is_wf" "exec" (``CRV.BoolNRA.polysOf).toString
    ("pub fn is_wf(&self) -> (b: bool)" ++ ensures ++ "*self),")
  LeanVerus.emit "nra_rqc" "" "bool_nra_is_wf" "exec" (``CRV.BoolNRA.polysOf).toString
    ("pub fn bool_nra_is_wf(phi: &BoolNRA) -> (b: bool)" ++ ensures ++ "*phi),")

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``nraDecide1_sound, ``holdsSign_iff, ``consTrim_model, ``tailModel_eq] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitHorner
  emitTailPoly
  emitFormula .eval
  emitFormula .pos
  emitFormula .wf
  emitWfContracts
  emitDecision

end LeanVerus.NraPrimitives
