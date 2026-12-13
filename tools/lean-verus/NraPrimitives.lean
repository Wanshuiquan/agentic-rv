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
  | eval | pos | neg | wf | linear
  deriving BEq

private def Mode.source : Mode → Name
  | .eval => ``CRV.BoolNRA.eval
  | .pos => ``evalTailSignPos
  | .neg => ``evalTailSignNeg
  | .wf | .linear => ``CRV.BoolNRA.polysOf

private def Mode.rustName : Mode → String
  | .eval => "bool_nra_eval_spec"
  | .pos | .neg => "tail_sign_spec"
  | .wf => "bool_nra_wf_spec"
  | .linear => "bool_nra_linear_spec"

-- Both restrictions quantify over exactly the atoms collected by polysOf.
private def Mode.onPolys (m : Mode) : Bool := m == .wf || m == .linear

private def Mode.param : Mode → String
  | .eval => ", z: real"
  | .pos | .neg => ", positive_inf: bool"
  | .wf | .linear => ""

private def Mode.argument : Mode → String
  | .eval => ", z"
  | .pos | .neg => ", positive_inf"
  | .wf | .linear => ""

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
      else if mode.onPolys then
        let _ ← application result ``List.nil 1
      else
        same result fields[0]!
      return (ctor, if mode.onPolys then "        BoolNRA::Guard(_) => true," else "        BoolNRA::Guard(b) => b,")
    if ctor == ``CRV.BoolNRA.atom && fields.size == 2 then
      if mode.onPolys then
        let item ← application result ``List.cons 3
        same item[1]! fields[0]!
        let _ ← application item[2]! ``List.nil 1
        if mode == .linear then
          return (ctor, "        BoolNRA::Atom { poly, .. } => poly.coeffs@.len() <= 2,")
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
      let inner ← if mode.onPolys then pure result else do
        let head := if mode == .eval then ``Not else ``Bool.not
        pure (← application result head 1)[0]!
      recursive mode tag fields[0]! inner
      let negation := if mode.onPolys then "" else "!"
      return (ctor, s!"        BoolNRA::Neg(p) => {negation}{mode.call "p"},")
    if (ctor == ``CRV.BoolNRA.conj || ctor == ``CRV.BoolNRA.disj) && fields.size == 2 then
      let isConj := ctor == ``CRV.BoolNRA.conj
      let source := if mode.onPolys then ``HAppend.hAppend else if mode == .eval then
        (if isConj then ``And else ``Or) else if isConj then ``Bool.and else ``Bool.or
      let recursiveArgs ← application result source (if mode.onPolys then 6 else 2)
      if mode.onPolys then
        let expected ← mkAppM ``HAppend.hAppend #[recursiveArgs[4]!, recursiveArgs[5]!]
        same result expected
      recursive mode tag fields[0]! recursiveArgs[recursiveArgs.size - 2]!
      recursive mode tag fields[1]! recursiveArgs.back!
      let rustCtor := if isConj then "Conj" else "Disj"
      let op := if isConj || mode.onPolys then "&&" else "||"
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
  let vis := if mode == .linear then "pub(crate)" else "pub"
  let code := String.intercalate "\n" ([
    s!"{vis} open spec fn {mode.rustName}(phi: BoolNRA{mode.param}) -> bool",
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

  -- The complete decision is total in Lean. On the Rust side only a
  -- well-formed input represents a BoolNRA over rational coefficients.
  LeanVerus.emit "nra_rqc" "" "nra_decide_1" "exec" src.toString
    (String.intercalate "\n" [
      "pub fn nra_decide_1(phi: &BoolNRA) -> (res: Result<bool, NraEvalError>)",
      "    ensures",
      "        bool_nra_wf_spec(*phi) ==> res == Ok(nra_decide_1_spec(*phi)),"])

  -- The residual algorithm receives only validated rational inputs.
  -- Reuse the exact real existential checked above, including irrational roots.
  LeanVerus.emit "nra_rqc" "" "decide_sturm_residual" "exec" src.toString
    (String.intercalate "\n" [
      "pub(crate) fn decide_sturm_residual(phi: &BoolNRA) -> (res: Result<bool, NraEvalError>)",
      "    requires",
      "        bool_nra_wf_spec(*phi),",
      "        !bool_nra_linear_spec(*phi),",
      "        !bool_nra_eval_spec(*phi, 0real),",
      "        !bool_nra_eval_spec(*phi, 1real),",
      "        !bool_nra_eval_spec(*phi, -1real),",
      "        !crate::nra_interval_filter::tail_sign_spec(*phi, true),",
      "        !crate::nra_interval_filter::tail_sign_spec(*phi, false),",
      "    ensures res == Ok(nra_decide_1_spec(*phi)),"])

  LeanVerus.emit "nra_rqc" "" "decide_linear_1" "exec" src.toString
    (String.intercalate "\n" [
      "pub(crate) fn decide_linear_1(phi: &BoolNRA) -> (res: bool)",
      "    requires",
      "        bool_nra_wf_spec(*phi),",
      "        bool_nra_linear_spec(*phi),",
      "    ensures",
      "        res == nra_decide_1_spec(*phi),"])

private def emitWfContracts : IO Unit := do
  let ensures := "\n    ensures\n        b == bool_nra_wf_spec("
  LeanVerus.emit "nra_rqc" "BoolNRA" "is_wf" "exec" (``CRV.BoolNRA.polysOf).toString
    ("pub fn is_wf(&self) -> (b: bool)" ++ ensures ++ "*self),")
  LeanVerus.emit "nra_rqc" "" "bool_nra_is_wf" "exec" (``CRV.BoolNRA.polysOf).toString
    ("pub fn bool_nra_is_wf(phi: &BoolNRA) -> (b: bool)" ++ ensures ++ "*phi),")

/-- Nonpositive denominators are rejected before interpreting Rust inputs
    as rationals. Preserve the first invalid payload for diagnostic use. -/
def firstInvalid {α : Type} (wf : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if wf x then firstInvalid wf xs else some x

theorem firstInvalid_spec {α : Type} (wf : α → Bool) (xs : List α) :
    match firstInvalid wf xs with
    | none => ∀ x ∈ xs, wf x = true
    | some x => wf x = false ∧ ∃ before after, xs = before ++ x :: after ∧ ∀ y ∈ before, wf y = true := by
  induction xs with
  | nil => simp [firstInvalid]
  | cons a xs ih =>
    cases h : wf a with
    | false =>
      simp only [firstInvalid, h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, [], xs, rfl, by simp⟩
    | true =>
      simp only [firstInvalid, h, ↓reduceIte]
      cases he : firstInvalid wf xs with
      | none =>
        rw [he] at ih
        simp [h]
        exact ih
      | some x =>
        rw [he] at ih
        obtain ⟨hw, before, after, hx, hp⟩ := ih
        exact ⟨hw, a :: before, after, by rw [hx]; rfl, by simp [h]; exact hp⟩

theorem sample_bound (p : UniPolyQ) :
    (1 : ℝ) ≤ (cauchyBoundPolyQ p : ℝ) ∧
    ∀ x : ℝ, x ≥ (cauchyBoundPolyQ p : ℝ) ∨ x ≤ -(cauchyBoundPolyQ p : ℝ) →
      tailModel p (decide (x > 0)) = Sign3.ofReal (evalPolyR x p) := by
  have hb : (1 : ℝ) ≤ (cauchyBoundPolyQ p : ℝ) := by exact_mod_cast cauchyBoundPolyQ_ge_one p
  refine ⟨hb, fun x hx => ?_⟩
  rw [tailModel_eq]
  rcases hx with hp | hn
  · have h : x > 0 := by linarith
    simpa [h] using (tailPosSignQ_sound p hp).symm
  · have h : ¬ x > 0 := by linarith
    simpa [h] using (tailNegSignQ_sound p hn).symm

-- Both evaluation contracts specialize the real argument to an exact rational.
-- emitHorner and emitFormula .eval have inspected the defining equations.
private def emitSamples : MetaM Unit := do
  let emitPoly := fun (name : String) (src : Name) (lines : List String) =>
    LeanVerus.emit "nra_interval_filter" "UniPolyRat" name "exec" src.toString
      (String.intercalate "\n" lines)
  let valid := "(forall|i: int| 0 <= i < self.coeffs@.len() ==> (#[trigger] self.coeffs@[i]).wf())"
  LeanVerus.emit "nra_rqc" "UniPolyRat" "is_wf" "exec" (``firstInvalid_spec).toString
    ("pub fn is_wf(&self) -> (valid: bool)\n    ensures\n        valid == " ++ valid ++ ",")
  LeanVerus.emit "nra_rqc" "UniPolyRat" "first_malformed_coeff" "exec" (``firstInvalid_spec).toString
    (String.intercalate "\n" [
      "pub fn first_malformed_coeff(&self) -> (bad: Option<ExactRat>)",
      "    ensures",
      "        match bad {",
      "            None => forall|i: int| 0 <= i < self.coeffs@.len() ==> (#[trigger] self.coeffs@[i]).wf(),",
      "            Some(c) => !c.wf() && exists|j: int| 0 <= j < self.coeffs@.len()",
      "                && (#[trigger] self.coeffs@[j]) == c",
      "                && forall|i: int| 0 <= i < j ==> (#[trigger] self.coeffs@[i]).wf(),",
      "        },"])
  emitPoly "eval_rat" ``evalPolyR [
    "pub fn eval_rat(&self, x: &ExactRat) -> (res: ExactRat)",
    "    ensures",
    "        " ++ valid,
    "            ==> if x.wf() {",
    "                res.wf() && lra_rat_value(res.view_rat())",
    "                    == nra_eval_poly_spec(self.coeffs@, lra_rat_value(x.view_rat()))",
    "            } else { res == *x },"]
  emitPoly "cauchy_bound" ``sample_bound [
    "pub fn cauchy_bound(&self) -> (b: ExactRat)",
    "    ensures",
    "        " ++ valid ++ " ==> {",
    "            &&& b.wf()",
    "            &&& lra_rat_value(b.view_rat()) >= 1real",
    "            &&& forall|z: real| z >= lra_rat_value(b.view_rat()) || z <= -lra_rat_value(b.view_rat()) ==> {",
    "                let v = #[trigger] nra_eval_poly_spec(self.coeffs@, z);",
    "                nra_tail_sign_poly_spec(self.coeffs@, z > 0real) ==",
    "                    if v < 0real { Sign3::Neg } else if v == 0real { Sign3::Zero } else { Sign3::Pos }",
    "            }",
    "        },"]
  let truth := "bool_nra_eval_spec(*self, lra_rat_value(z.view_rat()))"
  LeanVerus.emit "nra_interval_filter" "BoolNRA" "eval_rat_wf" "exec" (``CRV.BoolNRA.eval).toString
    (String.intercalate "\n" [
      "pub(crate) fn eval_rat_wf(&self, z: &ExactRat) -> (b: bool)",
      "    requires", "        bool_nra_wf_spec(*self),", "        z.wf(),",
      "    ensures", "        b == " ++ truth ++ ","])
  LeanVerus.emit "nra_interval_filter" "BoolNRA" "eval_rat" "exec" (``CRV.BoolNRA.eval).toString
    (String.intercalate "\n" [
      "pub fn eval_rat(&self, z: &ExactRat) -> (res: Option<bool>)",
      "    ensures", "        res == if bool_nra_wf_spec(*self) && z.wf() {",
      "            Some(" ++ truth ++ ")", "        } else { None },"])

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``firstInvalid_spec, ``sample_bound, ``nraDecide1_sound, ``holdsSign_iff, ``consTrim_model, ``tailModel_eq] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitHorner
  emitTailPoly
  emitFormula .eval
  emitFormula .pos
  emitFormula .wf
  emitFormula .linear
  emitWfContracts
  emitDecision
  emitSamples

end LeanVerus.NraPrimitives
