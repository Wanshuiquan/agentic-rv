import Emit
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.LraStructure

private inductive Shape where
  | leaf (pattern : String) (fields : List String)
  | unary (op : String) (interval : Bool)
  | binary (op : String) (interval : Bool)

private def constructors : List (Name × Shape) :=
  [(``CRV.CoreFormula.atom, .leaf "LraFormula::Atom(_, _, _)" ["_"]),
   (``CRV.CoreFormula.rel, .leaf "LraFormula::Rel(_, _)" ["_", "_"]),
   (``CRV.CoreFormula.tp, .leaf "LraFormula::Tp(_)" ["_"]),
   (``CRV.CoreFormula.neg, .unary "Neg" false),
   (``CRV.CoreFormula.prev, .unary "Prev" true),
   (``CRV.CoreFormula.once, .unary "Once" true),
   (``CRV.CoreFormula.next, .unary "Next" true),
   (``CRV.CoreFormula.eventually, .unary "Eventually" true),
   (``CRV.CoreFormula.exAdom, .unary "ExAdom" false),
   (``CRV.CoreFormula.exR, .unary "ExR" false),
   (``CRV.CoreFormula.conj, .binary "Conj" false),
   (``CRV.CoreFormula.disj, .binary "Disj" false),
   (``CRV.CoreFormula.since, .binary "Since" true),
   (``CRV.CoreFormula.until, .binary "Until" true)]

private def checkConstructors (type : Name) (names : List Name) : MetaM Unit := do
  let .inductInfo info ← getConstInfo type
    | throwError "expected inductive type {type}"
  unless names.length == info.ctors.length && names.Nodup && info.ctors.all names.contains do
    throwError "incomplete constructor mapping for {type}"

private def Shape.names : Shape → List String
  | .leaf _ fields => fields
  | .unary _ true => ["i", "p"]
  | .unary _ false => ["p"]
  | .binary _ true => ["i", "p", "q"]
  | .binary _ false => ["p", "q"]

private def Shape.pattern (shape : Shape) (usesInterval := true) : String :=
  let mark := if usesInterval then "i" else "_"
  match shape with
  | .leaf pattern _ => pattern
  | .unary op interval =>
    let op := "LraUnary::" ++ op ++ (if interval then "(" ++ mark ++ ")" else "")
    s!"LraFormula::Unary({op}, p)"
  | .binary op interval =>
    let op := "LraBinary::" ++ op ++ (if interval then "(" ++ mark ++ ")" else "")
    s!"LraFormula::Binary({op}, p, q)"

private abbrev Scope := List (FVarId × String)

private inductive Algorithm where
  | noEx | horizon | collapse | noBoundTp
  deriving BEq

private def Algorithm.leanName : Algorithm → Name
  | .noEx => ``CRV.lraNoExR
  | .horizon => ``CRV.horizon
  | .collapse => ``CRV.rqcCollapseLraPhilly
  | .noBoundTp => ``CRV.noBoundRealLraTpAux

private def Algorithm.rustName : Algorithm → String
  | .noEx => "lra_formula_no_ex_r"
  | .horizon => "lra_formula_horizon"
  | .collapse => "lra_collapse_formula"
  | .noBoundTp => "lra_no_bound_real_tp"

private def Algorithm.signature (a : Algorithm) : String :=
  let sig := match a with
    | .noEx => "(f: LraFormula) -> bool"
    | .horizon => "(f: LraFormula) -> (Option<real>, Option<real>)"
    | .collapse => "(sep_tp: bool, f: LraFormula) -> LraFormula"
    | .noBoundTp => "(f: LraFormula, is_real: spec_fn(int) -> bool) -> bool"
  "pub open spec fn " ++ a.rustName ++ sig

private def Algorithm.arity : Algorithm → Nat
  | .collapse | .noBoundTp => 4
  | _ => 3

private def isChild (s : String) : Bool := s == "p" || s == "q"

private def lookup (scope : Scope) (e : Expr) : MetaM String := do
  let .fvar id := e.consumeMData | throwError "expected a constructor field: {e}"
  let some name := scope.lookup id | throwError "unknown formula field {e}"
  return name

private def forChild (scope : Scope) (e : Expr) : MetaM String := do
  let name ← lookup scope e
  unless isChild name do throwError "expected a proper recursive child {e}"
  return name

private def eqZeroRat : ℚ := 0

/-- Encode a Lean binder's `Option` as a de Bruijn position. -/
private def binderIndex {α : Type} (encode : α → Int) : Option α → Int
  | none => 0
  | some a => encode a + 1

theorem liftTargeting_index {α : Type} (D : CRV.LraTargeting α) (encode : α → Int)
    (test : Int → Bool) (nonneg : ∀ a, 0 ≤ encode a)
    (hTest : ∀ a, test (encode a) = D.test a) (a : Option α) :
    (decide (0 < binderIndex encode a) && test (binderIndex encode a - 1)) = D.lift.test a := by
  cases a with
  | none => rfl
  | some a =>
    have h := nonneg a
    have hp : 0 < encode a + 1 := by omega
    simpa [binderIndex, hp, CRV.LraTargeting.lift] using hTest a

theorem liftOrHereTargeting_index {α : Type} (D : CRV.LraTargeting α) (encode : α → Int)
    (test : Int → Bool) (nonneg : ∀ a, 0 ≤ encode a)
    (hTest : ∀ a, test (encode a) = D.test a) (a : Option α) :
    (decide (binderIndex encode a = 0) ||
      (decide (0 < binderIndex encode a) && test (binderIndex encode a - 1))) =
      D.liftOrHere.test a := by
  rw [liftTargeting_index D encode test nonneg hTest]
  cases a with
  | none => rfl
  | some a =>
    have h := nonneg a
    have hn : encode a + 1 ≠ 0 := by omega
    simp [binderIndex, hn, CRV.LraTargeting.lift, CRV.LraTargeting.liftOrHere]

private def renderTargeting (scope : Scope) (e : Expr) : MetaM String := do
  if e.isFVar then return ← lookup scope e
  let some f := e.getAppFn.constName? | throwError "unsupported targeting {e}"
  let args := e.getAppArgs
  unless (f == ``CRV.LraTargeting.lift || f == ``CRV.LraTargeting.liftOrHere) &&
      args.size == 2 do
    throwError "unsupported binder targeting {e}"
  let root ← lookup scope args[1]!
  let w := args[0]!
  let wrapped := mkApp (mkConst ``Option [0]) w
  let none := mkApp (mkConst ``Option.none [0]) w
  let test (ty target index : Expr) := mkApp3 (mkConst ``CRV.LraTargeting.test) ty target index
  let zero ← withTransparency .all (whnf (test wrapped e none))
  withLocalDeclD `var w fun v => do
    let someV := mkApp2 (mkConst ``Option.some [0]) w v
    let succ ← withTransparency .all (whnf (test wrapped e someV))
    unless ← isDefEq succ (test w args[1]! v) do
      throwError "unexpected inherited targeting behavior {succ}"
    let body := s!"v > 0 && {root}(v - 1)"
    if zero.isConstOf ``Bool.false then return "|v: int| " ++ body
    if zero.isConstOf ``Bool.true then return "|v: int| v == 0 || (" ++ body ++ ")"
    throwError "unsupported immediate binder targeting {zero}"

private partial def lower (a : Algorithm) (scope : Scope) (input : Expr) (expr : Expr) :
    MetaM String := do
  let e := expr.consumeMData
  if let .letE _ _ value body _ := e then
    return ← lower a scope input (body.instantiate1 value)
  if a == .collapse && input.getAppFn.constName? == e.getAppFn.constName? &&
      (← isDefEq e input) then
    return "f"
  if e.isFVar then
    let name ← lookup scope e
    return if isChild name then "*" ++ name else name
  if let .proj ``Prod k pair := e then
    unless k < 2 do throwError "unsupported horizon projection {e}"
    return s!"{← lower a scope input pair}.{k}"
  let some f := e.getAppFn.constName? | throwError "unsupported {a.leanName} expression {e}"
  let args := e.getAppArgs
  let render := lower a scope input
  if f == ``Bool.true && args.isEmpty then return "true"
  if f == ``Bool.false && args.isEmpty then return "false"
  if f == ``Bool.not && args.size == 1 then
    let arg := args[0]!.consumeMData
    let operand ← render arg
    if arg.isFVar || arg.isConst || arg.isAppOfArity ``CRV.LraTargeting.test 3 then
      return "!" ++ operand
    return "!(" ++ operand ++ ")"
  if f == ``CRV.LraTargeting.test && args.size == 3 && a == .noBoundTp then
    return s!"{← lookup scope args[1]!}({← render args[2]!})"
  if f == ``Bool.and && args.size == 2 then
    return s!"{← render args[0]!} && {← render args[1]!}"
  if (f == ``Prod.fst || f == ``Prod.snd) && args.size == 3 then
    return s!"{← render args[2]!}.{if f == ``Prod.fst then "0" else "1"}"
  if f == ``Prod.mk && args.size == 4 then
    return s!"({← render args[2]!}, {← render args[3]!})"
  if f == ``Option.some && args.size == 2 && args[0]!.isConstOf ``Rat then
    unless ← withTransparency .all (isDefEq args[1]! (mkConst ``eqZeroRat)) do
      throwError "unsupported rational horizon literal {e}"
    return "Some(0 as real)"
  if f == ``Option.none && args.size == 1 && args[0]!.isConstOf ``Rat then
    return "None"
  if (f == ``CRV.Horizon.add || f == ``CRV.Horizon.max) && args.size == 2 then
    let name := if f == ``CRV.Horizon.add then "lra_horizon_add" else "lra_horizon_max"
    return s!"{name}({← render args[0]!}, {← render args[1]!})"
  if f == ``CRV.upperSpan && args.size == 1 then
    return s!"lra_upper_span({← render args[0]!})"
  if f == a.leanName && args.size == a.arity then
    let child ← forChild scope args.back!
    if a == .noEx then return s!"{a.rustName}(*{child})"
    if a == .horizon then return "h_" ++ child
    if a == .noBoundTp then
      return s!"{a.rustName}(*{child}, {← renderTargeting scope args[2]!})"
    let sep ← render args[0]!
    return s!"{a.rustName}({sep}, *{child})"
  if a == .collapse && f == ``CRV.elimOneExR_philly && args.size == 4 then
    return s!"lra_elim_one_ex_r({← render args[0]!}, {← render args.back!})"
  if a == .collapse then
    if let some ctor := constructors.lookup f then
      if args.size != ctor.names.length + 2 then
        throwError "formula constructor changed arity: {e}"
      let cs ← (args.extract 2 args.size).toList.mapM render
      let opArg (op : String) (hasInterval : Bool) :=
        op ++ (if hasInterval then "(" ++ cs[0]! ++ ")" else "")
      match ctor with
      | .unary op hasInterval =>
        let unary := opArg ("LraUnary::" ++ op) hasInterval
        return s!"LraFormula::Unary({unary}, Box::new({cs.getLast!}))"
      | .binary op hasInterval =>
        let binary := opArg ("LraBinary::" ++ op) hasInterval
        return s!"LraFormula::Binary({binary}, Box::new({cs[cs.length - 2]!}), Box::new({cs.getLast!}))"
      | .leaf .. => throwError "reconstructed LRA leaf has no payload mapping {e}"
  throwError "unsupported {a.leanName} expression {e}"

private def equation (a : Algorithm) (eqn : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    unless goal.isAppOfArity ``Eq 3 do
      throwError "expected equation for {a.leanName}, found {goal}"
    let lhs := goal.getAppArgs[1]!
    unless lhs.isAppOfArity a.leanName a.arity do
      throwError "unexpected equation head for {a.leanName}, found {lhs}"
    let expr := lhs.getAppArgs.back!
    let some name := expr.getAppFn.constName?
      | throwError "expected formula constructor in pattern {expr}"
    let some shape := constructors.lookup name
      | throwError "unmapped formula constructor {name}"
    let shape := if a == .noBoundTp && name == ``CRV.CoreFormula.tp then
      .leaf "LraFormula::Tp(v)" ["v"] else shape
    let fields := expr.getAppArgs
    unless fields.size == shape.names.length + 2 do
      throwError "unexpected field count for {name}: {fields.size}"
    let mut scope : Scope := []
    for field in fields.extract 2 fields.size, fieldName in shape.names do
      let .fvar id := field | throwError "nonvariable constructor field {field}"
      if fieldName != "_" then scope := (id, fieldName) :: scope
    if a == .collapse then
      let .fvar sep := lhs.getAppArgs[0]! | throwError "expected symbolic collapse separation flag"
      scope := (sep, "sep_tp") :: scope
    if a == .noBoundTp then
      let .fvar targeting := lhs.getAppArgs[2]! | throwError "expected symbolic binder targeting"
      scope := (targeting, "is_real") :: scope
    let rhs ← lower a scope expr goal.getAppArgs[2]!
    let children := if a == .horizon then shape.names.filter isChild else []
    let rendered := if children.isEmpty then rhs else
      "{\n" ++ String.intercalate "" (children.map (fun p => s!"            let h_{p} = lra_formula_horizon(*{p});\n")) ++
      "            " ++ rhs ++ "\n        }"
    return (name, shape.pattern (a == .horizon || a == .collapse), rendered)

private def renderArms (rows : List (Name × String × String)) : List String :=
  let results := (rows.map fun (_, _, rhs) => rhs).eraseDups
  results.map fun rhs =>
    let patterns := rows.filterMap fun (_, pattern, result) =>
      if rhs == result then some pattern else none
    "        " ++ String.intercalate "\n            | " patterns ++ " => " ++ rhs ++ ","

private def emitAlgorithm (a : Algorithm) : MetaM Unit := do
  let source := a.leanName
  let some eqns ← getEqnsFor? source | throwError "no equations for {source}"
  let rows ← eqns.toList.mapM (equation a)
  let names := rows.map fun (name, _, _) => name
  checkConstructors ``CRV.CoreFormula names
  let code := a.signature ++ "\n    decreases f,\n{\n    match f {\n" ++
    String.intercalate "\n" (renderArms rows) ++ "\n    }\n}"
  LeanVerus.emit "lra_rqc_philly" "" a.rustName "spec" source.toString code

private def emitCollapseLemma : MetaM Unit := do
  let source := ``CRV.rqcCollapseLraPhilly_noExR
  forallTelescope (← getConstInfo source).type fun args goal => do
    unless args.size == 4 && goal.isAppOfArity ``Eq 3 && goal.getAppArgs[2]!.isConstOf ``Bool.true do
      throwError "unexpected LRA collapse theorem {goal}"
    let predicate := goal.getAppArgs[1]!
    unless predicate.isAppOfArity ``CRV.lraNoExR 3 do
      throwError "expected no-real-quantifier conclusion {predicate}"
    let body := predicate.getAppArgs.back!
    unless body.isAppOfArity ``CRV.rqcCollapseLraPhilly 4 && body.getAppArgs == args do
      throwError "expected LRA collapse of the theorem's formula {body}"
    LeanVerus.emit "lra_rqc_philly" "" "lemma_lra_collapse_no_ex_r" "proof" source.toString
      ("pub proof fn lemma_lra_collapse_no_ex_r(sep_tp: bool, f: LraFormula)\n" ++
       "    ensures lra_formula_no_ex_r(lra_collapse_formula(sep_tp, f)),\n    decreases f,")

/-! ## Lifting computations over Lean rationals to the Verus real model -/

private def realHorizon (h : CRV.Horizon) : Option ℝ := h.map ((↑) : ℚ → ℝ)

theorem realHorizon_add (a b : CRV.Horizon) :
    realHorizon (CRV.Horizon.add a b) = (do
      let x : ℝ ← realHorizon a
      let y : ℝ ← realHorizon b
      pure (x + y)) := by
  cases a <;> cases b <;> simp [realHorizon, CRV.Horizon.add]

theorem realHorizon_max (a b : CRV.Horizon) :
    realHorizon (CRV.Horizon.max a b) = (do
      let x : ℝ ← realHorizon a
      let y : ℝ ← realHorizon b
      pure (max x y)) := by
  cases a <;> cases b <;> simp [realHorizon, CRV.Horizon.max]

private def ratType : Expr := mkConst ``Rat
private def noneRat : Expr := mkApp (mkConst ``Option.none [0]) ratType
private def someRat (e : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) ratType e

private partial def ratAsReal (scope : Scope) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if e.isFVar then return ← lookup scope e
  if ← withTransparency .all (isDefEq e (mkConst ``eqZeroRat)) then return "0 as real"
  let some f := e.getAppFn.constName? | throwError "unsupported rational operation {e}"
  let args := e.getAppArgs
  if e.isAppOfArity ``Max.max 4 then
    let x := args[2]!
    let y := args[3]!
    unless ← isDefEq e (← mkAppM ``Max.max #[x, y]) do
      throwError "nonstandard rational max {e}"
    let a ← ratAsReal scope x
    let b ← ratAsReal scope y
    let compareOperand (term : String) :=
      if term.startsWith "if " then "(" ++ term ++ ")" else term
    return "if " ++ compareOperand a ++ " <= " ++ compareOperand b ++ " { " ++ b ++ " } else { " ++ a ++ " }"
  let some symbol := [(``HAdd.hAdd, "+"), (``HSub.hSub, "-"), (``HMul.hMul, "*")].lookup f
    | throwError "unsupported rational operation {e}"
  unless args.size == 6 do throwError "invalid arity of rational operation {e}"
  let lhs := args[4]!
  let rhs := args[5]!
  unless ← isDefEq e (← mkAppM f #[lhs, rhs]) do
    throwError "nonstandard rational arithmetic instance {e}"
  return s!"({← ratAsReal scope lhs} {symbol} {← ratAsReal scope rhs})"

private def optionalResult (scope : Scope) (e : Expr) : MetaM String := do
  let r ← withTransparency .all (whnf e)
  if r.isAppOfArity ``Option.none 1 && r.getAppArgs[0]!.isConstOf ``Rat then return "None"
  if r.isAppOfArity ``Option.some 2 && r.getAppArgs[0]!.isConstOf ``Rat then
    return s!"Some({← ratAsReal scope r.getAppArgs[1]!})"
  throwError "optional rational computation did not reduce to a constructor: {r}"

private abbrev OptionCase := String × Expr

private def optionCases (name : String) (payload : Expr) : List OptionCase :=
  [("None", noneRat), ("Some(" ++ name ++ ")", someRat payload)]

private def renderOptionArms (rows : List (String × String)) (indent : String) : String :=
  String.intercalate "\n" <| rows.map fun (pattern, value) =>
    let pattern := if value == "None" then pattern.replace "Some(x)" "Some(_)" |>.replace "Some(y)" "Some(_)"
      else pattern
    indent ++ pattern ++ " => " ++ value ++ ","

private def optionalBinaryRows (evalCase : Expr → Expr → MetaM String) (x y : Expr) :
    MetaM (List (String × String)) :=
  (optionCases "x" x).flatMapM fun (aPat, a) => (optionCases "y" y).mapM fun (bPat, b) => do
    return (s!"({aPat}, {bPat})", ← evalCase a b)

private def emitHorizonHelper (name : String) (source : Name) : MetaM Unit := do
  let code ← withLocalDeclD `x ratType fun x => withLocalDeclD `y ratType fun y => do
    let scope := [(x.fvarId!, "x"), (y.fvarId!, "y")]
    let rows ← optionalBinaryRows (fun a b => optionalResult scope (mkApp2 (mkConst source) a b)) x y
    return s!"pub open spec fn {name}(a: Option<real>, b: Option<real>) -> Option<real> " ++
      "{\n    match (a, b) {\n" ++ renderOptionArms rows "        " ++ "\n    }\n}"
  LeanVerus.emit "lra_rqc_philly" "" name "spec" source.toString code

private def emitUpperSpan : MetaM Unit := do
  let openness := mkConst ``RV.Openness
  let value ← withLocalDeclD `left ratType fun left => withLocalDeclD `right ratType fun right =>
    withLocalDeclD `lo openness fun lo => withLocalDeclD `ro openness fun ro => do
      let scope := [(right.fvarId!, "lra_rat_value(r.view_rat())")]
      let bounds := [("RightBound::Infinite", mkConst ``RV.Upper.infinite),
        ("RightBound::Finite(r)", mkApp (mkConst ``RV.Upper.finite) right)]
      let rows ← bounds.mapM fun (pattern, bound) => do
        let interval := mkApp4 (mkConst ``RV.Interval.mk) left lo bound ro
        return (pattern, ← optionalResult scope (mkApp (mkConst ``CRV.upperSpan) interval))
      return renderOptionArms rows "        "
  let code := "pub open spec fn lra_upper_span(i: Interval) -> Option<real> {\n    match i.right {\n" ++
    value ++ "\n    }\n}"
  LeanVerus.emit "lra_rqc_philly" "" "lra_upper_span" "spec" (``CRV.upperSpan).toString code

private def polyConstructors : List (Name × String × List String) :=
  [(``RV.Poly.const, "Const", ["r"]), (``RV.Poly.var, "Var", ["_"]),
   (``RV.Poly.add, "Add", ["l", "r"]), (``RV.Poly.sub, "Sub", ["l", "r"]),
   (``RV.Poly.mul, "Mul", ["l", "r"])]

/-- Partial evaluation of the actual Lean monadic operation on two recursive
results. Unknown tuple/option control flow fails through `optionalResult`. -/
private def polyConstantEquation (eqn : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "unexpected polynomial equation {goal}"
    let lhs := goal.getAppArgs[1]!
    unless lhs.isAppOfArity ``CRV.polyConstant 2 do throwError "unexpected polynomial head {lhs}"
    let parameter := lhs.getAppArgs[0]!
    let p := lhs.getAppArgs[1]!
    let some ctor := p.getAppFn.constName? | throwError "expected polynomial constructor {p}"
    let some (name, names) := polyConstructors.lookup ctor
      | throwError "unsupported polynomial constructor {p}"
    let fields := p.getAppArgs
    unless fields.size == names.length + 1 do throwError "unexpected fields for {ctor}"
    let pattern := s!"LraPoly::{name}({String.intercalate ", " names})"
    let rhs := goal.getAppArgs[2]!
    let result ← if names.length == 1 then
      let .fvar field := fields[1]! | throwError "expected polynomial leaf field"
      optionalResult (if name == "Const" then [(field, "r")] else []) rhs
    else
      withLocalDeclD `x ratType fun x => withLocalDeclD `y ratType fun y => do
        let scope := [(x.fvarId!, "x"), (y.fvarId!, "y")]
        let left := mkApp2 (mkConst ``CRV.polyConstant) parameter fields[1]!
        let right := mkApp2 (mkConst ``CRV.polyConstant) parameter fields[2]!
        let rows ← optionalBinaryRows (fun a b =>
          optionalResult scope (rhs.replace fun e =>
            if e == left then some a else if e == right then some b else none)) x y
        return "match (lra_poly_constant(*l), lra_poly_constant(*r)) {\n" ++
          renderOptionArms rows "            " ++ "\n        }"
    return (ctor, pattern, result)

private def emitPolyConstant : MetaM Unit := do
  let source := ``CRV.polyConstant
  let some equations ← getEqnsFor? source | throwError "missing equations for {source}"
  let rows ← equations.toList.mapM polyConstantEquation
  checkConstructors ``RV.Poly (rows.map (fun (n, _, _) => n))
  -- The Rust ghost model has a distinct representation for an input rational
  -- with an invalid denominator. Lean cannot construct this extra case.
  let withMalformed := rows ++ [(.anonymous, "LraPoly::MalformedConst", "None")]
  let code := "pub open spec fn lra_poly_constant(p: LraPoly) -> Option<real>\n" ++
    "    decreases p,\n{\n    match p {\n" ++ String.intercalate "\n" (renderArms withMalformed) ++
    "\n    }\n}"
  LeanVerus.emit "lra_rqc_philly" "" "lra_poly_constant" "spec" source.toString code

private def checkNegationGrouping : MetaM Unit := do
  let boolType := mkConst ``Bool
  withLocalDeclD `left boolType fun left => withLocalDeclD `right boolType fun right => do
    let scope := [(left.fvarId!, "left"), (right.fvarId!, "right")]
    let conjunction := mkApp2 (mkConst ``Bool.and) left right
    let negation := mkApp (mkConst ``Bool.not) conjunction
    let rendered ← lower .noEx scope left negation
    unless rendered == "!(left && right)" do
      throwError "negation lost its conjunction operand: {rendered}"

run_meta do
  checkNegationGrouping
  checkConstructors ``CRV.CoreFormula (constructors.map Prod.fst)
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``CRV.lraNoExR, ``CRV.horizon, ``CRV.rqcCollapseLraPhilly, ``CRV.rqcCollapseLraPhilly_noExR,
      ``CRV.noBoundRealLraTpAux, ``liftTargeting_index, ``liftOrHereTargeting_index,
      ``realHorizon_add, ``realHorizon_max, ``CRV.upperSpan, ``CRV.polyConstant] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "unexpected axioms in {decl}: {unexpected}"
  for a in [Algorithm.noEx, Algorithm.horizon, Algorithm.collapse, Algorithm.noBoundTp] do
    emitAlgorithm a
  emitCollapseLemma
  emitHorizonHelper "lra_horizon_add" ``CRV.Horizon.add
  emitHorizonHelper "lra_horizon_max" ``CRV.Horizon.max
  emitUpperSpan
  emitPolyConstant
  LeanVerus.emit "formula" "CoreFormula" "horizon_wf" "exec" (``CRV.horizon).toString
    "pub(crate) fn horizon_wf(&self) -> (out: HorizonPair)
    requires core_formula_all_wf_spec(*self),
    ensures
        out.wf(),
        match out.past { Some(p) => Some(lra_rat_value(p.view_rat())), None => None }
            == lra_formula_horizon(lra_formula_view(*self)).0,
        match out.future { Some(f) => Some(lra_rat_value(f.view_rat())), None => None }
            == lra_formula_horizon(lra_formula_view(*self)).1,"

end LeanVerus.LraStructure
