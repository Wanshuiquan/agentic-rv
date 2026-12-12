module

import all CrvBlock4.SinceQueue
import all FrontendBoundsModel
import all FrontendRepresentation
import Lean
import all Emit

/-!
Translate a deliberately small fragment of elaborated Lean into Verus. The
registry identifies existing Rust APIs and their calling conventions. Function
bodies and theorem formulas come from the Lean environment.
-/

namespace LeanVerus.Frontend

open Lean Meta

private inductive OrderedType where
  | rat
  | int

private structure Slot where
  source : Name
  moduleName : String
  owner : String
  execName : String
  specName : String
  arguments : Array String
  specialization : Option OrderedType := none
  probe : Option Name := none

private def slots : List Slot := [
  ⟨``CRV.lowerOkQ, "interval", "Interval", "lower_ok", "lower_ok_spec", #["d"], none, none⟩,
  ⟨``CRV.upperOkQ, "interval", "Interval", "upper_ok", "upper_ok_spec", #["d"], none, none⟩,
  ⟨``CRV.containsQ, "interval", "Interval", "contains", "contains_rat_spec", #["d"], none, none⟩,
  ⟨``CRV.CmpOp.rev, "rqc", "CmpOp", "rev", "rev_spec", #[], none, none⟩,
  ⟨``CRV.CmpOp.eval, "rqc", "CmpOp", "eval_rat", "eval_rat_spec", #["x", "y"], some .rat, none⟩,
  ⟨``CRV.CmpOp.eval, "lia_rqc", "", "cmp_eval_int", "cmp_eval_int_spec", #["op", "x", "y"], some .int, none⟩,
  ⟨``CRV.signSplitBoundQ, "rqc", "", "sign_split_bound", "sign_split_bound_spec",
    #["a", "b", "op"], none, none⟩,
  ⟨``CRV.LowerBound.satisfies, "rqc", "LowerBound", "", "satisfies_spec", #["z"], some .rat, none⟩,
  ⟨``CRV.UpperBound.satisfies, "rqc", "UpperBound", "", "satisfies_spec", #["z"], some .rat, none⟩,
  ⟨``lowerLeQ, "rqc", "LowerBound", "le_bound", "le_spec", #["rhs"], none, none⟩,
  ⟨``upperLeQ, "rqc", "UpperBound", "le_bound", "le_spec", #["rhs"], none, none⟩,
  ⟨``maxLowerQ, "rqc", "LowerBound", "max_bound", "", #["rhs"], none, none⟩,
  ⟨``minUpperQ, "rqc", "UpperBound", "min_bound", "", #["rhs"], none, none⟩,
  ⟨``hellyDecisionQ, "rqc", "", "helly_decide_bounds", "helly_decide_bounds_spec",
    #["lo", "hi", "excluded"], none, some ``closedSingletonQ⟩,
  ⟨``closedSingletonQ, "rqc", "", "", "is_closed_singleton_spec", #["lo", "hi"], none, none⟩,
  ⟨``containsRatElemQ, "rqc", "", "", "contains_rat_elem", #["excl", "target"], none, none⟩,
  ⟨``Representation.RightBound.wf, "interval", "RightBound", "", "wf", #[], none, none⟩,
  ⟨``Representation.Interval.wf, "interval", "Interval", "", "wf", #[], none, none⟩,
  ⟨``Representation.LowerBound.wf, "rqc", "LowerBound", "", "wf", #[], none, none⟩,
  ⟨``Representation.UpperBound.wf, "rqc", "UpperBound", "", "wf", #[], none, none⟩,
  ⟨``Representation.SignSplitBound.wf, "rqc", "SignSplitBound", "", "wf", #[], none, none⟩,
  ⟨``Representation.LinearAtom.wf, "rqc", "LinearAtom1D", "", "wf", #[], none, none⟩,
  ⟨``Representation.signSplitHoldsQ, "rqc", "SignSplitBound", "", "holds_rat_spec", #["z"], none, none⟩
]

private def commaList (items : Array String) : String :=
  String.intercalate ", " items.toList

private structure Binding where
  id : FVarId
  code : String
  deref : Bool := false

private abbrev Scope := List Binding

private def Scope.find? (scope : Scope) (e : Expr) : Option Binding :=
  if e.isFVar then List.find? (·.id == e.fvarId!) scope else none

private def ratType : Expr := mkConst ``Rat
private def intType : Expr := mkConst ``Int
private def boolType : Expr := mkConst ``Bool

private def OrderedType.arguments : OrderedType → Array Expr
  | .rat => #[ratType, mkConst ``Rat.instLT, mkConst ``Rat.instLE]
  | .int => #[intType, mkConst ``Int.instLTInt, mkConst ``Int.instLEInt]

private def requireArity (name : Name) (args : Array Expr) (arity : Nat) : MetaM Unit := do
  unless args.size == arity do
    throwError "{name} has {args.size} arguments. Expected {arity}."

private def requireDefEq (actual expected : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual expected) do
    throwError "expected {expected}, found {actual}"

private def checkOrdering (order : OrderedType) (args : Array Expr) : MetaM Unit := do
  unless args.size ≥ order.arguments.size do
    throwError "missing type or ordering instances"
  for actual in args, expected in order.arguments do
    requireDefEq actual expected

private def ownerType (owner : String) : MetaM Expr := do
  match owner with
  | "Interval" => return mkConst ``RV.Interval
  | "CmpOp" => return mkConst ``CRV.CmpOp
  | "LowerBound" => return mkApp (mkConst ``CRV.LowerBound [.zero]) ratType
  | "UpperBound" => return mkApp (mkConst ``CRV.UpperBound [.zero]) ratType
  | _ => throwError "unsupported receiver {owner}"

private def slotOwnerType (slot : Slot) : MetaM Expr := do
  let models := [(``Representation.RightBound.wf, ``Representation.RightBound),
    (``Representation.Interval.wf, ``Representation.Interval),
    (``Representation.LowerBound.wf, ``Representation.LowerBound),
    (``Representation.UpperBound.wf, ``Representation.UpperBound),
    (``Representation.SignSplitBound.wf, ``Representation.SignSplitBound),
    (``Representation.LinearAtom.wf, ``Representation.LinearAtom),
    (``Representation.signSplitHoldsQ, ``CRV.SignSplitBound)]
  if let some model := models.lookup slot.source then return mkConst model
  ownerType slot.owner

private def cmpConstructors : List (Name × String) := [
  (``CRV.CmpOp.eq, "CmpOp::Eq"), (``CRV.CmpOp.ne, "CmpOp::Ne"),
  (``CRV.CmpOp.lt, "CmpOp::Lt"), (``CRV.CmpOp.le, "CmpOp::Le"),
  (``CRV.CmpOp.gt, "CmpOp::Gt"), (``CRV.CmpOp.ge, "CmpOp::Ge")
]

private structure Field where
  name : String
  leanType : Expr

private structure Case where
  ctor : Name
  variant : String
  fields : Array Field := #[]
  tupleFields : Bool := false

private structure MatchLayout where
  leanType : Expr
  cases : Array Case
  asBool : Bool := false

private def lowerType := mkApp (mkConst ``CRV.LowerBound [.zero]) ratType
private def upperType := mkApp (mkConst ``CRV.UpperBound [.zero]) ratType
private def ratListType := mkApp (mkConst ``List [.zero]) ratType

private def reprRatType := mkConst ``Representation.Rational
private def cmpType := mkConst ``CRV.CmpOp

private def matchLayouts : List MatchLayout := [
  { leanType := mkConst ``RV.Openness, asBool := true, cases := #[
    { ctor := ``RV.Openness.open, variant := "true" },
    { ctor := ``RV.Openness.closed, variant := "false" }] },
  { leanType := mkConst ``RV.Upper, cases := #[
    { ctor := ``RV.Upper.infinite, variant := "RightBound::Infinite" },
    { ctor := ``RV.Upper.finite, variant := "RightBound::Finite",
      fields := #[⟨"b", ratType⟩], tupleFields := true }] },
  { leanType := mkConst ``CRV.CmpOp,
    cases := cmpConstructors.toArray.map fun (ctor, variant) => { ctor, variant } },
  { leanType := lowerType, cases := #[
    { ctor := ``CRV.LowerBound.negInf, variant := "LowerBound::NegInf" },
    { ctor := ``CRV.LowerBound.finite, variant := "LowerBound::Finite",
      fields := #[⟨"val", ratType⟩, ⟨"strict", boolType⟩] }] },
  { leanType := upperType, cases := #[
    { ctor := ``CRV.UpperBound.posInf, variant := "UpperBound::PosInf" },
    { ctor := ``CRV.UpperBound.finite, variant := "UpperBound::Finite",
      fields := #[⟨"val", ratType⟩, ⟨"strict", boolType⟩] }] },
  { leanType := mkConst ``Representation.RightBound, cases := #[
    { ctor := ``Representation.RightBound.finite, variant := "RightBound::Finite",
      fields := #[⟨"u", reprRatType⟩], tupleFields := true },
    { ctor := ``Representation.RightBound.infinite, variant := "RightBound::Infinite" }] },
  { leanType := mkConst ``Representation.LowerBound, cases := #[
    { ctor := ``Representation.LowerBound.negInf, variant := "LowerBound::NegInf" },
    { ctor := ``Representation.LowerBound.finite, variant := "LowerBound::Finite",
      fields := #[⟨"val", reprRatType⟩, ⟨"strict", boolType⟩] }] },
  { leanType := mkConst ``Representation.UpperBound, cases := #[
    { ctor := ``Representation.UpperBound.posInf, variant := "UpperBound::PosInf" },
    { ctor := ``Representation.UpperBound.finite, variant := "UpperBound::Finite",
      fields := #[⟨"val", reprRatType⟩, ⟨"strict", boolType⟩] }] },
  { leanType := mkConst ``Representation.SignSplitBound, cases := #[
    { ctor := ``Representation.SignSplitBound.guard, variant := "SignSplitBound::Guard",
      fields := #[⟨"flag", boolType⟩], tupleFields := true },
    { ctor := ``Representation.SignSplitBound.bound, variant := "SignSplitBound::Bound",
      fields := #[⟨"op", cmpType⟩, ⟨"threshold", reprRatType⟩] }] },
  { leanType := mkConst ``CRV.SignSplitBound, cases := #[
    { ctor := ``CRV.SignSplitBound.guard, variant := "SignSplitBound::Guard",
      fields := #[⟨"flag", boolType⟩], tupleFields := true },
    { ctor := ``CRV.SignSplitBound.bound, variant := "SignSplitBound::Bound",
      fields := #[⟨"op", cmpType⟩, ⟨"threshold", ratType⟩] }] }
]

private def constructor (layout : MatchLayout) (arm : Case) (fields : Array Expr) : MetaM Expr := do
  let info ← getConstInfoCtor arm.ctor
  unless info.induct == layout.leanType.getAppFn.constName! &&
      info.numParams == layout.leanType.getAppNumArgs && info.numFields == fields.size do
    throwError "unexpected constructor signature for {arm.ctor}"
  let ctor := mkAppN (mkConst arm.ctor layout.leanType.getAppFn.constLevels!) layout.leanType.getAppArgs
  forallBoundedTelescope (← inferType ctor) fields.size fun parameters _ => do
    for actual in fields, expected in parameters do
      requireDefEq (← inferType actual) (← inferType expected)
  let app := mkAppN ctor fields
  requireDefEq (← inferType app) layout.leanType
  return app

private def checkExhaustive (layout : MatchLayout) : MetaM Unit := do
  let info ← getConstInfoInduct layout.leanType.getAppFn.constName!
  let expected := layout.cases.toList.map (·.ctor)
  unless info.ctors.length == expected.length && info.ctors.all expected.contains do
    throwError "Rust constructor mapping does not cover {layout.leanType}"

private inductive Term where
  | atom (code : String)
  | unaryNot (value : Term)
  | binary (op : String) (left right : Term)
  | ite (condition thenBranch elseBranch : Term)
  | matchTerm (scrutinee : Term) (arms : List (String × Term))
  | block (binding : String) (body : Term)
  deriving Inhabited

private def indent (level : Nat) : String :=
  String.ofList (List.replicate (level * 4) ' ')

private def Term.isStructured : Term → Bool
  | .ite .. | .matchTerm .. | .block .. => true
  | _ => false

private partial def Term.render (term : Term) (level : Nat := 0) : String :=
  let here := indent level
  let child := indent (level + 1)
  let renderOperand := fun (t : Term) =>
    match t with
    | .atom .. | .unaryNot .. => t.render level
    | _ => "(" ++ t.render level ++ ")"
  match term with
  | .atom code => code
  | .unaryNot value => "!" ++ renderOperand value
  | .binary op lhs rhs => renderOperand lhs ++ " " ++ op ++ " " ++ renderOperand rhs
  | .ite condition thenBranch elseBranch =>
    let head := "if " ++ condition.render level ++ " {
" ++ child ++ thenBranch.render (level + 1) ++
      "
" ++ here ++ "} else "
    match elseBranch with
    | .ite .. => head ++ elseBranch.render level
    | _ => head ++ "{
" ++ child ++ elseBranch.render (level + 1) ++ "
" ++ here ++ "}"
  | .matchTerm scrutinee arms =>
    let rows := arms.map fun (pattern, branch) =>
      if branch.isStructured then
        child ++ pattern ++ " => {\n" ++ indent (level + 2) ++ branch.render (level + 2) ++
          "\n" ++ child ++ "}\n"
      else
        child ++ pattern ++ " => " ++ branch.render (level + 1) ++ ",\n"
    "match " ++ scrutinee.render level ++ " {\n" ++ String.join rows ++ here ++ "}"
  | .block binding body => binding ++ ";\n" ++ here ++ body.render level

private def atom (term : Term) : MetaM String := do
  match term with
  | .atom code => return code
  | _ => throwError "expected a simple Rust term"

private def rustCall (name : String) (args : Array Term) : MetaM Term := do
  return .atom (name ++ "(" ++ commaList (← args.mapM atom) ++ ")")

private def ratProjection (field : String) (value : Term) : MetaM Term := do
  return .atom ((← atom value) ++ "." ++ field)

private structure Pattern where
  entry : Case
  fields : Array String

private def Pattern.render (pattern : Pattern) (body : String) : String :=
  let names := pattern.fields
  let entry := pattern.entry
  let used (name : String) := (body.splitOn name).length > 1
  if names.isEmpty then entry.variant
  else if entry.tupleFields then
    entry.variant ++ "(" ++ commaList (names.map fun name => if used name then name else "_") ++ ")"
  else
    let fields := (entry.fields.zip names).filterMap fun (field, name) =>
      if used name then some (if field.name == name then name else field.name ++ ": " ++ name)
      else none
    let fields := if fields.size == names.size then fields else fields.push ".."
    entry.variant ++ " { " ++ commaList fields ++ " }"

private def renderTuple (components : Array String) : String :=
  if components.size == 1 then components[0]! else "(" ++ commaList components ++ ")"

private partial def collectCases (emit : Scope → Expr → MetaM Term) (matcher : MatcherApp)
    (dimensions : List (Nat × MatchLayout)) (scope : Scope) (patterns : Array Pattern)
    (multiple : Bool) : MetaM (List (String × Term)) := do
  match dimensions with
  | [] =>
    let .reduced rhs ← reduceMatcher? matcher.toExpr
      | throwError "Lean did not reduce the match at the selected constructors"
    let body ← emit scope rhs
    let rendered := body.render
    return [(renderTuple (patterns.map (·.render rendered)), body)]
  | (index, layout) :: rest =>
    let mut arms := []
    for entry in layout.cases do
      let names := entry.fields.map fun field =>
        if multiple then field.name ++ toString index else field.name
      let decls := (entry.fields.zip names).map fun (field, name) =>
        (Name.mkSimple name, field.leanType)
      let generated ← withLocalDeclsDND decls fun locals => do
        for name in names do
          if scope.any (fun binding => binding.code == name || binding.code.startsWith (name ++ ".")) then
            throwError "constructor binding {name} shadows a Rust name"
        let ctor ← constructor layout entry locals
        let specialized := { matcher with discrs := matcher.discrs.set! index ctor }
        let bound := ((locals.zip entry.fields).zip names).toList.map fun ((fieldVar, field), name) =>
          { id := fieldVar.fvarId!, code := if field.leanType.isConstOf ``Rat then name ++ ".view_rat()" else name }
        collectCases emit specialized rest (bound ++ scope) (patterns.push ⟨entry, names⟩) multiple
      arms := arms ++ generated
    return arms

private def withMatcher (matcher : MatcherApp) (emit : Scope → Expr → MetaM Term)
    (scope : Scope) : MetaM Term := do
  unless matcher.remaining.isEmpty do
    throwError "match result is applied to more arguments"
  let mut supported : Array (Nat × MatchLayout) := #[]
  let mut scrutinees : Array Term := #[]
  for discriminant in matcher.discrs, index in [:matcher.discrs.size] do
    let ty ← inferType discriminant
    if let some layout := matchLayouts.find? (fun layout => ty.eqv layout.leanType) then
      checkExhaustive layout
      supported := supported.push (index, layout)
      scrutinees := scrutinees.push (← emit scope discriminant)
    else unless discriminant.isFVar do
      throwError "unsupported match discriminant {discriminant} : {ty}"
  unless supported.size > 0 && supported.size ≤ 2 do
    throwError "expected one or two supported algebraic discriminants in {matcher.toExpr}"
  if supported.size > 1 && supported.any (fun (_, layout) => layout.asBool) then
    throwError "a match mixing Boolean-encoded and enum discriminants is unsupported"
  let branches ← collectCases emit matcher supported.toList scope #[] (supported.size > 1)
  if supported.any (fun (_, layout) => layout.asBool) then
    let some yes := branches.lookup "true" | throwError "missing open case"
    let some no := branches.lookup "false" | throwError "missing closed case"
    return .ite scrutinees[0]! yes no
  return .matchTerm (.atom (renderTuple (← scrutinees.mapM atom))) branches

/-- Preconditions on positive denominators make cross multiplication exact.
    Lean's total rational division returns zero when its denominator is zero. -/
private def lowerQuotient (emit : Expr → MetaM Term) (div : Expr) : MetaM Term := do
  unless div.isAppOfArity ``HDiv.hDiv 6 do
    throwError "unsupported rational quotient {div}"
  let args := div.getAppArgs
  for ty in args.extract 0 3 do
    requireDefEq ty ratType
  requireDefEq args[3]! (mkApp2 (mkConst ``instHDiv [.zero]) ratType (mkConst ``Rat.instDiv))
  let numerator ← atom (← emit args[4]!)
  let denominator ← atom (← emit args[5]!)
  return .ite (.atom ("rat_eq(" ++ denominator ++ ", rat_zero())"))
    (.atom "rat_eq(q, rat_zero())")
    (.atom ("q.0 * " ++ denominator ++ ".0 * " ++ numerator ++ ".1 == " ++
      numerator ++ ".0 * " ++ denominator ++ ".1 * q.1"))

private def listContainsArgs (e : Expr) : MetaM (Expr × Expr) := do
  unless e.isAppOfArity ``List.contains 4 do
    throwError "expected rational list membership, found {e}"
  let args := e.getAppArgs
  requireDefEq args[0]! ratType
  requireDefEq args[1]! (mkApp2 (mkConst ``instBEqOfDecidableEq [.zero]) ratType
    (mkConst ``instDecidableEqRat))
  return (args[2]!, args[3]!)

private partial def lower (scope : Scope) (raw : Expr) : MetaM Term := do
  let e := raw.headBeta.consumeMData
  if e.isFVar then
    let some binding := scope.find? e | throwError "unsupported free variable {e}"
    return .atom ((if binding.deref then "*" else "") ++ binding.code)
  if let some matcher ← matchMatcherApp? e then
    return ← withMatcher matcher lower scope
  let some f := e.getAppFn.constName? | throwError "unsupported expression {e}"
  let args := e.getAppArgs
  let emit := lower scope
  if [``Bool.true, ``Bool.false, ``True, ``False].contains f then
    requireArity f args 0
    return .atom (if f == ``Bool.true || f == ``True then "true" else "false")
  if let some variant := cmpConstructors.lookup f then
    requireArity f args 0
    return .atom variant
  let fields := [(``RV.Interval.left, "left.view_rat()"), (``RV.Interval.right, "right"),
    (``RV.Interval.leftOpen, "left_open"), (``RV.Interval.rightOpen, "right_open"),
    (``Representation.Interval.left, "left"), (``Representation.Interval.right, "right"),
    (``Representation.LinearAtom.a, "a"), (``Representation.LinearAtom.b, "b"),
    (``Representation.Rational.wf, "wf()")]
  if let some member := fields.lookup f then
    requireArity f args 1
    return ← ratProjection member (← emit args[0]!)
  if f == ``Decidable.decide then
    requireArity f args 2
    -- Its second argument is a subsingleton instance of the first proposition.
    return ← emit args[0]!
  if [``Bool.and, ``Bool.or, ``And, ``Or].contains f then
    requireArity f args 2
    return .binary (if f == ``Bool.and || f == ``And then "&&" else "||")
      (← emit args[0]!) (← emit args[1]!)
  if f == ``Bool.not then
    requireArity f args 1
    return .unaryNot (← emit args[0]!)
  if f == ``OfNat.ofNat then
    requireArity f args 3
    requireDefEq args[0]! ratType
    unless args[1]!.rawNatLit? == some 0 do
      throwError "unsupported rational literal {e}"
    requireDefEq args[2]! (mkApp (mkConst ``Rat.instOfNat) args[1]!)
    return .atom "rat_zero()"
  if f == ``Eq && args.size == 3 && args[0]!.isConstOf ``Bool then
    if args[2]!.isConstOf ``Bool.true then
      return ← emit args[1]!
    if args[2]!.isConstOf ``Bool.false then
      return .unaryNot (← emit args[1]!)
    return .binary "==" (← emit args[1]!) (← emit args[2]!)
  if f == ``LE.le && args.size == 4 && args[0]!.isConstOf ``Bool then
    requireDefEq args[1]! (mkConst ``Bool.instLE)
    return .binary "||" (.unaryNot (← emit args[2]!)) (← emit args[3]!)
  if f == ``CRV.hellyDecideBounds then
    requireArity f args 5
    requireDefEq args[0]! ratType
    requireDefEq args[1]! (mkConst ``Rat.linearOrder)
    return ← emit (← unfoldDefinition e)
  if f == ``List.contains then
    let (list, target) ← listContainsArgs e
    return ← rustCall "contains_rat_elem" #[← emit list, ← emit target]
  if [``Eq, ``Ne, ``LE.le, ``LT.lt].contains f then
    let orderClass := f == ``LE.le || f == ``LT.lt
    requireArity f args (if orderClass then 4 else 3)
    let isRat := args[0]!.isConstOf ``Rat
    unless isRat || args[0]!.isConstOf ``Int do
      throwError "unsupported comparison over {args[0]!}"
    let order := if isRat then OrderedType.rat else .int
    if orderClass then
      requireDefEq args[1]! order.arguments[(if f == ``LT.lt then 1 else 2)]!
    let left ← emit args[args.size - 2]!
    let right ← emit args.back!
    if isRat then
      let compare := if f == ``Eq then "rat_eq" else if f == ``Ne then "!rat_eq"
        else if f == ``LE.le then "rat_le" else "rat_lt"
      return ← rustCall compare #[left, right]
    let compare := if f == ``Eq then "==" else if f == ``Ne then "!="
      else if f == ``LE.le then "<=" else "<"
    return .binary compare left right
  if f == ``ite then
    requireArity f args 5
    return .ite (← emit args[1]!) (← emit args[3]!) (← emit args[4]!)
  if f == ``CRV.SignSplitBound.guard then
    requireArity f args 1
    return .matchTerm (.atom "res") [
      ("SignSplitBound::Guard(flag)", .binary "==" (.atom "flag") (← emit args[0]!)),
      ("_", .atom "false")]
  if f == ``CRV.SignSplitBound.bound then
    requireArity f args 2
    let quotient ← lowerQuotient emit args[1]!
    let operation := Term.binary "==" (.atom "o") (← emit args[0]!)
    return .matchTerm (.atom "res") [
      ("SignSplitBound::Bound { op: o, threshold }",
        .block "let q = threshold.view_rat()" (.binary "&&" operation quotient)),
      ("_", .atom "false")]
  let matching := slots.filter (·.source == f)
  unless matching.isEmpty do
    let candidates ← matching.filterM fun slot => do
      if let some order := slot.specialization then
        return args[0]?.any (·.eqv order.arguments[0]!)
      return true
    let [slot] := candidates | throwError "no unique specialization for {e}"
    let hasOwner := !slot.owner.isEmpty
    let arity := slot.arguments.size + (if hasOwner then 1 else 0)
    requireArity f args (arity + (slot.specialization.map (·.arguments.size)).getD 0)
    let actuals ← if let some order := slot.specialization then
        checkOrdering order args
        pure (args.extract order.arguments.size args.size)
      else pure args
    if hasOwner then
      requireDefEq (← inferType actuals[0]!) (← slotOwnerType slot)
      unless !slot.specName.isEmpty do throwError "unavailable as a spec call: {f}"
      let receiver ← match scope.find? actuals[0]! with
        | some binding => pure binding.code
        | none => atom (← emit actuals[0]!)
      if f == ``lowerLeQ || f == ``upperLeQ then
        let rhs ← match scope.find? actuals[1]! with
          | some { code, deref := true, .. } => pure code
          | _ => pure ("&" ++ (← atom (← emit actuals[1]!)))
        return ← rustCall (receiver ++ "." ++ slot.specName) #[.atom rhs]
      return ← rustCall (receiver ++ "." ++ slot.specName)
        (← (actuals.extract 1 actuals.size).mapM emit)
    if f == ``CRV.CmpOp.eval then
      return ← rustCall slot.specName (← actuals.mapM emit)
    throwError "unavailable as a spec call: {f}"
  throwError "unsupported expression {e}"

private structure Declaration where
  moduleName : String
  owner : String
  name : String
  kind : String
  source : String
  code : String

private def Declaration.print (decl : Declaration) : IO Unit :=
  LeanVerus.emit decl.moduleName decl.owner decl.name decl.kind decl.source decl.code

private def Slot.declaration (slot : Slot) (name kind code : String) : Declaration :=
  ⟨slot.moduleName, slot.owner, name, kind, (privateToUserName slot.source).toString, code⟩

private def clauses (heading : String) (items : Array String) : String :=
  if items.isEmpty then ""
  else "\n    " ++ heading ++ "\n" ++ String.join (items.toList.map fun item => "        " ++ item ++ ",\n")

private def contract (signature : String) (requiresClauses ensuresClauses : Array String) : String :=
  ((signature ++ (clauses "requires" requiresClauses).trimAsciiEnd.toString ++
    clauses "ensures" ensuresClauses).trimAsciiEnd).toString

private def compileSlot (slot : Slot) : MetaM (List Declaration) := do
  let info ← getConstInfo slot.source
  let some value := info.value? | throwError "definition body missing for {slot.source}"
  let value ← if let some order := slot.specialization then
      unless info.levelParams.length == 1 do
        throwError "expected one universe parameter in {slot.source}"
      unfoldDefinition (mkAppN (mkConst slot.source [.zero]) order.arguments)
    else
      unless info.levelParams.isEmpty do
        throwError "unexpected universe parameter in {slot.source}"
      pure value
  lambdaTelescope value fun parameters body => do
    let hasOwner := !slot.owner.isEmpty
    let dataParameters := parameters.extract (if hasOwner then 1 else 0) parameters.size
    unless parameters.size == slot.arguments.size + (if hasOwner then 1 else 0) do
      throwError "argument count changed for {slot.source}"
    let mut execArgs := #[]
    let mut specArgs := #[]
    let mut requiresClauses := #[]
    let mut actuals := #[]
    let mut scope : Scope := []
    if hasOwner then
      let self := parameters[0]!
      requireDefEq (← inferType self) (← slotOwnerType slot)
      let byValueEnum := ["LowerBound", "UpperBound", "RightBound", "SignSplitBound"].contains slot.owner
      scope := [⟨self.fvarId!, "self", byValueEnum⟩]
      let receiver := if slot.owner == "CmpOp" then "self" else "&self"
      execArgs := #[receiver]
      specArgs := #[receiver]
      unless slot.owner == "CmpOp" do
        requiresClauses := #["self.wf()"]
    for parameter in dataParameters, name in slot.arguments do
      let ty ← inferType parameter
      let bound := ty.eqv lowerType || ty.eqv upperType
      let borrowed := bound && hasOwner
      let (execTy, specTy, view, wf) ←
        if ty.isConstOf ``Rat then pure ("&ExactRat", "(int, int)", name ++ ".view_rat()", name ++ ".wf()")
        else if ty.isConstOf ``Int then pure ("&ExactInt", "int", name ++ ".view_int()", "")
        else if ty.isConstOf ``CRV.CmpOp then pure ("CmpOp", "CmpOp", name, "")
        else if borrowed then
          requireDefEq ty (← slotOwnerType slot)
          pure ("&Self", "&Self", name, name ++ ".wf()")
        else if bound then
          let rustTy := if ty.eqv lowerType then "LowerBound" else "UpperBound"
          pure ("&" ++ rustTy, rustTy, "*" ++ name, name ++ ".wf()")
        else if ty.eqv ratListType then
          let atView := name ++ "@"
          let quantified := "forall|i: int| 0 <= i < " ++ atView ++ ".len() ==> (#[trigger] " ++ atView ++ "[i]).wf()"
          pure ("&[ExactRat]", "Seq<ExactRat>", atView, quantified)
        else throwError "unsupported parameter {parameter} : {ty}"
      -- The exec and spec APIs intentionally use different names for this list.
      let specName := if slot.source == ``hellyDecisionQ && name == "excluded" then "excl" else name
      scope := ⟨parameter.fvarId!, specName, borrowed⟩ :: scope
      execArgs := execArgs.push (name ++ ": " ++ execTy)
      specArgs := specArgs.push (specName ++ ": " ++ specTy)
      actuals := actuals.push view
      unless wf.isEmpty do
        requiresClauses := requiresClauses.push wf
    let resultType ← inferType body
    let bound := resultType.eqv lowerType || resultType.eqv upperType
    let result ← match resultType with
      | .sort .zero => pure "bool"
      | .const ``Bool [] => pure "bool"
      | .const ``CRV.CmpOp [] => pure "CmpOp"
      | .const ``CRV.SignSplitBound [] => pure "SignSplitBound"
      | _ => if bound then pure "Self" else throwError "unsupported result type {resultType}"
    let relational := result == "SignSplitBound"
    let resultName := if result == "bool" && slot.probe.isNone then "b" else "res"
    if relational then
      specArgs := specArgs.push "res: SignSplitBound"
      actuals := actuals.push "res"
    let term ← if slot.source == ``containsRatElemQ then do
        let (list, target) ← listContainsArgs body
        let listName ← atom (← lower scope list)
        let targetName ← atom (← lower scope target)
        pure (.atom ("exists|i: int| 0 <= i < " ++ listName ++ ".len() && rat_eq((#[trigger] " ++
          listName ++ "[i]).view_rat(), " ++ targetName ++ ")"))
      else lower scope body
    let specType := if relational then "bool" else result
    let specs := if slot.specName.isEmpty then [] else [
      slot.declaration slot.specName "spec"
        ("pub open spec fn " ++ slot.specName ++ "(" ++ commaList specArgs ++ ") -> " ++
          specType ++ " {
    " ++ term.render 1 ++ "
}")]
    if slot.execName.isEmpty then return specs
    let execType := if slot.probe.isSome then "(bool, bool)" else result
    let argsText := if slot.probe.isSome then
        "
" ++ String.join (execArgs.toList.map fun arg => "    " ++ arg ++ ",
")
      else commaList execArgs
    let signature := "pub fn " ++ slot.execName ++ "(" ++ argsText ++ ") -> (" ++
      resultName ++ ": " ++ execType ++ ")"
    let appliedSpec := (if hasOwner then "self." else "") ++ slot.specName ++ "(" ++
      commaList actuals ++ ")"
    let ensuresClauses ← if let some probe := slot.probe then
        unless result == "bool" && !relational && !hasOwner && !slot.specName.isEmpty do
          throwError "unsupported result for secondary probe {probe}"
        let some probeSlot := slots.find? (·.source == probe) | throwError "unknown probe specification {probe}"
        unless probeSlot.owner.isEmpty && !probeSlot.specName.isEmpty && probeSlot.specialization.isNone do
          throwError "unsupported probe specification {probe}"
        forallTelescope (← getConstInfo probe).type fun arguments result => do
          unless arguments.size ≤ parameters.size && result.isProp do
            throwError "unexpected probe signature {probe}"
          for argument in arguments, parameter in parameters do
            requireDefEq (← inferType argument) (← inferType parameter)
          pure #["res.0 == " ++ appliedSpec,
            "res.1 == " ++ probeSlot.specName ++ "(" ++ commaList (actuals.extract 0 arguments.size) ++ ")"]
      else if relational then pure #["res.wf()", appliedSpec]
      else if bound && slot.specName.isEmpty then
        unless hasOwner do throwError "an owned bound result requires an explicit representation"
        requireDefEq resultType (← slotOwnerType slot)
        pure #["res.wf()", "res == (" ++ term.render 2 ++ ")"]
      else if !slot.specName.isEmpty then pure #[resultName ++ " == " ++ appliedSpec]
      else throwError "missing result specification for {slot.source}"
    return specs ++ [slot.declaration slot.execName "exec" (contract signature requiresClauses ensuresClauses)]

private structure Lemma where
  source : Name
  name : String

private def intervalLemmas : List Lemma := [
  ⟨``CrvBlock4.upper_at_anti, "lemma_upper_ok_anti"⟩,
  ⟨``CrvBlock4.lower_at_mono, "lemma_lower_ok_mono"⟩
]

private def compileLemma (entry : Lemma) : MetaM Declaration := do
  let .thmInfo info ← getConstInfo entry.source | throwError "expected a theorem"
  forallTelescope info.type fun parameters goal => do
    let some self := parameters[0]? | throwError "theorem is missing an interval"
    requireDefEq (← inferType self) (mkConst ``RV.Interval)
    let mut scope : Scope := [⟨self.fvarId!, "self", false⟩]
    let mut rustArgs := #["&self"]
    let mut requiresClauses := #["self.wf()"]
    let mut ratIndex := 0
    for parameter in parameters.extract 1 parameters.size do
      let ty ← inferType parameter
      if ty.isConstOf ``Rat then
        let some name := (#["a", "b"] : Array String)[ratIndex]?
          | throwError "unexpected rational theorem argument {parameter}"
        ratIndex := ratIndex + 1
        scope := ⟨parameter.fvarId!, name, false⟩ :: scope
        rustArgs := rustArgs.push (name ++ ": (int, int)")
        requiresClauses := requiresClauses.push (name ++ ".1 > 0")
      else if ← isProp ty then
        requiresClauses := requiresClauses.push ((← lower scope ty).render 2)
      else
        throwError "unsupported theorem argument {parameter} : {ty}"
    unless ratIndex == 2 do throwError "expected two rational theorem arguments"
    let signature := "pub proof fn " ++ entry.name ++ "(" ++ commaList rustArgs ++ ")"
    let result := (← lower scope goal).render 2
    return ⟨"interval", "Interval", entry.name, "proof",
      entry.source.toString, contract signature requiresClauses #[result]⟩

private def compileBoundTrans (source : Name) (name : String) : MetaM Declaration := do
  let .thmInfo info ← getConstInfo source | throwError "expected a theorem"
  forallTelescope info.type fun parameters goal => do
    let rustNames := #["a", "b", "c"]
    unless parameters.size == 5 do throwError "unexpected transitivity theorem arguments"
    let boundTy ← inferType parameters[0]!
    unless boundTy.eqv lowerType || boundTy.eqv upperType do
      throwError "expected a rational bound, found {boundTy}"
    let rustType := if boundTy.eqv lowerType then "LowerBound" else "UpperBound"
    let mut scope : Scope := []
    let mut args := #[]
    let mut requiresClauses := #[]
    for parameter in parameters.extract 0 3, name in rustNames do
      requireDefEq (← inferType parameter) boundTy
      scope := ⟨parameter.fvarId!, name, false⟩ :: scope
      args := args.push (name ++ ": " ++ rustType)
      requiresClauses := requiresClauses.push (name ++ ".wf()")
    for parameter in parameters.extract 3 5 do
      let ty ← inferType parameter
      unless ← isProp ty do throwError "expected a proposition, found {ty}"
      requiresClauses := requiresClauses.push ((← lower scope ty).render 2)
    let signature := "pub proof fn " ++ name ++ "(" ++ commaList args ++ ")"
    return ⟨"rqc", "", name, "proof", (privateToUserName source).toString,
      contract signature requiresClauses #[(← lower scope goal).render 2]⟩

private def checkAxioms (name : Name) : MetaM Unit := do
  let axioms ← collectAxioms name
  for usedAxiom in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains usedAxiom do
      throwError "unexpected axiom {usedAxiom} in {name}"

@[reducible] private def reversedRatLT : LT Rat where
  lt x y := y < x

private def requireRejection (test : String) (term : Expr) (diagnostic : String) : MetaM Unit := do
  let result ← try
      let _ ← lower [] term
      pure none
    catch err => pure (some (← err.toMessageData.toString))
  match result with
  | none => throwError "negative test {test} was accepted"
  | some message =>
    unless (message.splitOn diagnostic).length > 1 do
      throwError "negative test {test} failed with the wrong diagnostic: {message}"

run_meta do
  let zero := mkApp3 (mkConst ``OfNat.ofNat [.zero]) ratType (mkNatLit 0)
    (mkApp (mkConst ``Rat.instOfNat) (mkNatLit 0))
  requireRejection "reversed rational order"
    (mkApp4 (mkConst ``LT.lt [.zero]) ratType (mkConst ``reversedRatLT) zero zero)
    "expected Rat.instLT"
  requireRejection "unregistered operator" (mkApp (mkConst ``Nat.succ) (mkNatLit 1))
    "unsupported expression"
  let definitions ← slots.mapM fun slot => do
    try compileSlot slot
    catch err => throwError "{slot.source}: {err.toMessageData}"
  let bounds ← [(``lowerLeQ_trans, "lemma_le_lower_trans"),
    (``upperLeQ_trans, "lemma_le_upper_trans")].mapM fun (s, n) => compileBoundTrans s n
  let proofs ← intervalLemmas.mapM compileLemma
  for name in [``lowerLeQ_iff, ``upperLeQ_iff, ``maxLowerQ_eq, ``minUpperQ_eq,
      ``containsRatElemQ_iff, ``hellyProbe_iff_closedSingletonQ, ``lowerLeQ_trans, ``upperLeQ_trans,
      ``Representation.Interval.wf_ofLean, ``Representation.RightBound.wf_ofLean,
      ``Representation.LowerBound.wf_ofLean, ``Representation.UpperBound.wf_ofLean,
      ``Representation.SignSplitBound.wf_ofLean, ``Representation.LinearAtom.wf_ofLean,
      ``Representation.signSplitHoldsQ_iff] ++
      intervalLemmas.map (·.source) ++ slots.map (·.source) do
    checkAxioms name
  for decl in definitions.flatten ++ proofs ++ bounds do decl.print

end LeanVerus.Frontend
