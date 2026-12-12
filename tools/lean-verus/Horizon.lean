import Emit
import CrvBlock1.HorizonLocality

open Lean Meta

namespace LeanVerus.Horizon

private abbrev Scope := List (FVarId × String)

private def ratType : Expr := mkConst ``Rat
private def horizonType : Expr := mkApp (mkConst ``Option [0]) ratType
private def noneRat : Expr := mkApp (mkConst ``Option.none [0]) ratType
private def someRat (x : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) ratType x

/-- This records the branching semantics of the standard rational max instance
    used when emitting the Rust comparison and choice. -/
theorem ratMax_eq (x y : ℚ) : max x y = if x ≤ y then y else x := rfl

/-- The expected terms fix the concrete rational operation instances. -/
def ratAddImplementation (x y : ℚ) : ℚ := x + y
def ratMaxImplementation (x y : ℚ) : ℚ := max x y

private partial def ratTerm (scope : Scope) (e : Expr) : MetaM String := do
  let e := e.consumeMData
  if let .fvar id := e then
    let some text := scope.lookup id | throwError "unsupported horizon coordinate {e}"
    return text
  let args := e.getAppArgs
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Max.max 4 then
    let x := args[args.size - 2]!
    let y := args[args.size - 1]!
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let expected := mkApp2 (mkConst (if isAdd then ``ratAddImplementation else ``ratMaxImplementation)) x y
    unless ← withTransparency .all (isDefEq e expected) do
      throwError "unexpected arithmetic instance in horizon payload {e}"
    let a ← ratTerm scope x
    let b ← ratTerm scope y
    if isAdd then
      return s!"rat_add({a}, {b})"
    return "if rat_le(" ++ a ++ ", " ++ b ++ ") { " ++ b ++ " } else { " ++ a ++ " }"
  throwError "unsupported symbolic rational horizon payload {e}"

private def validateSource (name : Name) (types : List Expr) : MetaM Unit := do
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do
    throwError "expected monomorphic horizon definition {name}"
  forallTelescope info.type fun xs target => do
    unless xs.size == types.length do
      throwError "unexpected horizon arity for {name}"
    for arg in xs, expected in types do
      unless ← isDefEq (← inferType arg) expected do
        throwError "unexpected horizon argument {← inferType arg} for {name}"
    unless ← isDefEq target horizonType do
      throwError "unexpected result type {target} for {name}"

private def renderArm (patterns : List String) (payload : Option String) : String :=
  let (resultPattern, resultExpr) := match payload with
    | none => ("None", "true")
    | some value => ("Some(z)", s!"rat_eq(z.view_rat(), {value})")
  s!"            ({String.intercalate ", " (patterns ++ [resultPattern])}) => {resultExpr},"

private def emittedResult (source : Name) (args : Array Expr) (scope : Scope) :
    MetaM (Option String) := do
  let body ← withTransparency .all (whnf (mkAppN (mkConst source) args))
  if body.isAppOfArity ``Option.none 1 then
    return none
  if body.isAppOfArity ``Option.some 2 then
    return some (← ratTerm scope body.getAppArgs[1]!)
  throwError "horizon case did not reduce to an option constructor: {body}"

private def resultCondition (args : List String) (arms : List String) : String :=
  let lhs := String.intercalate ", " (args ++ ["res"])
  s!"        match ({lhs}) " ++ "{\n" ++ String.intercalate "\n" arms ++
    "\n            _ => false,\n        },"

private def combine (source : Name) (name : String) : MetaM Unit := do
  validateSource source [horizonType, horizonType]
  let code ← withLocalDeclD `x ratType fun x => withLocalDeclD `y ratType fun y => do
    let scope := [(x.fvarId!, "x.view_rat()"), (y.fvarId!, "y.view_rat()")]
    let aCases := [("None", noneRat), ("Some(x)", someRat x)]
    let bCases := [("None", noneRat), ("Some(y)", someRat y)]
    let arms ← aCases.flatMapM fun (aPat, a) => bCases.mapM fun (bPat, b) => do
      let payload ← emittedResult source #[a, b] scope
      return renderArm [aPat, bPat] payload
    return s!"pub fn {name}(a: &Option<ExactRat>, b: &Option<ExactRat>) -> (res: Option<ExactRat>)\n" ++
      "    requires\n" ++
      "        match *a { Some(x) => x.wf(), None => true },\n" ++
      "        match *b { Some(y) => y.wf(), None => true },\n" ++
      "    ensures\n" ++
      "        match res { Some(z) => z.wf(), None => true },\n" ++
      resultCondition ["*a", "*b"] arms
  LeanVerus.emit "formula" "" name "exec" source.toString code

private def intervalUpperSpan : MetaM Unit := do
  let source := ``CRV.upperSpan
  let openness := mkConst ``RV.Openness
  validateSource source [mkConst ``RV.Interval]
  let arms ←
    withLocalDeclD `left ratType fun left =>
    withLocalDeclD `x ratType fun right =>
    withLocalDeclD `leftOpen openness fun leftOpen =>
    withLocalDeclD `rightOpen openness fun rightOpen => do
      let scope := [(right.fvarId!, "x.view_rat()")]
      let cases := [("RightBound::Infinite", mkConst ``RV.Upper.infinite),
        ("RightBound::Finite(x)", mkApp (mkConst ``RV.Upper.finite) right)]
      cases.mapM fun (pattern, bound) => do
        let interval := mkApp4 (mkConst ``RV.Interval.mk) left leftOpen bound rightOpen
        let payload ← emittedResult source #[interval] scope
        return renderArm [pattern] payload
  let name := "interval_upper_span"
  let code := s!"pub fn {name}(interval: &Interval) -> (res: Option<ExactRat>)\n" ++
    "    requires\n        interval.wf(),\n" ++
    "    ensures\n        match res { Some(z) => z.wf(), None => true },\n" ++
    resultCondition ["interval.right"] arms
  LeanVerus.emit "formula" "" name "exec" source.toString code

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ratMax_eq, ``CRV.Horizon.add, ``CRV.Horizon.max, ``CRV.upperSpan] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "unexpected axioms in {decl}: {unexpected}"
  combine ``CRV.Horizon.add "horizon_add"
  combine ``CRV.Horizon.max "horizon_max"
  intervalUpperSpan

end LeanVerus.Horizon
