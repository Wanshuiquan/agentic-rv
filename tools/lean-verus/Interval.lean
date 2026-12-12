module

import CrvBase
import Lean
import all Emit

namespace LeanVerus.Interval

open Lean Meta

private def nonemptyQ (interval : RV.Interval) : Prop :=
  match interval.right with
  | .infinite => True
  | .finite u =>
    interval.left < u ∨
      (interval.left = u ∧ interval.leftOpen = .closed ∧ interval.rightOpen = .closed)

private def wellFormedQ (interval : RV.Interval) : Prop :=
  (0 : Rat) ≤ interval.left ∧ nonemptyQ interval

private theorem nonemptyQ_iff (interval : RV.Interval) :
    nonemptyQ interval ↔ interval.Nonempty := by
  unfold RV.Interval.Nonempty
  cases right : interval.right with
  | infinite =>
    simp only [nonemptyQ, right, true_iff]
    refine ⟨(interval.left : ℝ) + 1, ?_⟩
    cases leftOpen : interval.leftOpen <;>
      simp only [RV.Interval.Contains, right, leftOpen, and_true] <;> linarith
  | finite u =>
    simp only [nonemptyQ, right]
    constructor
    · rintro (strict | ⟨point, leftClosed, rightClosed⟩)
      · have strictReal : (interval.left : ℝ) < (u : ℝ) := by exact_mod_cast strict
        refine ⟨((interval.left : ℝ) + (u : ℝ)) / 2, ?_⟩
        cases leftOpen : interval.leftOpen <;> cases rightOpen : interval.rightOpen <;>
          simp only [RV.Interval.Contains, right, leftOpen, rightOpen] <;>
          constructor <;> linarith
      · exact ⟨(u : ℝ), by simp [RV.Interval.Contains, right, leftClosed, rightClosed, point]⟩
    · rintro ⟨x, contains⟩
      cases leftOpen : interval.leftOpen <;> cases rightOpen : interval.rightOpen <;>
        simp only [RV.Interval.Contains, right, leftOpen, rightOpen] at contains
      · exact Or.inl (by exact_mod_cast lt_trans contains.1 contains.2)
      · exact Or.inl (by exact_mod_cast lt_of_lt_of_le contains.1 contains.2)
      · exact Or.inl (by exact_mod_cast lt_of_le_of_lt contains.1 contains.2)
      · have ordered : interval.left ≤ u := by exact_mod_cast le_trans contains.1 contains.2
        rcases lt_or_eq_of_le ordered with strict | point
        · exact Or.inl strict
        · exact Or.inr ⟨point, rfl, rfl⟩

private theorem wellFormedQ_iff (interval : RV.Interval) :
    wellFormedQ interval ↔ interval.WellFormed :=
  and_congr Iff.rfl (nonemptyQ_iff interval)

private def unboundedQ (left : Rat) (leftOpen : RV.Openness) : RV.Interval :=
  ⟨left, leftOpen, .infinite, .open⟩

private theorem unboundedQ_closed (left : Rat) :
    unboundedQ left .closed = RV.Interval.unbounded left := rfl

private theorem unboundedQ_open (left : Rat) :
    unboundedQ left .open = RV.Interval.unboundedOpen left := rfl

private def cloneQ (interval : RV.Interval) : RV.Interval :=
  interval

private theorem cloneQ_eq (interval : RV.Interval) : cloneQ interval = interval := rfl

private theorem pointWF (c : Rat) (hc : 0 ≤ c) : (RV.Interval.point c).WellFormed := by
  apply (wellFormedQ_iff _).mp
  simp [wellFormedQ, nonemptyQ, RV.Interval.point, RV.Interval.closed, hc]


private abbrev Scope := List (FVarId × String)

private def expected (actual target : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual target) do
    throwError "expected {target}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def valOf (name : Name) : MetaM Expr := do
  let .defnInfo decl ← getConstInfo name | throwError "expected definition {name}"
  return decl.value

private def indent (level : Nat) : String := String.ofList (List.replicate (level * 4) ' ')

private partial def lower (scope : Scope) (raw : Expr) (level : Nat := 2) : MetaM String := do
  let e := raw.headBeta.consumeMData
  if e.isFVar then
    let some text := scope.lookup e.fvarId! | throwError "unbound interval model variable {e}"
    return text
  if let some matcher ← matchMatcherApp? e then
    let some source := matcher.discrs[0]? | throwError "missing interval bound"
    unless matcher.discrs.size == 1 && matcher.remaining.isEmpty do
      throwError "expected a single interval upper bound discriminant"
    expected (← inferType source) (mkConst ``RV.Upper)
    let info ← getConstInfoInduct ``RV.Upper
    unless info.ctors.length == 2 && info.ctors.contains ``RV.Upper.infinite &&
        info.ctors.contains ``RV.Upper.finite do
      throwError "unexpected upper bound variants"
    let scrutinee ← lower scope source level
    let specialize (bound : Expr) := { matcher with discrs := #[bound] }.toExpr
    let .reduced infinite ← reduceMatcher? (specialize (mkConst ``RV.Upper.infinite))
      | throwError "the infinite branch did not reduce"
    let infinite ← lower scope infinite (level + 1)
    let finite ← withLocalDeclD `u (mkConst ``Rat) fun u => do
      let .reduced branch ← reduceMatcher? (specialize (mkApp (mkConst ``RV.Upper.finite) u))
        | throwError "the finite branch did not reduce"
      lower ((u.fvarId!, "u.view_rat()") :: scope) branch (level + 2)
    return "match " ++ scrutinee ++ " {\n" ++ indent (level + 1) ++
      "RightBound::Infinite => " ++ infinite ++ ",\n" ++ indent (level + 1) ++
      "RightBound::Finite(u) => {\n" ++ indent (level + 2) ++ finite ++
      "\n" ++ indent (level + 1) ++ "}\n" ++ indent level ++ "}"
  let emit (expr : Expr) := lower scope expr level
  match e.getAppFn.constName? with
  | some ``nonemptyQ =>
    let _ ← appArgs e ``nonemptyQ 1
    lower scope (← unfoldDefinition e) level
  | some ``True => return "true"
  | some ``OfNat.ofNat =>
    let args ← appArgs e ``OfNat.ofNat 3
    expected args[0]! (mkConst ``Rat)
    unless args[1]!.rawNatLit? == some 0 do throwError "unexpected rational literal {e}"
    expected args[2]! (mkApp (mkConst ``Rat.instOfNat) args[1]!)
    return "rat_zero()"
  | some ``RV.Interval.left | some ``RV.Interval.right |
      some ``RV.Interval.leftOpen | some ``RV.Interval.rightOpen =>
    let head := e.getAppFn.constName!
    let args ← appArgs e head 1
    let member :=
      if head == ``RV.Interval.left then "left.view_rat()"
      else if head == ``RV.Interval.right then "right"
      else if head == ``RV.Interval.leftOpen then "left_open"
      else "right_open"
    return (← emit args[0]!) ++ "." ++ member
  | some ``And | some ``Or =>
    let head := e.getAppFn.constName!
    let args ← appArgs e head 2
    let a ← emit args[0]!
    let b ← emit args[1]!
    let op := if head == ``And then "&&" else "||"
    return "(" ++ a ++ " " ++ op ++ " " ++ b ++ ")"
  | some ``Eq | some ``LE.le | some ``LT.lt =>
    let head := e.getAppFn.constName!
    let eq := head == ``Eq
    let args ← appArgs e head (if eq then 3 else 4)
    if eq && args[0]!.isConstOf ``RV.Openness then
      if args[2]!.isConstOf ``RV.Openness.closed then return "!" ++ (← emit args[1]!)
      if args[2]!.isConstOf ``RV.Openness.open then return ← emit args[1]!
      throwError "expected a constant interval openness"
    expected args[0]! (mkConst ``Rat)
    unless eq do
      expected args[1]! (mkConst (if head == ``LE.le then ``Rat.instLE else ``Rat.instLT))
    let comparison := if eq then "rat_eq" else if head == ``LE.le then "rat_le" else "rat_lt"
    return comparison ++ "(" ++ (← emit args[args.size - 2]!) ++ ", " ++ (← emit args.back!) ++ ")"
  | _ => throwError "unsupported interval model expression {e}"

private def openness (scope : Scope) (e : Expr) : MetaM String := do
  if e.isConstOf ``RV.Openness.closed then return "false"
  if e.isConstOf ``RV.Openness.open then return "true"
  expected (← inferType e) (mkConst ``RV.Openness)
  lower scope e

private def intervalOutput (scope : Scope) (e : Expr) : MetaM (Array String) := do
  let e ← if e.isAppOfArity ``RV.Interval.closed 2 then unfoldDefinition e else pure e
  let fields ← appArgs e ``RV.Interval.mk 4
  let left ← lower scope fields[0]!
  let leftOpen ← openness scope fields[1]!
  let right := fields[2]!
  let upper ← if right.isConstOf ``RV.Upper.infinite then
      pure "matches!(res.right, RightBound::Infinite)"
    else do
      let args ← appArgs right ``RV.Upper.finite 1
      let target ← lower scope args[0]!
      pure ("match res.right {\n" ++
        "            RightBound::Finite(u) => rat_eq(u.view_rat(), " ++ target ++ "),\n" ++
        "            RightBound::Infinite => false,\n        }")
  let rightOpen ← openness scope fields[3]!
  return #["rat_eq(res.left.view_rat(), " ++ left ++ ")", "res.left_open == " ++ leftOpen,
    upper, "res.right_open == " ++ rightOpen]

private def clauses (heading : String) (items : Array String) : String :=
  if items.isEmpty then ""
  else "\n    " ++ heading ++ "\n        " ++
    String.intercalate ",\n        " items.toList ++ ","

private def contract (signature : String) (pre post : Array String) : String :=
  signature ++ clauses "requires" pre ++ clauses "ensures" post

private def emit (owner name kind : String) (source : Name) (code : String) : IO Unit :=
  LeanVerus.emit "interval" owner name kind (privateToUserName source).toString code

private def typeOfPointWellFormed (parameter : Expr) : MetaM Expr := do
  let .thmInfo info ← getConstInfo ``pointWF | throwError "missing point well-formedness proof"
  forallTelescope info.type fun params goal => do
    unless params.size == 2 do throwError "point proof argument count changed"
    expected (← inferType params[0]!) (mkConst ``Rat)
    let expectedGoal := mkApp (mkConst ``RV.Interval.WellFormed)
      (mkApp (mkConst ``RV.Interval.point) params[0]!)
    expected goal expectedGoal
    return (← inferType params[1]!).replaceFVar params[0]! parameter

private structure Constructor where
  source : Name
  name : String
  arguments : Array String
  requireWellFormedPoint : Bool := false

private def ctorRecords : List Constructor := [
  ⟨``RV.Interval.point, "closed_point", #["c"], true⟩,
  ⟨``RV.Interval.closed, "closed", #["left", "right"], false⟩,
  ⟨``unboundedQ, "unbounded", #["left", "left_open"], false⟩
]

private def compileConstructor (entry : Constructor) : MetaM (Name × String × String) := do
  lambdaTelescope (← valOf entry.source) fun params body => do
    unless params.size == entry.arguments.size do
      throwError "{entry.source} argument count changed"
    expected (← inferType body) (mkConst ``RV.Interval)
    let mut args := #[]
    let mut pre := #[]
    let mut scope : Scope := []
    for parameter in params, name in entry.arguments do
      let ty ← inferType parameter
      if ty.isConstOf ``Rat then
        scope := (parameter.fvarId!, name ++ ".view_rat()") :: scope
        args := args.push (name ++ ": ExactRat")
        pre := pre.push (name ++ ".wf()")
      else if ty.isConstOf ``RV.Openness then
        scope := (parameter.fvarId!, name) :: scope
        args := args.push (name ++ ": bool")
      else
        throwError "unexpected interval constructor argument {parameter} : {ty}"
    let geometry ← intervalOutput scope body
    let mut post := #[if entry.requireWellFormedPoint then "res.well_formed_spec()" else "res.wf()"]
    if entry.requireWellFormedPoint then
      let some point := params[0]? | throwError "missing point parameter"
      pre := pre.push (← lower scope (← typeOfPointWellFormed point))
    post := post ++ geometry
    let signature := "pub fn " ++ entry.name ++ "(" ++ String.intercalate ", " args.toList ++ ") -> (res: Self)"
    return (entry.source, entry.name, contract signature pre post)

private def compileWellFormed : MetaM String := do
  lambdaTelescope (← valOf ``wellFormedQ) fun params body => do
    unless params.size == 1 do throwError "interval well-formedness arity changed"
    expected (← inferType params[0]!) (mkConst ``RV.Interval)
    unless ← isProp body do throwError "interval well-formedness must be a proposition"
    let semantic ← lower [(params[0]!.fvarId!, "self")] body 2
    return "pub open spec fn well_formed_spec(&self) -> bool {\n" ++
      "    self.wf()\n        && " ++ semantic ++ "\n}"

private def compileClone : MetaM String := do
  lambdaTelescope (← valOf ``cloneQ) fun params body => do
    unless params.size == 1 && body == params[0]! do
      throwError "interval clone must preserve its input"
    expected (← inferType body) (mkConst ``RV.Interval)
    return contract "pub fn clone_interval(&self) -> (res: Self)" #["self.wf()"] #["res == *self"]

private def checkAxioms (name : Name) : MetaM Unit := do
  for usedAxiom in ← collectAxioms name do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains usedAxiom do
      throwError "unexpected axiom {usedAxiom} in {name}"

run_meta do
  for name in [``nonemptyQ_iff, ``wellFormedQ_iff, ``unboundedQ_closed, ``unboundedQ_open,
      ``cloneQ_eq, ``pointWF] ++ ctorRecords.map (·.source) do
    checkAxioms name
  let constructors ← ctorRecords.mapM compileConstructor
  let wellFormed ← compileWellFormed
  let clone ← compileClone
  emit "Interval" "well_formed_spec" "spec" ``wellFormedQ wellFormed
  emit "Interval" "is_well_formed" "exec" ``wellFormedQ
    (contract "pub fn is_well_formed(&self) -> (b: bool)" #[] #["b == self.well_formed_spec()"])
  for (source, name, code) in constructors do
    emit "Interval" name "exec" source code
  emit "Interval" "clone_interval" "exec" ``cloneQ clone

end LeanVerus.Interval
