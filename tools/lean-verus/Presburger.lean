import Emit
import PresburgerModel
import PresburgerTables
import NumericLower

open Lean Meta

namespace LeanVerus.Presburger

private structure Fun where
  source : Name
  target : String
  type : Name
  params : Nat
  sig : String
  recursive : Bool

private def functions : List Fun :=
  [⟨``polyView, "presburger_poly_binder_view", ``CRV.IntPoly, 1, "(f: IntPoly) -> IntPolyLinearityView", true⟩,
   ⟨``atomView, "presburger_atom_binder_view", ``CRV.IntArithAtom, 1, "(f: IntArithAtom) -> IntFormulaBinderView", false⟩,
   ⟨``binderView, "int_formula_binder_view", ``CRV.IntFormula, 2, "(f: IntFormula) -> IntFormulaBinderView", true⟩,
   ⟨``projectView, "presburger_query_project_view", ``CRV.LiaQueryPlan, 2, "(f: LiaQueryPlan) -> LiaQueryProjectView", true⟩,
   ⟨``affineQueryView, "lia_affine_query_view", ``CRV.LiaExecutableQuery, 2, "(q: LiaExecutableQuery) -> Option<LiaQueryProjectView>", false⟩,
   ⟨``CRV.IntFormula.wellFormedQ, "int_formula_intervals_wf_spec", ``CRV.IntFormula, 2, "(f: IntFormula) -> bool", true⟩,
   ⟨``atomModuliValid, "presburger_atom_moduli_valid", ``CRV.IntArithAtom, 1, "(f: IntArithAtom) -> bool", false⟩,
   ⟨``moduliValid, "int_formula_moduli_valid_spec", ``CRV.IntFormula, 2, "(f: IntFormula) -> bool", true⟩,
   ⟨``CRV.IntFormula.intBindsWhere, "presburger_int_binds_at", ``CRV.IntFormula, 2, "(depth: nat, f: IntFormula) -> bool", true⟩,
   ⟨``CRV.IntFormula.guardedAdomQ, "int_formula_guarded_adom_spec", ``CRV.IntFormula, 2, "(f: IntFormula) -> bool", true⟩,
   ⟨``CRV.IntFormula.horizon, "presburger_horizon", ``CRV.IntFormula, 2, "(f: IntFormula) -> (Option<(int, int)>, Option<(int, int)>)", true⟩]

private def variants : List (Name × (String × List Bool)) :=
  [(``PolyView.constant, ("IntPolyLinearityView::Const",[])),
   (``PolyView.var, ("IntPolyLinearityView::Var",[false])),
   (``PolyView.addOrSub, ("IntPolyLinearityView::AddOrSub",[true,true])),
   (``PolyView.mul, ("IntPolyLinearityView::Mul",[true,true])),
   (``BinderView.rel, ("IntFormulaBinderView::Rel",[])),
   (``BinderView.tp, ("IntFormulaBinderView::Tp",[false])),
   (``BinderView.cmp, ("IntFormulaBinderView::Cmp",[false,false])),
   (``BinderView.congr, ("IntFormulaBinderView::Congr",[false])),
   (``BinderView.unary, ("IntFormulaBinderView::Unary",[true])),
   (``BinderView.binary, ("IntFormulaBinderView::Binary",[true,true])),
   (``BinderView.exAdom, ("IntFormulaBinderView::ExAdom",[true])),
   (``BinderView.exZ, ("IntFormulaBinderView::ExZ",[true])),
   (``ProjectView.leaf, ("LiaQueryProjectView::Leaf",[])),
   (``ProjectView.unary, ("LiaQueryProjectView::Unary",[true])),
   (``ProjectView.binary, ("LiaQueryProjectView::Binary",[true,true])),
   (``ProjectView.project, ("LiaQueryProjectView::Project",[]))]

private structure Env where
  vars : List (FVarId × String) := []
  target : Option Expr := none

private def call (name : String) (args : List String) : String :=
  name ++ "(" ++ String.intercalate ", " args ++ ")"

private def operand (s : String) : String := "(" ++ s ++ ")"

private partial def lowerDepth (parent : Option Expr) (f : Expr) : MetaM String := do
  if parent == some f then return "depth"
  forallTelescope (← inferType f) fun xs _ => do
    unless xs.size == 1 do throwError "expected target binder: {f}"
    let v := xs[0]!
    let body := mkApp f v
    let ty ← inferType v
    unless ty.isAppOfArity ``Option 1 do throwError "expected Option binder: {f}"
    let outer := ty.getAppArgs[0]!
    let noneValue ← mkAppOptM ``Option.none #[some outer]
    let noneBody ← whnf (body.replaceFVar v noneValue)
    withLocalDeclD `w outer fun w => do
      let someV ← mkAppM ``Option.some #[w]
      let inherited ← whnf (body.replaceFVar v someV)
      if let some prev := parent then
        unless noneBody.isConstOf ``Bool.false && (← isDefEq inherited (mkApp prev w)) do
          throwError "unsupported target lift: {f}"
        return "depth + 1"
      else
        unless noneBody.isConstOf ``Bool.true && inherited.isConstOf ``Bool.false do
          throwError "unsupported initial guarded variable: {f}"
        return "0"

private partial def lower (env : Env) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if e.isFVar then
    let some text := env.vars.lookup e.fvarId! | throwError "unbound: {e}"
    return text
  if let .letE _ _ value body _ := e then return ← lower env (body.instantiate1 value)
  if let .proj ``Prod k pair := e then
    unless k < 2 do throwError "unexpected horizon projection: {e}"
    return (← lower env pair) ++ "." ++ toString k
  let some f := e.getAppFn.constName? | throwError "unsupported structural expression: {e}"
  let args := e.getAppArgs
  if let some func := functions.find? (·.source == f) then
    if f == ``CRV.IntFormula.intBindsWhere then
      unless args.size == 4 do throwError "unexpected guarded variable query: {e}"
      return call func.target [← lowerDepth env.target args[2]!, ← lower env args[3]!]
    unless args.size == func.params + 1 do throwError "unexpected recursion: {e}"
    return call func.target [← lower env args.back!]
  if let some (name, box) := variants.lookup f then
    let parameters := if f.getPrefix == ``ProjectView then 0 else 1
    unless args.size == parameters + box.length do
      throwError "unexpected projection constructor arity: {e}"
    if box.isEmpty then return name
    let values ← (args.extract parameters args.size).toList.mapM (lower env)
    return call name (List.zipWith (fun b value => if b then call "Box::new" [value] else value) box values)
  if e.isConstOf ``Bool.true then return "true"
  if e.isConstOf ``Bool.false then return "false"
  if (f == ``Bool.and || f == ``Bool.or) && args.size == 2 then
    return operand ((← lower env args[0]!) ++ (if f == ``Bool.and then " && " else " || ") ++ (← lower env args[1]!))
  if e.isAppOfArity ``Decidable.decide 2 then return ← lower env args[0]!
  if e.isAppOfArity ``LT.lt 4 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``instLTNat then
    return (← lower env args[2]!) ++ " < " ++ (← lower env args[3]!)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let some n := args[1]!.rawNatLit? | throwError "expected literal: {e}"
    unless n == 0 do throwError "only zero is used by Presburger structure models: {e}"
    if args[0]!.isConstOf ``Nat then return "0"
    if args[0]!.isConstOf ``Rat then return "rat_zero()"
    throwError "unsupported structural literal: {e}"
  if e.isAppOfArity ``CRV.intervalWellFormedQ 1 then
    return (← lower env args[0]!) ++ ".well_formed_spec()"
  if e.isAppOfArity ``Option.some 2 then return call "Some" [← lower env args[1]!]
  if e.isAppOfArity ``Option.none 1 then return "None"
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    return (← lower env args[2]!) ++ (if f == ``Prod.fst then ".0" else ".1")
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
    return ← lower env args[1]!
  if e.isAppOfArity ``ite 5 then
    return "if " ++ (← lower env args[1]!) ++ " { " ++ (← lower env args[3]!) ++
      " } else { " ++ (← lower env args[4]!) ++ " }"
  if e.isAppOfArity ``Prod.mk 4 then
    return operand ((← lower env args[2]!) ++ ", " ++ (← lower env args[3]!))
  if e.isAppOfArity ``CRV.upperSpan 1 then
    return call "presburger_upper_span" [← lower env args[0]!]
  if (f == ``CRV.Horizon.add || f == ``CRV.Horizon.max) && args.size == 2 then
    let name := if f == ``CRV.Horizon.add then "presburger_horizon_add" else "presburger_horizon_max"
    return call name [← lower env args[0]!, ← lower env args[1]!]
  if e.isAppOfArity ``List.any 3 then
    let some target := env.target | throwError "unbound guarded relation test: {e}"
    unless args[1]!.isAppOfArity ``List.finRange 1 do
      throwError "expected enumeration of relation tuple arguments: {e}"
    return ← lambdaTelescope args[2]! fun xs body => do
      unless xs.size == 1 && body.getAppFn == target && body.getAppNumArgs == 1 do
        throwError "unexpected guarded relation predicate: {body}"
      let field := body.getAppArgs[0]!
      unless field.getAppNumArgs == 1 && field.getAppArgs[0]! == xs[0]! do
        throwError "expected direct indexed relation argument: {field}"
      let values ← lower env field.getAppFn
      return "exists|k: int| 0 <= k < " ++ values ++ "@.len() && (#[trigger] " ++ values ++ "@[k]) as nat == depth"
  throwError "unsupported structural expression: {e}"

private def equation (fn : Fun) (eq : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eq).type fun _ goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "equation expected: {goal}"
    let args := goal.getAppArgs
    let lhs := args[1]!
    unless lhs.getAppFn.isConstOf fn.source do throwError "unexpected equation function: {lhs}"
    let raw := lhs.getAppArgs.back!
    let some ctor := raw.getAppFn.constName? | throwError "constructor expected: {raw}"
    let some schema := shapeFor fn.type ctor | throwError "unmapped constructor: {ctor}"
    let fields := raw.getAppArgs.extract fn.params raw.getAppNumArgs
    unless fields.size == schema.names.length do throwError "unexpected constructor signature: {ctor}"
    let mut vars := []
    for field in fields, (name, boxed) in schema.names do
      if name != "_" then
        let .fvar id := field | throwError "expected constructor field {field}"
        vars := (id, (if boxed then "*" else "") ++ name) :: vars
    let target := if fn.source == ``CRV.IntFormula.intBindsWhere then some lhs.getAppArgs[2]! else none
    let expression ← lower { vars, target } args[2]!
    return (ctor, schema.pattern fn.type.getString! (identifiers expression), expression)

private def emitFunction (fn : Fun) : MetaM Unit := do
  let some eqns ← getEqnsFor? fn.source | throwError "missing equations for {fn.source}"
  let rows ← eqns.toList.mapM (equation fn)
  let .inductInfo type ← getConstInfo fn.type | throwError "expected inductive source type"
  let names := rows.map fun (name, _, _) => name
  unless names.Nodup && names.length == type.ctors.length && names.all type.ctors.contains do
    throwError "incomplete constructor coverage for {fn.source}"
  let clauses := (rows.map fun (_, _, rhs) => rhs).eraseDups
  let arms := clauses.map fun rhs =>
    let pat := rows.filterMap fun (_, pattern, value) => if value == rhs then some pattern else none
    "        " ++ String.intercalate "\n            | " pat ++ " => " ++ rhs ++ ","
  let input := if fn.source == ``affineQueryView then "q" else "f"
  let code := "pub open spec fn " ++ fn.target ++ fn.sig ++
    (if fn.recursive then "\n    decreases f,\n" else " ") ++
    "{\n    match " ++ input ++ " {\n" ++ String.intercalate "\n" arms ++ "\n    }\n}"
  LeanVerus.emit "lia_rqc_philly" "" fn.target "spec" fn.source.toString code

private def emitSpec (target signature source body : String) : IO Unit :=
  LeanVerus.emit "lia_rqc_philly" "" target "spec" source
    ("pub open spec fn " ++ target ++ signature ++ " {\n" ++ body ++ "\n}")

private def emitCheckedHorizon : MetaM Unit := do
  let .defnInfo decl ← getConstInfo ``checkedHorizon | throwError "expected checked horizon model"
  lambdaTelescope decl.value fun xs expr => do
    unless xs.size == 3 && xs[2]!.isFVar do throwError "unexpected checked horizon signature"
    let text ← lower { vars := [(xs[2]!.fvarId!, "f")] } expr
    emitSpec "int_formula_horizon_spec" "(f: IntFormula) -> (Option<(int, int)>, Option<(int, int)>)"
      decl.name.toString ("    " ++ text)

private def emitOptionalHorizon : MetaM Unit := do
  let pair := mkConst ``LeanVerus.Numeric.Pair
  withLocalDeclD `x pair fun x => withLocalDeclD `y pair fun y => do
    let noneValue ← mkAppOptM ``Option.none #[some pair]
    let someX ← mkAppM ``Option.some #[x]
    let someY ← mkAppM ``Option.some #[y]
    for (source, rust) in [(``pairHorizonAdd, "add"), (``pairHorizonMax, "max")] do
      let run a b := mkApp2 (mkConst source) a b
      for (a,b) in [(noneValue,someY),(someX,noneValue),(noneValue,noneValue)] do
        unless ← withTransparency .all (isDefEq (run a b) noneValue) do
          throwError "unexpected infinite horizon result {source}"
      let raw ← whnf (run someX someY)
      let arm ← if source == ``pairHorizonAdd then do
          let sum := mkApp2 (mkConst ``LeanVerus.Numeric.rat_add) x y
          let expected ← mkAppM ``Option.some #[sum]
          unless ← isDefEq raw expected do throwError "unexpected horizon sum: {raw}"
          pure "Some(rat_add(x, y))"
        else do
          unless raw.isAppOfArity ``Option.some 2 do throwError "unexpected horizon maximum: {raw}"
          let cond := raw.getAppArgs[1]!
          let args := cond.getAppArgs
          unless cond.isAppOfArity ``ite 5 &&
              args[1]! == mkApp2 (mkConst ``LeanVerus.Numeric.rat_le) x y &&
              args[3]! == y && args[4]! == x do
            throwError "unexpected order in horizon maximum: {cond}"
          pure "Some(if rat_le(x, y) { y } else { x })"
      emitSpec ("presburger_horizon_" ++ rust)
        "(a: Option<(int, int)>, b: Option<(int, int)>) -> Option<(int, int)>" source.toString
        ("    match (a, b) {\n        (Some(x), Some(y)) => " ++ arm ++ ",\n        _ => None,\n    }")

private def emitUpperSpan : MetaM Unit := do
  let rat := mkConst ``Rat
  let openType := mkConst ``RV.Openness
  withLocalDeclD `a rat fun a => withLocalDeclD `b rat fun b =>
    withLocalDeclD `lo openType fun lo => withLocalDeclD `hi openType fun hi => do
      let eval endpt := mkApp (mkConst ``CRV.upperSpan) (mkApp4 (mkConst ``RV.Interval.mk) a lo endpt hi)
      let noneValue ← mkAppOptM ``Option.none #[some rat]
      let someValue ← mkAppM ``Option.some #[b]
      unless ← isDefEq (eval (mkConst ``RV.Upper.infinite)) noneValue do
        throwError "unexpected infinite interval span"
      unless ← isDefEq (eval (mkApp (mkConst ``RV.Upper.finite) b)) someValue do
        throwError "unexpected finite interval span"
      emitSpec "presburger_upper_span" "(i: Interval) -> Option<(int, int)>" (``CRV.upperSpan).toString
        "    match i.right {\n        RightBound::Infinite => None,\n        RightBound::Finite(b) => Some(b.view_rat()),\n    }"

private def emitRelations : MetaM Unit := do
  let source := ``SnapshotStorage.relations
  unless ((← getEnv).getProjectionFnInfo? source).isSome do
    throwError "expected physical snapshot row projection"
  LeanVerus.emit "lia_compiler" "IntSnapshot" "relations_spec" "spec" source.toString
    "pub closed spec fn relations_spec(&self) -> Seq<(String, Vec<Vec<ExactInt>>)> {\n    self.relations@\n}"
  LeanVerus.emit "lia_compiler" "IntSnapshot" "relations" "exec" source.toString
    "pub fn relations(&self) -> (out: &[(String, Vec<Vec<ExactInt>>)])\n    ensures\n        out@ == self.relations_spec(),"

private def emitSnapshot : MetaM Unit := do
  let .defnInfo decl ← getConstInfo ``snapshotContains | throwError "snapshot model missing"
  lambdaTelescope decl.value fun xs _ => do
    unless xs.size == 2 do throwError "unexpected snapshot membership model"
    let value := xs[1]!
    let relations := xs[0]!
    let expected ← elabSnapshot relations value
    let actual := mkApp2 (mkConst ``snapshotContains) relations value
    unless ← isDefEq actual expected do throwError "snapshot model does not use three bounded tuple indices"
    emitSpec "int_snapshot_contains_spec" "(snapshot: IntSnapshot, value: int) -> bool" decl.name.toString
      ("    let rels = snapshot.relations_spec();\n" ++
       "    exists|r: int, row: int, col: int|\n" ++
       "        0 <= r < rels.len() && 0 <= row < rels[r].1@.len() && 0 <= col < rels[r].1@[row]@.len()\n" ++
       "            && #[trigger] rels[r].1@[row]@[col].view_int() == value")
where
  elabSnapshot (rels value : Expr) : MetaM Expr := do
    let bound xs := do mkAppM ``Fin #[← mkAppM ``List.length #[xs]]
    let ex id ty (k : Expr → MetaM Expr) := withLocalDeclD id ty fun r => do
      mkAppM ``Exists #[← mkLambdaFVars #[r] (← k r)]
    ex `r (← bound rels) fun r => do
      let rows ← mkAppM ``List.get #[rels,r]
      ex `row (← bound rows) fun row => do
        let cols ← mkAppM ``List.get #[rows,row]
        ex `col (← bound cols) fun col => do
          mkEq (← mkAppM ``List.get #[cols,col]) value

run_meta do
  functions.forM emitFunction
  emitCheckedHorizon
  emitOptionalHorizon
  emitUpperSpan
  emitRelations
  emitSnapshot

end LeanVerus.Presburger
