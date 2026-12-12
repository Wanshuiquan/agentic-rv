import Emit
import PresburgerTables
import PresburgerEnvModel

open Lean Meta

namespace LeanVerus.Presburger

private structure Slot where
  source : Name
  target : String
  input : Name
  arity : Nat
  bounded : Bool

private def slots : List Slot :=
  [⟨``polyEnvLen, "presburger_poly_env_len", ``CRV.IntPoly, 1, true⟩,
   ⟨``affineEnvLen, "presburger_affine_env_len", ``CRV.ConstIntAffineExpr, 1, true⟩,
   ⟨``atomEnvLen, "presburger_atom_env_len", ``CRV.IntArithAtom, 1, false⟩,
   ⟨``constAtomEnvLen, "presburger_const_atom_env_len", ``CRV.ConstIntAtom, 1, false⟩,
   ⟨``parametricAtomEnvLen, "presburger_parametric_atom_env_len", ``CRV.ParametricLiaAtom, 1, false⟩,
   ⟨``parametricEnvLen, "presburger_parametric_env_len", ``CRV.ParametricLiaMatrix, 1, true⟩,
   ⟨``formulaEnvLen, "presburger_formula_env_len", ``CRV.IntFormula, 2, true⟩,
   ⟨``queryEnvLen, "presburger_query_env_len", ``CRV.LiaQueryPlan, 2, true⟩,
   ⟨``executableEnvLen, "presburger_exec_env_len", ``CRV.LiaExecutableQuery, 2, true⟩]

private structure Env where
  vars : List (FVarId × String) := []
  index : Option Expr := none

private def call (name : String) (values : List String) : String :=
  name ++ "(" ++ String.intercalate ", " values ++ ")"

private def bind (env : Env) (x : Expr) (value : String) : MetaM Env :=
  if let .fvar id := x then pure {env with vars := (id, value) :: env.vars}
  else throwError "expected a local environment variable: {x}"

private def zeroNat (expr : Expr) : MetaM Bool :=
  isDefEq expr (mkRawNatLit 0)

private def depthFn (env : Env) (fn : Expr) : MetaM Unit := do
  let some root := env.index | throwError "missing variable index encoder"
  unless fn == root || (fn.isAppOfArity ``binderIndex 2 && fn.getAppArgs[1]! == root) do
    throwError "unexpected variable index encoding {fn}"

private partial def lower (env : Env) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if let .fvar id := e then
    let some text := env.vars.lookup id | throwError "unbound: {e}"
    return text
  if env.index == some e.getAppFn && e.getAppNumArgs == 1 then
    return "(" ++ (← lower env e.getAppArgs[0]!) ++ " as nat)"
  let some f := e.getAppFn.constName? | throwError "unsupported environment expression: {e}"
  let args := e.getAppArgs
  if let some slot := slots.find? (·.source == f) then
    unless args.size == slot.arity + 4 do throwError "unexpected environment recursion: {e}"
    depthFn env args[args.size-2]!
    return call slot.target [← lower env args[args.size-3]!, ← lower env args.back!]
  if e.isAppOfArity ``varReq 3 then
    unless (← lower env args[0]!) == "limit" do throwError "unexpected variable limit: {e}"
    return call "presburger_var_req" [← lower env args[1]!, ← lower env args[2]!]
  if e.isAppOfArity ``slopeEnvLen 5 then
    depthFn env args[3]!
    return call "presburger_slope_env_len" [← lower env args[2]!, ← lower env args[4]!]
  if e.isAppOfArity ``Max.max 4 || e.isAppOfArity ``Min.min 4 then
    let a := args[2]!
    let b := args[3]!
    unless args[0]!.isConstOf ``Nat && (← isDefEq e (← mkAppM f #[a,b])) do
      throwError "unexpected environment bound operation: {e}"
    if f == ``Max.max then
      return call "presburger_env_max" [← lower env a, ← lower env b]
    -- Only the max index saturation uses min. Preserve the comparison
    -- structure rather than relying on coercions between nat and int.
    let x ← lower env a
    let y ← lower env b
    return "if " ++ x ++ " <= " ++ y ++ " { " ++ x ++ " } else { " ++ y ++ " }"
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let a := args[4]!
    let b := args[5]!
    unless (args.extract 0 3).all (·.isConstOf ``Nat) && (← isDefEq e (← mkAppM f #[a,b])) do
      throwError "unexpected Nat arithmetic: {e}"
    let x ← lower env a
    let y ← lower env b
    if f == ``HAdd.hAdd then return "(" ++ x ++ " + " ++ y ++ ")"
    return "(if " ++ x ++ " < " ++ y ++ " { 0nat } else { (" ++ x ++ " - " ++ y ++ ") as nat })"
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Nat then
    let some n := args[1]!.rawNatLit? | throwError "expected environment literal: {e}"
    unless ← isDefEq args[2]! (mkApp (mkConst ``instOfNatNat) args[1]!) do
      throwError "unexpected instance for natural literal: {e}"
    return toString n ++ "nat"
  if let .lit (.natVal n) := e then return toString n ++ "nat"
  if e.isAppOfArity ``tupleEnvLen 4 then
    let itemType := args[0]!
    let typeStr ← if itemType.isAppOfArity ``CRV.ConstIntAffineExpr 1 then pure "ConstIntAffineExpr"
                else if itemType.isFVar then pure "usize"
                else throwError "unexpected tuple element: {itemType}"
    let funExpr := args[1]!
    let sequence ← lower env args[3]!
    return ← withLocalDeclD `value itemType fun v => do
      let code ← lower (← bind env v "v") (funExpr.beta #[v])
      return sequence ++ "@.fold_left(0nat, |acc: nat, v: " ++ typeStr ++ "| presburger_env_max(acc, " ++ code ++ "))"
  throwError "unsupported environment model expression: {e}"

private def compileEquation (s : Slot) (eq : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eq).type fun _ goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "expected environment equation: {goal}"
    let lhs := goal.getAppArgs[1]!
    unless lhs.isAppOfArity s.source (s.arity + 4) do throwError "unexpected equation head: {lhs}"
    let args := lhs.getAppArgs
    let f := args.back!
    let some ctor := f.getAppFn.constName? | throwError "expected constructor equation: {f}"
    let some shape := shapeFor s.input ctor | throwError "unexpected runtime index shape: {ctor}"
    let fields := f.getAppArgs.extract s.arity f.getAppNumArgs
    unless fields.size == shape.names.length do throwError "unexpected entry fields: {f}"
    let env ← bind {index := some args[args.size-2]!} args[args.size-3]! "depth"
    let env ← bind env args[args.size-(if s.arity == 1 then 4 else 5)]! "limit"
    let mut env := env
    for v in fields, (field, child) in shape.names do
      if field != "_" then
        env ← bind env v (if child then "*" ++ field else field)
    let code ← lower env goal.getAppArgs[2]!
    return (ctor, shape.pattern s.input.getString! (identifiers code), code)

private def emit (target source code : String) : IO Unit :=
  LeanVerus.emit "lia_compiler" "" target "spec" source ("pub open spec fn " ++ target ++ code)

private def emitMain (s : Slot) : MetaM Unit := do
  let .inductInfo ty ← getConstInfo s.input | throwError "expected inductive environment shape"
  let some eqns ← getEqnsFor? s.source | throwError "missing equations for {s.source}"
  let rows ← eqns.toList.mapM (compileEquation s)
  let names := rows.map fun (name,_,_) => name
  unless names.length == ty.ctors.length && names.Nodup && names.all ty.ctors.contains do
    throwError "environment model has incomplete constructor coverage"
  let cases := (rows.map fun (_,_,code) => code).eraseDups
  let clauses := cases.map fun code =>
    let pat := rows.filterMap fun (_, pattern, rhs) => if rhs == code then some pattern else none
    "        " ++ String.intercalate "\n            | " pat ++ " => " ++ code ++ ","
  let text := "(depth: nat, f: " ++ s.input.getString! ++ ") -> nat" ++
    (if s.bounded then "\n    decreases f,\n" else " ") ++
    "{\n    match f {\n" ++ String.intercalate "\n" clauses ++ "\n    }\n}"
  emit s.target s.source.toString text

private def emitVarReq : MetaM Unit := do
  let source := ``varReq
  let .defnInfo decl ← getConstInfo source | throwError "expected capacity model"
  lambdaTelescope decl.value fun xs rhs => do
    unless xs.size == 3 do throwError "wrong capacity model inputs"
    let env ← bind {} xs[0]! "(usize::MAX as nat)"
    let env ← bind env xs[1]! "depth"
    let env ← bind env xs[2]! "v"
    let code ← lower env rhs
    emit "presburger_var_req" source.toString ("(depth: nat, v: nat) -> nat {\n    " ++ code ++ "\n}")

private def emitOptional : MetaM Unit := do
  forallTelescope (← getConstInfo ``slopeEnvLen).type fun xs _ => do
    unless xs.size == 5 do throwError "unexpected optional slope model"
    let vals := xs.extract 0 4
    let typeof := mkApp (mkConst ``CRV.IntPoly) vals[0]!
    let noneValue ← mkAppOptM ``Option.none #[some typeof]
    let applyTo q := mkAppN (mkConst ``slopeEnvLen) (vals.push q)
    unless ← zeroNat (applyTo noneValue) do throwError "absent slope should require no variables"
    withLocalDeclD `p typeof fun p => do
      let someP ← mkAppM ``Option.some #[p]
      let expected := mkAppN (mkConst ``polyEnvLen) (vals.push p)
      unless ← isDefEq (applyTo someP) expected do throwError "unexpected slope requirement"
      emit "presburger_slope_env_len" (``slopeEnvLen).toString
        "(depth: nat, slope: Option<IntPoly>) -> nat {\n    match slope {\n        Some(p) => presburger_poly_env_len(depth, p),\n        None => 0,\n    }\n}"

private def emitEntry : MetaM Unit := do
  for (source, name, input, binder) in
      [(``formulaMinEnvLen, "int_formula_min_env_spec", "IntFormula", "f"),
       (``executableMinEnvLen, "lia_query_min_env_spec", "LiaExecutableQuery", "q")] do
    let .defnInfo decl ← getConstInfo source | throwError "expected root environment model"
    lambdaTelescope decl.value fun xs body => do
      unless xs.size == 5 do throwError "unexpected root environment parameters"
      let env ← bind { index := some xs[3]! } xs[4]! binder
      let code ← lower env body
      emit name source.toString ("(" ++ binder ++ ": " ++ input ++ ") -> nat {\n    " ++ code ++ "\n}")

private def checkTupleEnv : MetaM Unit := do
  let .defnInfo decl ← getConstInfo ``tupleEnvLen | throwError "missing tuple fold"
  lambdaTelescope decl.value fun xs body => do
    unless xs.size == 4 && body.isAppOfArity ``List.foldl 5 do throwError "unexpected tuple fold: {body}"
    let args := body.getAppArgs
    unless (← zeroNat args[3]!) && args[4]!.isAppOfArity ``List.finRange 1 &&
        args[4]!.getAppArgs[0]! == xs[2]! do
      throwError "tuple fold must start at zero and visit every index"
    lambdaTelescope args[2]! fun fields expression => do
      unless fields.size == 2 do throwError "unexpected tuple fold closure"
      let value := mkApp xs[1]! (mkApp xs[3]! fields[1]!)
      let expected ← mkAppM ``Max.max #[fields[0]!,value]
      unless ← isDefEq expression expected do throwError "tuple fold must collect the maximum requirement"

run_meta do
  checkTupleEnv
  emit "presburger_env_max" "Nat.max" "(a: nat, b: nat) -> nat {\n    if a <= b { b } else { a }\n}"
  emitVarReq
  emitOptional
  slots.forM emitMain
  emitEntry

end LeanVerus.Presburger
