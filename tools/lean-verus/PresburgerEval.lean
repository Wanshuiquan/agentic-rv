import Emit
import PresburgerTables
import PresburgerEvalModel

open Lean Meta

namespace LeanVerus.Presburger

private inductive Lane where
  | tree | symbolic | temporal
  deriving BEq

private structure Slot where
  source : Name
  target : String
  type : Name
  sourceParams : Nat
  lane : Lane
  output : String
  recursive : Bool

private def slots : List Slot :=
  [⟨``CRV.IntPoly.eval, "presburger_eval_poly", ``CRV.IntPoly, 1, .tree, "int", true⟩,
   ⟨``CRV.ConstIntAffineExpr.eval, "presburger_eval_affine", ``CRV.ConstIntAffineExpr, 1, .tree, "int", true⟩,
   ⟨``CRV.IntArithAtom.eval, "presburger_eval_atom", ``CRV.IntArithAtom, 1, .tree, "bool", false⟩,
   ⟨``CRV.ConstIntAtom.eval, "presburger_eval_const_atom", ``CRV.ConstIntAtom, 1, .tree, "bool", false⟩,
   ⟨``paramAtomSat, "presburger_eval_param_atom", ``CRV.ParametricLiaAtom, 1, .symbolic, "bool", false⟩,
   ⟨``paramSat, "presburger_eval_param", ``CRV.ParametricLiaMatrix, 1, .symbolic, "bool", true⟩,
   ⟨``CRV.IntFormula.sat, "presburger_eval_formula", ``CRV.IntFormula, 2, .temporal, "bool", true⟩,
   ⟨``CRV.LiaQueryPlan.sat, "presburger_eval_affine_query", ``CRV.LiaQueryPlan, 2, .temporal, "bool", true⟩,
   ⟨``compiledSat, "presburger_eval_executable_query", ``CRV.LiaExecutableQuery, 2, .temporal, "bool", true⟩]

private structure Env where
  vars : List (FVarId × String) := []
  valuations : List FVarId := []
  trace : Option FVarId := none
  lane : Lane := .tree

private def bind (env : Env) (x : Expr) (value : String) : MetaM Env :=
  if let .fvar id := x then pure {env with vars := (id, value) :: env.vars}
  else throwError "expected local semantics binder: {x}"

private def call (name : String) (values : List String) : String :=
  name ++ "(" ++ String.intercalate ", " values ++ ")"

private def wrapped (s : String) : String := "(" ++ s ++ ")"

private def inDomain (ix : String) : String := "#[trigger] presburger_int_range(" ++ ix ++ ",lo,hi)"

private def metaIsFin (e : Expr) : Bool := e.isAppOfArity ``Fin 1

private def isTraceSlot (env : Env) (e : Expr) : Bool :=
  env.trace.isSome && e.fvarId? == env.trace

private partial def lower (env : Env) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if let .fvar id := e then
    let some text := env.vars.lookup id | throwError "unbound: {e}"
    return text
  if let .letE _ _ value body _ := e then return ← lower env (body.instantiate1 value)
  if let .forallE name ty body binder := e then
    if metaIsFin ty then
      return ← withLocalDecl name binder ty fun v => do
        let key := name.getString!
        let code ← lower (← bind env v key) (body.instantiate1 v)
        return wrapped ("forall|" ++ key ++ ": int| " ++ inDomain key ++ " ==> " ++ code)
    if !body.hasLooseBVars && (← isProp ty) then
      return wrapped ((← lower env ty) ++ " ==> " ++ (← lower env body))
    throwError "unsupported quantified predicate: {e}"
  let args := e.getAppArgs
  if let .fvar id := e.getAppFn then
    unless env.valuations.contains id && args.size == 1 do
      throwError "unbound valuation expression: {e}"
    let ix ← lower env args[0]!
    return call "presburger_env_at" ["env", ix]
  let some f := e.getAppFn.constName? | throwError "unsupported LIA meaning: {e}"
  if let some slot := slots.find? (·.source == f) then
    let offset := slot.sourceParams
    let operands ←
      if slot.lane == .temporal then do
        unless args.size == offset + 4 && isTraceSlot env args[offset]! do
          throwError "unexpected recursive trace: {e}"
        pure [← lower env args[offset+3]!, "trace", ← lower env args[offset+1]!, "lo", "hi", ← lower env args[offset+2]!]
      else if slot.lane == .symbolic then do
        unless args.size == offset + 3 do throwError "unexpected parametric call: {e}"
        pure [← lower env args[offset+2]!, ← lower env args[offset]!, ← lower env args[offset+1]!]
      else do
        unless args.size == offset + 2 do throwError "unexpected polynomial call: {e}"
        pure [← lower env args[offset+1]!, ← lower env args[offset]!]
    return call slot.target operands
  if e.isAppOfArity ``CRV.evalParamSlope 3 then
    return call "presburger_eval_slope" [← lower env args[2]!, ← lower env args[1]!]
  if e.isAppOfArity ``CRV.CmpOp.eval 6 then
    unless args[0]!.isConstOf ``Int && args[1]!.isConstOf ``Int.instLTInt &&
        args[2]!.isConstOf ``Int.instLEInt do throwError "expected integer comparison: {e}"
    return call "cmp_eval_int_spec" (← (args.extract 3 6).toList.mapM (lower env))
  if e.isAppOfArity ``CRV.containsQ 2 then
    return (← lower env args[0]!) ++ ".contains_rat_spec(" ++ (← lower env args[1]!) ++ ")"
  if e.isAppOfArity ``CRV.intExtend 3 then
    return wrapped ("seq![" ++ (← lower env args[2]!) ++ "] + " ++ (← lower env args[1]!))
  if e.isAppOfArity ``CRV.IntIndexedTrace.ts 3 && isTraceSlot env args[1]! then
    return "trace.ts_spec()[" ++ (← lower env args[2]!) ++ "].view_rat()"
  if e.isAppOfArity ``CRV.IntIndexedTrace.len 2 && isTraceSlot env args[1]! then return "hi"
  if e.isAppOfArity ``CRV.IntIndexedTrace.baseIdx 2 && isTraceSlot env args[1]! then
    return "(trace.base_idx_spec() as int)"
  if e.isAppOfArity ``CRV.IntIndexedTrace.Holds 5 && isTraceSlot env args[1]! then
    let row ← lower env args[2]!
    let rel ← lower env args[3]!
    return ← lambdaTelescope args[4]! fun xs body => do
      unless xs.size == 1 && (← inferType xs[0]!).isAppOfArity ``Fin 1 do
        throwError "unexpected relation tuple: {e}"
      let arg := if body.getAppNumArgs == 1 then body.getAppArgs[0]! else
        if body.isAppOfArity ``CRV.ConstIntAffineExpr.eval 3 then body.getAppArgs[2]! else body
      unless arg.getAppNumArgs == 1 && arg.getAppArgs[0]! == xs[0]! do
        throwError "expected indexed tuple entry: {arg}"
      let values ← lower env arg.getAppFn
      let place := "trace.snapshots_spec()[" ++ row ++ "]"
      if body.isAppOfArity ``CRV.ConstIntAffineExpr.eval 3 then
        let modelEnv ← lower env body.getAppArgs[1]!
        return call "presburger_query_rel_holds" [place, rel, values ++ "@", modelEnv]
      if env.valuations.any (fun id => body.getAppFn.fvarId? == some id) then
        return call "presburger_formula_rel_holds" [place, rel, values ++ "@", "env"]
      throwError "unexpected relation valuation: {body}"
  if e.isAppOfArity ``Membership.mem 5 && args[0]!.isConstOf ``Int &&
      args[3]!.isAppOfArity ``CRV.IntIndexedTrace.dataValues 2 &&
      isTraceSlot env args[3]!.getAppArgs[1]! then
    return call "presburger_value_in_window" ["trace", "lo", "hi", ← lower env args[4]!]
  if e.isAppOfArity ``Exists 2 then
    let tp := args[0]!
    return ← lambdaTelescope args[1]! fun xs body => do
      unless xs.size == 1 do throwError "unexpected existential: {e}"
      if metaIsFin tp || tp.isConstOf ``Int then
        let key := (← xs[0]!.fvarId!.getDecl).userName.getString!
        let value ← lower (← bind env xs[0]! key) body
        let guard := if metaIsFin tp then inDomain key ++ " && "
          else if value.contains ("seq![" ++ key ++ "]") then
            "#![trigger Seq::<int>::empty().push(" ++ key ++ ")] "
          else ""
        return wrapped ("exists|" ++ key ++ ": int| " ++ guard ++ value)
      if ← isProp tp then
        -- A proof witness only supplies the bound for Fin.mk. The underlying
        -- condition is checked separately before any sequence lookup.
        return wrapped ((← lower env tp) ++ " && " ++ (← lower env body))
      throwError "unsupported existential domain: {tp}"
  if [``And,``Or].contains f && args.size == 2 then
    let op := if f == ``And then " && " else " || "
    return wrapped ((← lower env args[0]!) ++ op ++ (← lower env args[1]!))
  if e.isAppOfArity ``Not 1 then return "!" ++ wrapped (← lower env args[0]!)
  if e.isAppOfArity ``Eq 3 then
    if args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
      return ← lower env args[1]!
    unless args[0]!.isConstOf ``Int do throwError "unsupported semantic equality: {e}"
    let equation := (← lower env args[1]!) ++ " == " ++ (← lower env args[2]!)
    -- The positive modulus is a Lean proof field. A zero modulus can only
    -- occur in a malformed Rust AST, and has no congruence interpretation.
    if args[1]!.isAppOfArity ``HMod.hMod 6 then
      let modulus := args[1]!.getAppArgs[5]!
      return wrapped ("0 < " ++ (← lower env modulus) ++ " && " ++ equation)
    return wrapped equation
  if e.isAppOfArity ``Fin.val 2 || e.isAppOfArity ``Fin.mk 3 then return ← lower env args[1]!
  if e.isAppOfArity ``Nat.cast 3 && args[0]!.isConstOf ``Int && args[1]!.isConstOf ``instNatCastInt then
    let value ← lower env args[2]!
    return "(" ++ value ++ " as int)"
  if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 then
    let lt := f == ``LT.lt
    let ty := args[0]!
    unless (ty.isConstOf ``Nat || metaIsFin ty) &&
        (← isDefEq e (← mkAppM f #[args[2]!,args[3]!])) do
      throwError "unexpected clock comparison: {e}"
    let x ← lower env args[2]!
    let y ← lower env args[3]!
    let x := if lt && env.lane == .temporal && x == "0" && y == "i" then "lo" else x
    return x ++ (if lt then " < " else " <= ") ++ y
  if let some op := [(``HAdd.hAdd, "+"),(``HSub.hSub,"-"),(``HMul.hMul,"*"),(``HMod.hMod,"%")].lookup f then
    unless args.size == 6 && (← isDefEq e (← mkAppM f #[args[4]!,args[5]!])) do
      throwError "invalid arithmetic in LIA meaning: {e}"
    let a ← lower env args[4]!
    let b ← lower env args[5]!
    if f == ``HSub.hSub && (args.extract 0 3).all (·.isConstOf ``Rat) then
      return call "rat_sub" [a,b]
    unless (args.extract 0 3).all (·.isConstOf ``Int) || (args.extract 0 3).all (·.isConstOf ``Nat) do
      throwError "unsupported number type: {e}"
    return wrapped (a ++ " " ++ op ++ " " ++ b)
  if e.isAppOfArity ``OfNat.ofNat 3 &&
      (args[0]!.isConstOf ``Int || args[0]!.isConstOf ``Nat) then
    let some n := args[1]!.rawNatLit? | throwError "expected numeral: {e}"
    return toString n
  throwError "unsupported semantics: {e}"

private def compileEquation (s : Slot) (eq : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eq).type fun _ goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "expected LIA semantics equation: {goal}"
    let lhs := goal.getAppArgs[1]!
    unless lhs.getAppFn.isConstOf s.source do throwError "unexpected equation head: {lhs}"
    let params := lhs.getAppArgs
    let formula := params.back!
    let some ctor := formula.getAppFn.constName? | throwError "unexpected semantics constructor: {formula}"
    let some sourceShape := shapeFor s.type ctor | throwError "missing semantics constructor mapping: {ctor}"
    let shape : Shape := match sourceShape with
      | .tuple name fields =>
        .tuple name (fields.map fun (name, boxed) => (if name == "i" then "interval" else name, boxed))
      | .record name fields => .record name fields
    let fields := formula.getAppArgs.extract s.sourceParams formula.getAppNumArgs
    unless fields.size == shape.names.length do throwError "wrong constructor arity: {formula}"
    let mut env : Env := {lane := s.lane}
    let vals := params[s.sourceParams + (if s.lane == .temporal then 2 else 0)]!
    unless vals.isFVar do throwError "expected a local valuation: {vals}"
    env ← bind {env with valuations := [vals.fvarId!]} vals "env"
    if s.lane == .temporal then
      let τ := params[s.sourceParams]!
      env := {env with trace := τ.fvarId?}
      env ← bind env params[s.sourceParams+1]! "i"
    if s.lane == .symbolic then env ← bind env params[s.sourceParams+1]! "z"
    for field in fields, (name, boxed) in shape.names do
      if name != "_" then
        let text := if name == "n" || name == "rem" then name ++ ".view_int()" else
            if boxed then "*" ++ name else name
        env ← bind env field text
    let code ← lower env goal.getAppArgs[2]!
    return (ctor, shape.pattern s.type.getString! (identifiers code), code)

private def emit (target source code : String) : IO Unit :=
  LeanVerus.emit "lia_compiler" "" target "spec" source ("pub open spec fn " ++ target ++ code)

private def emitSemantics (s : Slot) : MetaM Unit := do
  let .inductInfo ty ← getConstInfo s.type | throwError "missing semantics source type"
  let some equations ← getEqnsFor? s.source | throwError "missing semantics equations for {s.source}"
  let rows ← equations.toList.mapM (compileEquation s)
  let names := rows.map fun (name,_,_) => name
  unless names.length == ty.ctors.length && names.Nodup && names.all ty.ctors.contains do
    throwError "incomplete semantics equations for {s.source}"
  let clauses := rows.map fun (_,pattern,rhs) => "        " ++ pattern ++ " => " ++ rhs ++ ","
  let tail := if s.lane == .temporal then ", trace: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>"
    else ", env: Seq<int>" ++ (if s.lane == .symbolic then ", z: int" else "")
  let signature := "(f: " ++ s.type.getString! ++ tail ++ ") -> " ++ s.output
  let code := signature ++ (if s.recursive then "\n    decreases f,\n" else " ") ++
    "{\n    match f {\n" ++ String.intercalate "\n" clauses ++ "\n    }\n}"
  emit s.target s.source.toString code

private def emitSlope : MetaM Unit := do
  forallTelescope (← getConstInfo ``CRV.evalParamSlope).type fun xs _ => do
    unless xs.size == 3 do throwError "unexpected parametric slope inputs"
    let ty := mkApp (mkConst ``CRV.IntPoly) xs[0]!
    let noneValue ← mkAppOptM ``Option.none #[some ty]
    let app x := mkApp3 (mkConst ``CRV.evalParamSlope) xs[0]! xs[1]! x
    let zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none]
    unless ← isDefEq (app noneValue) zero do throwError "unexpected absent slope value"
    withLocalDeclD `p ty fun p => do
      let someP ← mkAppM ``Option.some #[p]
      unless ← isDefEq (app someP) (mkApp3 (mkConst ``CRV.IntPoly.eval) xs[0]! xs[1]! p) do
        throwError "unexpected parametric slope evaluation"
      emit "presburger_eval_slope" (``CRV.evalParamSlope).toString
        "(slope: Option<IntPoly>, env: Seq<int>) -> int {\n    match slope {\n        Some(p) => presburger_eval_poly(p, env),\n        None => 0,\n    }\n}"

private def modelBody (source : Name) (k : Array Expr → Expr → MetaM Unit) : MetaM Unit := do
  let .defnInfo decl ← getConstInfo source | throwError "expected representation model {source}"
  lambdaTelescope decl.value k

private def emitEnvAt : MetaM Unit := do
  modelBody ``envAt fun xs body => do
    unless xs.size == 2 && body.isAppOfArity ``Option.getD 3 do
      throwError "unexpected representation for missing environment slots"
    let args := body.getAppArgs
    let look := args[1]!
    unless look.getAppFn.isConstOf ``GetElem?.getElem? &&
        look.getAppArgs[look.getAppNumArgs - 2]! == xs[0]! &&
        look.getAppArgs.back! == xs[1]! do
      throwError "environment model must read the designated slot: {look}"
    if !(← isDefEq args[2]! (← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none])) then
      throwError "unsupported environment default: {body}"
    emit "presburger_env_at" (``envAt).toString
      "(env: Seq<int>, v: usize) -> int {
    if v < env.len() { env[v as int] } else { 0 }
}"

private def emitRowsFor : MetaM Unit := do
  let source := ``rowsFor
  let nameType := mkConst ``String
  let ints := mkApp (mkConst ``List [0]) (mkConst ``Int)
  let rowType := mkApp (mkConst ``List [0]) ints
  let tableType := mkApp2 (mkConst ``Prod [0,0]) nameType rowType
  let tables := mkApp (mkConst ``List [0]) tableType
  withLocalDeclD `name nameType fun name =>
    withLocalDeclD `key nameType fun key =>
      withLocalDeclD `rows rowType fun rows =>
        withLocalDeclD `rest tables fun rest => do
          let nil ← mkAppOptM ``List.nil #[some tableType]
          let empty ← mkAppOptM ``List.nil #[some ints]
          let run x := mkApp2 (mkConst source) name x
          unless ← isDefEq (run nil) empty do throwError "empty snapshot returns no rows"
          let pair ← mkAppM ``Prod.mk #[key,rows]
          let list ← mkAppM ``List.cons #[pair,rest]
          let keyMatches ← mkEq key name
          let expected ← mkAppM ``ite #[keyMatches,rows,run rest]
          unless ← isDefEq (run list) expected do
            throwError "unsupported snapshot row selection"
          emit "presburger_rows_for" source.toString
            ("(rels: Seq<(String, Vec<Vec<ExactInt>>)>, name: String) -> Seq<Vec<ExactInt>>
" ++
             "    decreases rels.len(),
{
    if rels.len() == 0 {
        Seq::empty()
" ++
             "    } else if rels[0].0@ == name@ {
        rels[0].1@
" ++
             "    } else {
        presburger_rows_for(rels.drop_first(), name)
    }
}")

private def emitHolds : MetaM Unit := do
  modelBody ``holdsRows fun xs body => do
    unless xs.size == 4 && body.isAppOfArity ``Exists 2 &&
        metaIsFin body.getAppArgs[0]! do throwError "unexpected row quantifier: {body}"
    lambdaTelescope body.getAppArgs[1]! fun fields goal => do
      unless fields.size == 1 && goal.isAppOfArity ``And 2 &&
          goal.getAppArgs[0]!.isAppOfArity ``Eq 3 && goal.getAppArgs[1]!.isForall do
        throwError "row membership must retain size and coordinate constraints: {goal}"
      forallTelescope goal.getAppArgs[1]! fun coordinates eq => do
        unless coordinates.size == 2 && eq.isAppOfArity ``Eq 3 &&
            eq.getAppArgs[2]!.getAppFn == xs[3]! do
          throwError "unexpected row coordinate comparison: {eq}"
        let arg ← mkAppM ``List.get #[xs[2]!,coordinates[0]!]
        unless eq.getAppArgs[2]!.getAppArgs.back! == arg do
          throwError "row model does not read the corresponding variable: {eq}"
    for (name, ty, read) in [("presburger_formula_rel_holds", "usize", "presburger_env_at(env, args[k])"),
                              ("presburger_query_rel_holds", "ConstIntAffineExpr", "presburger_eval_affine(args[k], env)")] do
      emit name (``holdsRows).toString
        ("(s: IntSnapshot, rel: String, args: Seq<" ++ ty ++ ">, env: Seq<int>) -> bool {
" ++
         "    let rows = presburger_rows_for(s.relations_spec(), rel);
" ++
         "    exists|r: int| 0 <= r < rows.len() && (#[trigger] rows[r])@.len() == args.len()
" ++
         "        && (forall|k: int| 0 <= k < args.len() ==> (#[trigger] rows[r]@[k]).view_int() == " ++ read ++ ")
}")

private def emitDomain : MetaM Unit := do
  modelBody ``valueInWindow fun xs body => do
    unless xs.size == 6 && body.isAppOfArity ``Exists 2 &&
        metaIsFin body.getAppArgs[0]! do throwError "unexpected window data domain: {body}"
    lambdaTelescope body.getAppArgs[1]! fun indices clause => do
      unless indices.size == 1 do throwError "expected one event index"
      let i ← mkAppM ``Fin.val #[indices[0]!]
      let snapshot ← mkAppM ``List.get #[xs[2]!,indices[0]!]
      let left ← mkAppM ``LE.le #[xs[3]!,i]
      let right ← mkAppM ``LT.lt #[i,xs[4]!]
      let cont := mkApp2 xs[1]! snapshot xs[5]!
      let expected := mkApp2 (mkConst ``And) left (mkApp2 (mkConst ``And) right cont)
      unless ← isDefEq expected clause do throwError "window data domain lost its bounds: {clause}"
    emit "presburger_value_in_window" (``valueInWindow).toString
      ("(trace: IntIndexedTrace, lo: int, hi: int, value: int) -> bool {
" ++
       "    exists|k: int| lo <= k < hi
" ++
       "        && #[trigger] int_snapshot_contains_spec(trace.snapshots_spec()[k], value)
}")

private def emitEntries : MetaM Unit := do
  modelBody ``planSat fun xs body => do
    unless xs.size == 6 do throwError "unexpected bounded plan semantics"
    let .letE _ _ window rest _ := body | throwError "expected plan window binding"
    let .letE _ _ rebase body _ := rest.instantiate1 window | throwError "expected plan index binding"
    let body := body.instantiate1 rebase
    unless body.isAppOfArity ``compiledSat 6 do throwError "plan does not use compiled query semantics"
    let args := body.getAppArgs
    unless args[2]!.isAppOfArity ``CRV.IntIndexedTrace.window 7 &&
        args[3]!.isAppOfArity ``CRV.IntIndexedTrace.windowIndex 7 &&
        args[2]!.getAppArgs == args[3]!.getAppArgs &&
        args[4]! == xs[5]! && args[5]!.isAppOfArity ``CRV.LiaCTRAPlan.body 3 &&
        args[5]!.getAppArgs.back! == xs[2]! do
      throwError "plan execution must use the aligned trace and anchor window: {body}"
  emit "eval_lia_spec" (``CRV.IntFormula.sat).toString
    ("(f: IntFormula, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool {
" ++
     "    trace.wf_spec() && i < trace.ts_spec().len()
" ++
     "        && presburger_eval_formula(f, trace, i as int, 0, trace.ts_spec().len() as int,
" ++
     "            env.map_values(|value: ExactInt| value.view_int()))
}")
  emit "eval_lia_plan_spec" (``planSat).toString
    ("(plan: LiaCTRAPlan, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool {
" ++
     "    trace.wf_spec() && i < trace.ts_spec().len()
" ++
     "        && (exists|lo: int, hi: int| window_bounds(trace.ts_spec(), i as int, plan.past_spec(), plan.future_spec(), lo, hi)
" ++
     "            && presburger_eval_executable_query(plan.body_spec(), trace, i as int, lo, hi,
" ++
     "                env.map_values(|value: ExactInt| value.view_int())))
}")

private def emitEvalContract : MetaM Unit := do
  let admission ← do
    let fields := ["plan.wf()", "int_trace_wf_spec(*trace)",
      "(anchor as nat) < int_trace_len_spec(*trace)",
      "(env@.len() as nat) >= lia_query_min_env_spec(plan.body_spec())"]
    let .defnInfo decl ← getConstInfo ``planEvalAdmission
      | throwError "expected evaluator admission definition"
    lambdaTelescope decl.value fun xs body => do
      unless xs.size == 6 do throwError "unexpected evaluator admission parameters"
      let bounded ← mkAppM ``LT.lt #[xs[2]!, xs[3]!]
      let enough ← mkAppM ``LE.le #[xs[5]!, xs[4]!]
      let expected := mkApp2 (mkConst ``And) xs[0]!
        (mkApp2 (mkConst ``And) xs[1]! (mkApp2 (mkConst ``And) bounded enough))
      unless ← isDefEq body expected do throwError "evaluator admission changed: {body}"
      pure (String.intercalate ",\n        " fields)
  modelBody ``planEvalResult fun xs body => do
    unless xs.size == 7 do throwError "unexpected evaluator result parameters"
    let answerTrue ← mkEq xs[6]! (mkConst ``Bool.true)
    let meaning ← mkAppM ``planSat #[xs[2]!, xs[3]!, xs[4]!, xs[5]!]
    unless ← isDefEq body (mkApp2 (mkConst ``Iff) answerTrue meaning) do
      throwError "evaluator result must reflect the plan semantics: {body}"
    LeanVerus.emit "lia_compiler" "" "eval_lia_plan" "exec" (``planEvalResult).toString
      ("pub fn eval_lia_plan(\n    plan: &LiaCTRAPlan,\n    trace: &IntIndexedTrace,\n" ++
       "    anchor: usize,\n    env: &[ExactInt],\n) -> (ans: bool)\n    requires\n        " ++
       admission ++ ",\n    ensures\n        ans == eval_lia_plan_spec(*plan, *trace, anchor, env@),")

private def emitCompileContract : MetaM Unit := do
  modelBody ``compiledEvalCorrect fun xs body => do
    unless xs.size == 7 do throwError "unexpected compile semantic parameters"
    forallTelescope body fun ys iff => do
      unless ys.size == 5 do throwError "unexpected compile semantic binders"
      let traceValid := mkApp xs[4]! ys[0]!
      let suppliedEnough ← mkAppM ``LE.le #[xs[6]!, mkApp xs[5]! ys[2]!]
      unless (← isDefEq (← inferType ys[3]!) traceValid)
          && (← isDefEq (← inferType ys[4]!) suppliedEnough) do
        throwError "compile semantics lost its trace or environment guard"
      let lhs ← mkAppM ``planSat #[xs[3]!, ys[0]!, ys[1]!, ys[2]!]
      let rhs ← mkAppM ``CRV.IntFormula.sat #[ys[0]!, ys[1]!, ys[2]!, xs[2]!]
      unless ← isDefEq iff (mkApp2 (mkConst ``Iff) lhs rhs) do
        throwError "compile semantics must relate the plan to the source"
  modelBody ``compileResult fun xs body => do
    unless xs.size == 7 do throwError "unexpected compiler result parameters"
    withLocalDeclD `p xs[0]! fun p => withLocalDeclD `err xs[1]! fun err => do
      let ok ← mkAppOptM ``Except.ok #[some xs[1]!, some xs[0]!, some p]
      let fail ← mkAppOptM ``Except.error #[some xs[1]!, some xs[0]!, some err]
      let success := body.replaceFVar xs[6]! ok
      let failure := body.replaceFVar xs[6]! fail
      let arity ← mkEq (mkApp xs[3]! p) xs[4]!
      let expected := mkApp2 (mkConst ``And) (mkApp xs[2]! p)
        (mkApp2 (mkConst ``And) arity (mkApp xs[5]! p))
      unless (← isDefEq success expected) && (← isDefEq failure (mkConst ``True)) do
        throwError "compiler result must carry admission, arity and semantic refinement"
    LeanVerus.emit "lia_compiler" "" "compile_lia" "exec" (``compileResult).toString
      ("pub fn compile_lia(f: &IntFormula) -> (res: Result<LiaCTRAPlan, LiaCompileError>)\n" ++
       "    ensures\n        match res {\n            Ok(plan) => plan.wf()\n" ++
       "                && lia_query_min_env_spec(plan.body_spec()) == int_formula_min_env_spec(*f)\n" ++
       "                && (forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|\n" ++
       "                    int_trace_wf_spec(t)\n" ++
       "                        && (i as nat) < int_trace_len_spec(t)\n" ++
       "                        && (env.len() as nat) >= int_formula_min_env_spec(*f)\n" ++
       "                    ==> #[trigger] eval_lia_plan_spec(plan, t, i, env) == eval_lia_spec(*f, t, i, env)),\n" ++
       "            Err(_) => true,\n        },")

private def emitTryEvalContract : MetaM Unit := do
  modelBody ``planTryEvalContract fun xs body => do
    unless xs.size == 8 do throwError "unexpected fallible evaluator parameters"
    let good := mkAppN (mkConst ``planEvalAdmission) (xs.extract 0 6)
    let bounded ← mkAppM ``LT.lt #[xs[2]!, xs[3]!]
    let short ← mkAppM ``LT.lt #[xs[4]!, xs[5]!]
    let invalid := mkApp2 (mkConst ``And) xs[0]!
      (mkApp2 (mkConst ``And) xs[1]! (mkApp2 (mkConst ``And) bounded short))
    let typ := mkConst ``PlanEvalFault
    let boolTy := mkConst ``Bool
    let ok ← mkAppOptM ``Except.ok #[some typ, some boolTy, some xs[6]!]
    let err ← mkAppOptM ``Except.error
      #[some typ, some boolTy, some (mkConst ``PlanEvalFault.malformedEnv)]
    let onSuccess := mkForall .anonymous .default good (← mkEq xs[7]! ok)
    let onShort := mkForall .anonymous .default invalid (← mkEq xs[7]! err)
    unless ← isDefEq body (mkApp2 (mkConst ``And) onSuccess onShort) do
      throwError "fallible evaluator changed its success or short-environment branch: {body}"
    -- Read-only comparison. The semantic model does not certify the Rust
    -- allocation path or discharge the external body.
    LeanVerus.emit "lia_compiler" "" "try_eval_lia_plan" "exec" (``planTryEvalContract).toString
      ("pub fn try_eval_lia_plan(\n    plan: &LiaCTRAPlan,\n    trace: &IntIndexedTrace,\n" ++
       "    anchor: usize,\n    env: &[ExactInt],\n) -> (res: Result<bool, LiaEvalError>)\n" ++
       "    ensures\n        (plan.wf()\n            && int_trace_wf_spec(*trace)\n" ++
       "            && (anchor as nat) < int_trace_len_spec(*trace)\n" ++
       "            && (env@.len() as nat) >= lia_query_min_env_spec(plan.body_spec()))\n" ++
       "            ==> res == Ok(eval_lia_plan_spec(*plan, *trace, anchor, env@)),\n" ++
       "        (plan.wf()\n            && int_trace_wf_spec(*trace)\n" ++
       "            && (anchor as nat) < int_trace_len_spec(*trace)\n" ++
       "            && (env@.len() as nat) < lia_query_min_env_spec(plan.body_spec()))\n" ++
       "            ==> res == Err(LiaEvalError::MalformedEnv),")

private def emitUnitElimination : MetaM Unit := do
  let src := ``unitTailAccepted_sound
  -- The cap is a Rust constant. Match the accepted test and the product
  -- witness for every valuation before specializing the two private slots.
  forallTelescope (← getConstInfo src).type fun xs goal => do
    unless xs.size == 6 do throwError "expected scale, cap, acceptance proof and valuation"
    let guard ← mkAppM ``unitTailAccepted #[xs[1]!,xs[2]!,xs[3]!]
    unless ← isDefEq (← inferType xs[4]!) (← mkEq guard (mkConst ``Bool.true)) do
      throwError "expected bounded unit projection guard"
    unless goal.isAppOfArity ``Exists 2 do throwError "expected an integer multiple"
    lambdaTelescope goal.getAppArgs[1]! fun ks prop => do
      unless ks.size == 1 do throwError "expected one multiplier"
      let scale ← mkAppM ``Int.ofNat #[xs[2]!]
      let z ← mkAppM ``HMul.hMul #[ks[0]!,scale]
      let sat ← mkAppM ``CRV.QFIntFormula.UnitIntFormula.sat #[xs[5]!,z,xs[1]!]
      unless ← isDefEq sat prop do throwError "unexpected unit witness {prop}"
    LeanVerus.emit "lia_compiler" "" "unit_ray" "exec" (``unitTailUniform).toString
      ("fn unit_ray(f: &UnitIntFormula, up: bool) -> (ok: bool)\n" ++
       "    ensures ok == unit_one_sided(*f,up),")
    LeanVerus.emit "lia_compiler" "" "unit_has_unbounded_solution" "exec" src.toString
      ("fn unit_has_unbounded_solution(f: &UnitIntFormula, scale: usize) -> (ok: bool)\n" ++
       "    ensures ok ==> forall|env: Seq<int>| #[trigger] unit_has_multiple(*f,env,scale as int),")

private def emitSliceContracts : MetaM Unit := do
  let split := ``CRV.ConstIntAffineExpr.split_reconstruct
  forallTelescope (← getConstInfo split).type fun xs goal => do
    unless xs.size == 4 do throwError "expected affine expression, axis and environment"
    let ext ← mkAppM ``CRV.intExtend #[xs[3]!, xs[2]!]
    let lhs ← mkAppM ``CRV.ConstIntAffineExpr.eval #[ext, xs[1]!]
    let pair ← mkAppM ``CRV.ConstIntAffineExpr.split #[xs[1]!]
    let slope ← mkAppM ``Prod.fst #[pair]
    let offset ← mkAppM ``CRV.ConstIntAffineExpr.eval #[xs[3]!, ← mkAppM ``Prod.snd #[pair]]
    let prod ← mkAppM ``HMul.hMul #[slope, xs[2]!]
    unless ← isDefEq goal (← mkEq lhs (← mkAppM ``HAdd.hAdd #[prod, offset])) do
      throwError "expected the affine reconstruction equation"
    LeanVerus.emit "lia_compiler" "" "affine_axis" "exec" split.toString
      ("fn affine_axis(e: &ConstIntAffineExpr, env: &[ExactInt]) -> (out: (ExactInt, ExactInt))\n" ++
       "    ensures\n        forall|z: int| #[trigger] presburger_eval_affine(\n" ++
       "            *e, seq![z] + axis_values(env@)\n" ++
       "        ) == out.0.view_int() * z + out.1.view_int(),")
  let slice := ``zeroSlice_sound
  forallTelescope (← getConstInfo slice).type fun xs goal => do
    unless xs.size == 7 do throwError "unexpected slice theorem parameters"
    let inner ← mkAppM ``CRV.LiaQueryPlan.project #[xs[2]!]
    let outer ← mkAppM ``CRV.LiaQueryPlan.project #[inner]
    let sat ← mkAppM ``CRV.LiaQueryPlan.sat #[xs[4]!, xs[5]!, xs[3]!, outer]
    unless ← isDefEq goal sat do throwError "expected a double projection"
    let witness ← inferType xs[6]!
    unless witness.isAppOfArity ``Exists 2 do throwError "missing slice witness"
    lambdaTelescope witness.getAppArgs[1]! fun zs prop => do
      unless zs.size == 1 do throwError "expected one free coordinate"
      let zero ← mkAppM ``Int.ofNat #[mkNatLit 0]
      let fixed ← mkAppM ``CRV.intExtend #[xs[3]!, zero]
      let env ← mkAppM ``CRV.intExtend #[fixed, zs[0]!]
      let point ← mkAppM ``CRV.LiaQueryPlan.sat #[xs[4]!, xs[5]!, env, xs[2]!]
      unless ← isDefEq prop point do throwError "expected the zero slice"
    LeanVerus.emit "lia_compiler" "" "project_on_zero_slice" "exec" slice.toString
      ("fn project_on_zero_slice(f: &LiaQueryPlan, env: &[ExactInt]) -> (found: Option<bool>)\n" ++
       "    ensures found.is_some() ==> forall|t: IntIndexedTrace, i: int, lo: int, hi: int|\n" ++
       "        #[trigger] presburger_eval_affine_query(*f,t,i,lo,hi,axis_values(env@)),")

private def emitRebase (s : Slot) (name : String) : MetaM Unit := do
  let ev := s.target
  LeanVerus.emit "lia_compiler" "" name "proof" (``compiledBounds_rebase).toString
    ("pub(crate) proof fn " ++ name ++ "(
    f: " ++ s.type.getString! ++ ", t: IntIndexedTrace, w: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>,
)
    requires
        t.wf_spec(),
        w.wf_spec(),
        0 <= lo <= i < hi <= t.ts_spec().len(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        " ++ ev ++ "(f, t, i, lo, hi, env)
            == " ++ ev ++ "(f, w, i - lo, 0, hi - lo, env),
    decreases f,")

run_meta do
  let accepted := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``compiledBounds_rebase, ``compiledSat_iff, ``planSat_iff, ``planSat_sound, ``planEvalResult_iff,
      ``compiledEvalCorrect_of_compile, ``unitTailAccepted_sound, ``unitTail_multiple, ``scaled_unitTail_elim_true,
      ``CRV.ConstIntAffineExpr.split_reconstruct, ``zeroSlice_sound,
      ``liaStreamTwo_exists, ``liaStreamTwo_any, ``liaStreamTwo_cover,
      ``liaStreamPoint_cover, ``liaStreamAlternating_samples, ``liaStreamLinearize_sound,
      ``liaStreamLinearize_period_dvd, ``liaStreamAlternating_affine, ``liaStream_singleton_samples,
      ``liaStreamAlternating_any, ``liaStreamTwo_decide, ``liaStreamCandidates_length,
      ``liaStreamOuterSamples_length] do
    let axioms := (← Lean.collectAxioms n).filter fun a => !accepted.contains a
    unless axioms.isEmpty do throwError "unexpected axioms in {n}: {axioms}"
  emit "presburger_int_range" (``compiledBounds_rebase).toString
    "(i: int, lo: int, hi: int) -> bool {\n    lo <= i < hi\n}"
  slots.forM emitSemantics
  for s in slots do
    if s.type == ``CRV.IntFormula then emitRebase s "lemma_int_formula_rebase"
    if s.type == ``CRV.LiaQueryPlan then emitRebase s "lemma_lia_affine_query_rebase"
    if s.type == ``CRV.LiaExecutableQuery then emitRebase s "lemma_lia_executable_query_rebase"
  LeanVerus.emit "locality" "" "lemma_int_formula_window_local" "proof" (``CRV.IntFormula.int_horizon_locality).toString
    "pub(crate) proof fn lemma_int_formula_window_local(
    f: IntFormula, t: IntIndexedTrace, i: usize, env: Seq<ExactInt>,
    past: ExactRat, future: ExactRat, lo: int, hi: int,
)
    requires
        int_formula_intervals_wf_spec(f), int_formula_guarded_adom_spec(f),
        t.wf_spec(), i < t.ts_spec().len(), past.wf(), future.wf(),
        presburger_horizon(f).0.is_some(), presburger_horizon(f).1.is_some(),
        rat_eq(presburger_horizon(f).0.unwrap(),past.view_rat()),
        rat_eq(presburger_horizon(f).1.unwrap(),future.view_rat()),
        window_bounds(t.ts_spec(),i as int,past,future,lo,hi),
    ensures
        presburger_eval_formula(f,t,i as int,lo,hi,env.map_values(|v: ExactInt| v.view_int()))
            == eval_lia_spec(f,t,i,env),"
  emitSlope
  emitEnvAt
  emitRowsFor
  emitHolds
  emitDomain
  emitEntries
  emitEvalContract
  emitCompileContract
  emitTryEvalContract
  emitUnitElimination
  emitSliceContracts
  LeanVerus.emit "lia_compiler" "" "clone_int_poly" "exec" (``CRV.IntPoly).toString
    "pub(crate) fn clone_int_poly(p: &IntPoly) -> (out: IntPoly)
    ensures out == *p,"
  LeanVerus.emit "lia_rqc_philly" "" "check_lia_source" "exec" (``CRV.compileLIA).toString
    "pub(crate) fn check_lia_source(f: &IntFormula) -> (res: Result<(ExactRat, ExactRat, usize), LiaCompileError>)
    ensures
        if !int_formula_intervals_wf_spec(*f) {
            res == Err(LiaCompileError::MalformedInterval)
        } else if !int_formula_moduli_valid_spec(*f) {
            res == Err(LiaCompileError::InvalidModulus)
        } else if !int_formula_guarded_adom_spec(*f) {
            res == Err(LiaCompileError::UnguardedAdom)
        } else if !presburger_horizon(*f).0.is_some() || !presburger_horizon(*f).1.is_some() {
            res == Err(LiaCompileError::UnboundedHorizon)
        } else {
            res.is_ok()
        },
        match res {
            Ok((past, future, need)) => past.wf() && future.wf()
                && rat_le(rat_zero(), past.view_rat())
                && rat_le(rat_zero(), future.view_rat())
                && (match presburger_horizon(*f) {
                    (Some(p), Some(q)) => rat_eq(p, past.view_rat()) && rat_eq(q, future.view_rat()),
                    _ => false,
                })
                && int_formula_intervals_wf_spec(*f)
                && int_formula_moduli_valid_spec(*f)
                && int_formula_guarded_adom_spec(*f)
                && need as nat == int_formula_min_env_spec(*f),
            Err(_) => true,
        },"
  LeanVerus.emit "lia_rqc_philly" "" "compile_lia_leaf" "exec" (``CRV.compileLIA).toString
    "pub(crate) fn compile_lia_leaf(f: &IntFormula) -> (out: Result<Option<LiaQueryPlan>, LiaCompileError>)
    requires
        *f is Tp || *f is Rel || *f is Atom,
        int_formula_moduli_valid_spec(*f),
    ensures
        match out {
            Ok(Some(q)) => forall|t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>|
                #[trigger] presburger_eval_affine_query(q,t,i,lo,hi,env) == presburger_eval_formula(*f,t,i,lo,hi,env),
            _ => true,
        },"

end LeanVerus.Presburger
