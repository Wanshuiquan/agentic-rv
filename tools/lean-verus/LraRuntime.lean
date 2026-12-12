import Emit
import LraRuntimeModel

open Lean Meta

namespace LeanVerus.LraRuntime

private inductive Operation where
  | call (name : String)
  | method (name : String)
  | horizon
  | body
  | horizonValue (name : String)
  | constant (name : String)

private structure Observed where
  source : Name
  parameters : Nat
  arity : Nat
  operation : Operation

private def Observed.render (obs : Observed) (args : List String) : MetaM String := do
  let text := String.intercalate ", " args
  match obs.operation, args with
  | .call name, _ => return name ++ "(" ++ text ++ ")"
  | .method name, [receiver] => return receiver ++ "." ++ name ++ "()"
  | .horizon, [formula] => return "lra_formula_horizon(lra_formula_view(" ++ formula ++ "))"
  | .body, [plan] => return "lra_affine_query_view(" ++ plan ++ ".body_spec())"
  | .horizonValue field, [plan] =>
    return "lra_rat_value(" ++ plan ++ "." ++ field ++ "_spec().view_rat())"
  | .constant name, [] => return name
  | _, _ => throwError "invalid Rust view argument list for {obs.source}"

/-- Mappings describe only how to observe the existing Rust representation.
The encoded formula evaluation and affine-query view remain abstract. -/
private def observations : List Observed :=
  [⟨``EvalOps.traceWf, 4, 1, .method "wf_spec"⟩,
   ⟨``EvalOps.traceLen, 4, 1, .method "ts_spec().len"⟩,
   ⟨``EvalOps.envWf, 4, 1, .call "env_rat_wf"⟩,
   ⟨``EvalOps.envLen, 4, 1, .method "len"⟩,
   ⟨``EvalOps.formulaEnvLen, 4, 1, .call "core_formula_min_env_spec"⟩,
   ⟨``EvalOps.planWf, 4, 1, .call "lra_philly_plan_wf_spec"⟩,
   ⟨``EvalOps.planEnvLen, 4, 1, .method "min_env_len_spec"⟩,
   ⟨``EvalOps.needsTimes, 4, 1, .method "requires_times_in_data_domain_spec"⟩,
   ⟨``EvalOps.timesInDomain, 4, 1, .call "lra_times_in_data_domain_spec"⟩,
   ⟨``EvalOps.eventTimes, 4, 1, .call "lra_event_times_in_snapshot_spec"⟩,
   ⟨``EvalOps.formulaEval, 4, 4, .call "eval_lra_spec"⟩,
   ⟨``EvalOps.planEval, 4, 4, .call "eval_lra_philly_plan_spec"⟩,
   ⟨``InputChecks.formulaWf, 1, 1, .call "core_formula_all_wf_spec"⟩,
   ⟨``InputChecks.guardedAdom, 1, 1, .call "core_formula_guarded_adom_spec"⟩,
   ⟨``InputChecks.linearTargets, 1, 1, .call "has_linear_ex_r_targets_spec"⟩,
   ⟨``InputChecks.noBoundTp, 1, 1, .call "has_no_bound_real_lra_tp_spec"⟩,
   ⟨``InputChecks.horizon, 1, 1, .horizon⟩,
   ⟨``CompileViews.horizon, 3, 1, .horizon⟩,
   ⟨``CompileViews.collapse, 3, 2, .call "rqc_collapse_lra_philly_spec"⟩,
   ⟨``CompileViews.compileBody, 3, 1, .call "lra_compile_body"⟩,
   ⟨``CompileViews.noExR, 3, 1, .call "lra_formula_no_ex_r"⟩,
   ⟨``CompileViews.body, 3, 1, .body⟩,
   ⟨``CompileViews.sepTp, 3, 1, .method "sep_tp_spec"⟩,
   ⟨``CompileViews.past, 3, 1, .horizonValue "past"⟩,
   ⟨``CompileViews.future, 3, 1, .horizonValue "future"⟩,
   ⟨``BoundaryViews.shape, 2, 1, .call "lra_formula_view"⟩,
   ⟨``BoundaryViews.noExR, 2, 1, .call "is_no_ex_r_spec"⟩,
   ⟨``BoundaryViews.indicesFit, 2, 2, .call "lra_collapse_indices_fit"⟩,
   ⟨``BoundaryViews.exactEnvLen, 2, 1, .call "core_formula_exact_env_spec"⟩,
   ⟨``BoundaryViews.indexMax, 2, 0, .constant "usize::MAX"⟩]

private def errors : List (Name × String) :=
  [(``RuntimeError.malformedTrace, "MalformedTrace"),
   (``RuntimeError.malformedEnv, "MalformedEnv"),
   (``RuntimeError.invalidPlan, "InvalidPlan"),
   (``RuntimeError.timesNotInDomain, "TimesNotInDataDomain"),
   (``RuntimeError.malformedInterval, "Compile(CompileError::MalformedInterval)"),
   (``RuntimeError.unguardedAdom, "Compile(CompileError::UnguardedAdom)"),
   (``RuntimeError.nonlinearTarget, "NonLinearExRTarget"),
   (``RuntimeError.boundTp, "BoundRealTpRequiresTimesInDomain"),
   (``RuntimeError.unboundedHorizon, "Compile(CompileError::UnboundedHorizon)")]

private structure Env where
  values : List (FVarId × String) := []
  views : List FVarId := []
  evalOps : Option FVarId := none
  project : Option FVarId := none
  ctraEval : Option FVarId := none
  quantifierTypes : Option (Expr × Expr) := none
  conjunctions : Bool := false

private def localId (x : Expr) : MetaM FVarId :=
  if let .fvar id := x then pure id else throwError "expected local binder: {x}"

private def Env.bind (env : Env) (x : Expr) (value : String) : MetaM Env :=
  return { env with values := (← localId x, value) :: env.values }

private def ppCall (name : String) (values : List String) : String :=
  name ++ "(" ++ String.intercalate ", " values ++ ")"

private def wrapped (s : String) : String := "(" ++ s ++ ")"

private def indent (text : String) : String :=
  String.intercalate "\n" (text.splitOn "\n" |>.map ("    " ++ ·))

private partial def conjuncts (expr : Expr) : List Expr :=
  if expr.isAppOfArity ``And 2 then
    let args := expr.getAppArgs
    conjuncts args[0]! ++ conjuncts args[1]!
  else [expr]

private def isNatComparator (type inst : Expr) (lt : Bool) : Bool :=
  type.isConstOf ``Nat && inst.isConstOf (if lt then ``instLTNat else ``instLENat)

private def isRatComparator (type inst : Expr) : Bool :=
  type.isConstOf ``Rat && inst.isConstOf ``Rat.instLT

private partial def lower (env : Env) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if let .fvar id := e then
    let some text := env.values.lookup id | throwError "unbound: {e}"
    return text
  if let .letE name ty value body _ := e then
    let spelling := name.toString
    unless ["h", "collapsed", "body"].contains spelling do throwError "unsupported local binding: {e}"
    let expr ← lower { env with conjunctions := false } value
    return ← withLetDecl name ty value fun var => do
      let code ← lower (← env.bind var spelling) (body.instantiate1 var)
      return "let " ++ spelling ++ " = " ++ expr ++ ";\n" ++ code
  if let .forallE _ ty body _ := e then
    if !body.hasLooseBVars && (← isProp ty) then
      let env := { env with conjunctions := false }
      let hypotheses ← (conjuncts ty).mapM (lower env)
      let proposition ← lower env body
      match hypotheses with
      | [single] => return wrapped (single ++ " ==> " ++ proposition)
      | _ =>
        let condition := String.intercalate "\n    && " hypotheses
        return wrapped (condition ++ "\n    ==> " ++ proposition)
    let some (traceTy, valueTy) := env.quantifierTypes | throwError "unsupported universal: {e}"
    return ← forallTelescope e fun xs proposition => do
      unless xs.size == 3 && (← isDefEq (← inferType xs[0]!) traceTy) &&
          (← inferType xs[1]!).isConstOf ``Nat && (← isDefEq (← inferType xs[2]!) valueTy) &&
          (proposition.isAppOfArity ``evalSound 10 || proposition.isAppOfArity ``collapseSound 11) do
        throwError "unsupported runtime contract quantifier: {e}"
      let env ← env.bind xs[0]! "trace"
      let env ← env.bind xs[1]! "anchor"
      let env ← env.bind xs[2]! "env"
      let result ← lower { env with quantifierTypes := none, conjunctions := false } proposition
      return "forall|trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>|\n    #[trigger] " ++ result
  let args := e.getAppArgs
  if let .fvar id := e.getAppFn then
    if env.project == some id && args.size == 1 then
      return (← lower env args[0]!) ++ ".plan_spec()"
    if env.ctraEval == some id && args.size == 4 then
      return ppCall "eval_plan_spec" (← args.toList.mapM (lower env))
    throwError "unsupported callback: {e}"
  let some f := e.getAppFn.constName? | throwError "unsupported runtime expression: {e}"
  if let some obs := observations.find? (·.source == f) then
    unless args.size == obs.parameters + obs.arity + 1 &&
        ((args[obs.parameters]!.fvarId?.map env.views.contains).getD false) do
      throwError "unexpected runtime view arguments: {e}"
    let actuals ← (args.extract (obs.parameters + 1) args.size).toList.mapM (lower env)
    return ← obs.render actuals
  if let some error := errors.lookup f then
    unless args.isEmpty do throwError "unexpected error payload: {e}"
    return "LraPhillyRqcError::" ++ error
  if f == ``Bool.true && args.isEmpty then return "true"
  if f == ``Bool.false && args.isEmpty then return "false"
  if [``Bool.not, ``Not, ``Decidable.decide].contains f then
    let arity := if f == ``Decidable.decide then 2 else 1
    unless args.size == arity do throwError "unexpected logical unary operator: {e}"
    let expr ← lower { env with conjunctions := false } args[0]!
    return if f == ``Decidable.decide then expr else "!" ++ wrapped expr
  if e.isAppOfArity ``And 2 && env.conjunctions then
    let fields ← (conjuncts e).mapM (lower { env with conjunctions := false })
    return String.intercalate "\n" (fields.map ("&&& " ++ ·))
  if [``And, ``Or, ``Iff, ``Bool.and, ``Bool.or].contains f then
    unless args.size == 2 do throwError "unexpected logical binary operator: {e}"
    let left ← lower { env with conjunctions := false } args[0]!
    let right ← lower { env with conjunctions := false } args[1]!
    let op := if f == ``And || f == ``Bool.and then " && " else if f == ``Iff then " == " else " || "
    return wrapped (left ++ op ++ right)
  if e.isAppOfArity ``Eq 3 then
    let left ← lower env args[1]!
    if args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
      return left
    let lhs := if args[0]!.isConstOf ``Nat && args[1]!.isAppOfArity ``EvalOps.planEnvLen 6 then
      left ++ " as nat" else left
    return lhs ++ " == " ++ (← lower env args[2]!)
  if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 then
    let lt := f == ``LT.lt
    unless isNatComparator args[0]! args[1]! lt || (lt && isRatComparator args[0]! args[1]!) do
      throwError "unexpected runtime comparison: {e}"
    let op := if lt then " < " else " <= "
    return (← lower env args[2]!) ++ op ++ (← lower env args[3]!)
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Rat then
    let zero := mkRawNatLit 0
    let canonical := mkApp (mkConst ``Rat.instOfNat) zero
    unless args[1]! == zero && (← isDefEq args[2]! canonical) do
      throwError "unsupported rational constant: {e}"
    return "(0 as real)"
  if e.isAppOfArity ``Option.some 2 then
    return ppCall "Some" [← lower env args[1]!]
  if e.isAppOfArity ``Option.none 1 then return "None"
  if e.isAppOfArity ``Option.isSome 2 || e.isAppOfArity ``Option.isNone 2 then
    let method := if f == ``Option.isSome then "is_some" else "is_none"
    return (← lower env args[1]!) ++ "." ++ method ++ "()"
  if e.isAppOfArity ``Option.getD 3 && args[0]!.isConstOf ``Rat then
    let value ← lower env args[1]!
    let fallback ← lower env args[2]!
    return "(match " ++ value ++ " { Some(bound) => bound, None => " ++ fallback ++ " })"
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    unless (← lower env args[2]!) == "h" do throwError "expected the horizon tuple: {e}"
    return if f == ``Prod.fst then "h.0" else "h.1"
  if e.isAppOfArity ``ite 5 && (← isDefEq args[0]! (mkApp (mkConst ``Option [0]) (mkConst ``RuntimeError))) then
    let test ← lower env args[1]!
    let yes ← lower env args[3]!
    let other ← lower env args[4]!
    let tail := if args[4]!.isAppOfArity ``ite 5 then other else "{\n" ++ indent other ++ "\n}"
    return "if " ++ test ++ " {\n" ++ indent yes ++ "\n} else " ++ tail
  if e.isAppOfArity ``evalError 9 || e.isAppOfArity ``evalSound 10 then
    unless args[4]!.fvarId? == env.evalOps && env.evalOps.isSome do
      throwError "unexpected runtime evaluation policy: {e}"
    let fn := if f == ``evalError then "lra_philly_eval_error_spec" else "lra_philly_eval_sound_spec"
    return ppCall fn (← (args.extract 5 args.size).toList.mapM (lower env))
  if e.isAppOfArity ``inputError 4 then
    unless (args[1]!.fvarId?.map env.views.contains).getD false do
      throwError "unexpected runtime compiler input policy: {e}"
    return ppCall "lra_philly_input_error_spec" (← (args.extract 2 args.size).toList.mapM (lower env))
  if e.isAppOfArity ``collapseSound 11 || e.isAppOfArity ``compiled 10 then
    unless args[if f == ``compiled then 5 else 4]!.fvarId? == env.evalOps && env.evalOps.isSome do
      throwError "unexpected runtime soundness policy: {e}"
    let start := if f == ``compiled then 7 else 5
    let fn := if f == ``compiled then "lra_philly_compiled_spec" else "lra_collapse_sound_spec"
    return ppCall fn (← (args.extract start args.size).toList.mapM (lower env))
  throwError "unsupported runtime expression: {e}"

private structure Slot where
  source : Name
  target : String
  signature : String
  arity : Nat
  values : List (Nat × String)
  views : List Nat := []
  evalOps : Option Nat := none
  callbacks : Bool := false
  universal : Bool := false

private def slots : List Slot :=
  [⟨``collapseSound, "lra_collapse_sound_spec",
    "(\n    sep_tp: bool, source: CoreFormula, collapsed: CoreFormula,\n    trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>,\n) -> bool",
    11, [(5,"sep_tp"),(6,"source"),(7,"collapsed"),(8,"trace"),(9,"anchor"),(10,"env")], [4], none, false, false⟩,
   ⟨``evalProjection, "eval_lra_philly_plan_spec",
    "(\n    plan: LraPhillyCollapsedPlan, trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>,\n) -> bool",
    10, [(6,"plan"),(7,"trace"),(8,"anchor"),(9,"env")], [], none, true, false⟩,
   ⟨``evalError, "lra_philly_eval_error_spec",
    "(\n    plan: LraPhillyCollapsedPlan, trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>,\n) -> Option<LraPhillyRqcError>",
    9, [(5,"plan"),(6,"trace"),(7,"anchor"),(8,"env")], [4], some 4, false, false⟩,
   ⟨``evalSound, "lra_philly_eval_sound_spec",
    "(\n    source: CoreFormula, plan: LraPhillyCollapsedPlan, trace: IndexedTrace,\n    anchor: usize, env: Seq<ExactRat>,\n) -> bool",
    10, [(5,"source"),(6,"plan"),(7,"trace"),(8,"anchor"),(9,"env")], [4], some 4, false, false⟩,
   ⟨``inputError, "lra_philly_input_error_spec",
    "(sep_tp: bool, f: CoreFormula) -> Option<LraPhillyRqcError>",
    4, [(2,"sep_tp"),(3,"f")], [1], none, false, false⟩,
   ⟨``compiled, "lra_philly_compiled_spec",
    "(sep_tp: bool, f: CoreFormula, plan: LraPhillyCollapsedPlan) -> bool",
    10, [(7,"sep_tp"),(8,"f"),(9,"plan")], [5,6], some 5, false, true⟩]

private def emitSlot (slot : Slot) : MetaM Unit := do
  let .defnInfo decl ← getConstInfo slot.source | throwError "expected runtime definition: {slot.source}"
  lambdaTelescope decl.value fun xs body => do
    unless xs.size == slot.arity do throwError "runtime declaration arity changed: {slot.source}"
    let views ← slot.views.mapM (fun i => localId xs[i]!)
    let project ← if slot.callbacks then some <$> localId xs[4]! else pure none
    let ctraEval ← if slot.callbacks then some <$> localId xs[5]! else pure none
    let env : Env := {
      views := views
      evalOps := ← slot.evalOps.mapM (fun i => localId xs[i]!)
      project := project
      ctraEval := ctraEval
      quantifierTypes := if slot.universal then some (xs[2]!,xs[3]!) else none
      conjunctions := slot.universal
    }
    let env ← slot.values.foldlM (fun env (i, rustName) => do
      let x := xs[i]!
      let leanName := if rustName == "sep_tp" then "sepTp" else rustName
      unless (← x.fvarId!.getDecl).userName.toString == leanName do
        throwError "expected model binder {leanName} in {slot.source}"
      if rustName == "anchor" && !(← inferType x).isConstOf ``Nat then
        throwError "expected a natural-number anchor in {slot.source}"
      env.bind x rustName) env
    let code ← lower env body
    LeanVerus.emit "lra_rqc_philly" "" slot.target "spec" slot.source.toString
      ("pub open spec fn " ++ slot.target ++ slot.signature ++ " {\n" ++ indent code ++ "\n}")

/-- Shared readers for the boundary observations. Interface signatures fix
Rust argument storage. Branch conditions and observations come from Lean. -/
private def viewInputs (xs : Array Expr) (views : List Nat) (bindings : List (Nat × String))
    (evalOps : Option Nat := none) (quantified : Bool := false) : MetaM Env := do
  let env : Env := {
    views := ← views.mapM (fun i => localId xs[i]!)
    evalOps := ← evalOps.mapM (fun i => localId xs[i]!)
    quantifierTypes := if quantified then some (xs[2]!, xs[3]!) else none
  }
  bindings.foldlM (fun env (i, name) => env.bind xs[i]! name) env

private def pairFields (body : Expr) : MetaM (Expr × Expr) := do
  unless body.isAppOfArity ``Prod.mk 4 do throwError "expected boundary observation pair: {body}"
  let args := body.getAppArgs
  return (args[2]!, args[3]!)

private def lowerNegated (env : Env) (body : Expr) : MetaM String := do
  unless body.isAppOfArity ``Bool.not 1 do throwError "expected rejection guard: {body}"
  return "!" ++ (← lower env body.appArg!)

private def resultFn (name params result : String) : String :=
  "pub fn " ++ name ++ "(\n" ++ params ++ "\n) -> (result: Result<" ++ result ++
    ", LraPhillyRqcError>)\n    ensures\n"

private def collapseParams : String := "    sep_tp: bool,\n    f: &CoreFormula,"

private def readIndexFailure : MetaM String := do
  let .defnInfo d ← getConstInfo ``indexFailure | throwError "missing index diagnostic model"
  lambdaTelescope d.value fun xs body => do
    unless xs.size == 5 do throwError "unexpected index diagnostic arity"
    lowerNegated (← viewInputs xs [2] [(3, "sep_tp"), (4, "*f")]) body

private def renderIndexError (condition : String) : String :=
  "                Err(error) => matches!(error, LraPhillyRqcError::BinderIndexOverflow\n" ++
  "                    | LraPhillyRqcError::BinderIndexUnderflow)\n" ++
  "                    && " ++ condition ++ ",\n"

private def emitCollapseContract : MetaM Unit := do
  let n := ``CRV.rqcCollapseLraPhilly
  forallTelescope (← getConstInfo n).type fun xs body => do
    unless xs.size == 4 && (← inferType xs[0]!).isConstOf ``Bool &&
      body.isAppOfArity ``CRV.CoreFormula 2 && (← isDefEq body (← inferType xs[3]!)) do
      throwError "unexpected Lean collapse interface"
  let .defnInfo guards ← getConstInfo ``collapseGuards | throwError "missing collapse guard model"
  let (linear, tp) ← lambdaTelescope guards.value fun xs body => do
    unless xs.size == 4 do throwError "unexpected collapse guard arity"
    let env ← viewInputs xs [1] [(2, "sep_tp"), (3, "*f")]
    let (a, b) ← pairFields body
    unless b.isAppOfArity ``Bool.and 2 do throwError "unexpected bound Tp condition"
    let args := b.getAppArgs
    return (← lowerNegated env a, (← lowerNegated env args[0]!) ++ " && " ++ (← lowerNegated env args[1]!))
  let .defnInfo success ← getConstInfo ``collapseSuccess | throwError "missing collapse success model"
  let fields ← lambdaTelescope success.value fun xs body => do
    unless xs.size == 12 && (conjuncts body).length == 5 do
      throwError "unexpected collapse success obligations"
    let env ← viewInputs xs [5, 6, 7, 8] [(9, "sep_tp"), (10, "*f"), (11, "collapsed")] (some 5) true
    (conjuncts body).mapM (lower env)
  let guard (condition kind : String) : String :=
    "if " ++ condition ++ " {\n            result is Err && result->Err_0 == LraPhillyRqcError::" ++
    kind ++ "\n        } else "
  let ok := String.intercalate "\n" (fields.map fun field =>
    indent (indent (indent (indent (indent ("&&& " ++ field))))))
  let code := resultFn "rqc_collapse_lra_philly" collapseParams "CoreFormula" ++ "        " ++
    guard linear "NonLinearExRTarget" ++ guard tp "BoundRealTpRequiresTimesInDomain" ++ "{\n" ++
    "            match result {\n                Ok(collapsed) => {\n" ++ ok ++
    "\n                },\n" ++ renderIndexError (← readIndexFailure) ++ "            }\n        },"
  LeanVerus.emit "lra_rqc_philly" "" "rqc_collapse_lra_philly" "exec" n.toString code

private def emitCompileContract : MetaM Unit := do
  let n := ``CRV.compileLraPhillyRqc
  forallTelescope (← getConstInfo n).type fun xs body => do
    unless xs.size == 4 && (← inferType xs[0]!).isConstOf ``Bool &&
      (← inferType xs[3]!).isAppOfArity ``CRV.CoreFormula 2 && body.isAppOfArity ``Except 2 &&
      body.getAppArgs[0]!.isConstOf ``CRV.CompileError &&
      body.getAppArgs[1]!.isAppOfArity ``CRV.LraPhillyPlan 2 do
      throwError "unexpected Lean Philly compiler interface"
  let .defnInfo observations ← getConstInfo ``compileObservations | throwError "missing compiler boundary model"
  let (diagnostic, capacity, success, nonAffine) ← lambdaTelescope observations.value fun xs body => do
    unless xs.size == 12 do throwError "unexpected compiler boundary arity"
    let env ← viewInputs xs [5, 6, 7, 8] [(9, "sep_tp"), (10, "*f"), (11, "plan")] (some 5)
    let (diagnostic, rest) ← pairFields body
    let (capacity, rest) ← pairFields rest
    let (success, nonAffine) ← pairFields rest
    unless capacity.isAppOfArity ``LT.lt 4 do throwError "unexpected machine width comparison"
    let cmp := capacity.getAppArgs
    unless isNatComparator cmp[0]! cmp[1]! true do throwError "expected a natural index bound"
    return (← lower env diagnostic, (← lower env cmp[3]!) ++ " > " ++ (← lower env cmp[2]!),
      ← lower env success, ← lower env nonAffine)
  let code := resultFn "compile_lra_philly_rqc" collapseParams "LraPhillyCollapsedPlan" ++
    "        match " ++ diagnostic ++ " {\n" ++
    "            Some(error) => result == Err(error),\n" ++
    "            None if " ++ capacity ++ " =>\n" ++
    "                result == Err(LraPhillyRqcError::BinderIndexOverflow),\n" ++
    "            None => match result {\n" ++
    "                Ok(plan) => " ++ success ++ ",\n" ++
    "                Err(LraPhillyRqcError::Compile(CompileError::NonAffineProduct)) =>\n" ++
    "                    " ++ nonAffine ++ ",\n" ++ renderIndexError (← readIndexFailure) ++
    "            },\n        },"
  LeanVerus.emit "lra_rqc_philly" "" "compile_lra_philly_rqc" "exec" n.toString code

private def emitEvalContract : MetaM Unit := do
  let n := ``CRV.evalLraPhillyPlan
  forallTelescope (← getConstInfo n).type fun xs body => do
    unless xs.size == 6 && (← inferType xs[2]!).isAppOfArity ``CRV.LraPhillyPlan 2 &&
      (← inferType xs[3]!).isAppOfArity ``CRV.RationalIndexedTrace 1 &&
      (← inferType xs[4]!).isAppOfArity ``Fin 1 && body.isConstOf ``Bool do
      throwError "unexpected Lean Philly evaluator interface"
  let .defnInfo observations ← getConstInfo ``evalObservations | throwError "missing evaluator boundary model"
  let (diagnostic, answer) ← lambdaTelescope observations.value fun xs body => do
    unless xs.size == 9 && (← inferType xs[7]!).isConstOf ``Nat do
      throwError "unexpected evaluator boundary arity or anchor"
    let env ← viewInputs xs [4] [(5, "*plan"), (6, "*trace"), (7, "anchor"), (8, "env@")] (some 4)
    let (diagnostic, answer) ← pairFields body
    return (← lower env diagnostic, ← lower env answer)
  let params := "    plan: &LraPhillyCollapsedPlan,\n    trace: &IndexedTrace,\n    anchor: usize,\n    env: &[ExactRat],"
  let code := resultFn "try_eval_lra_philly_plan" params "bool" ++
    "        result == match " ++ diagnostic ++ " {\n" ++
    "            Some(error) => Err(error),\n" ++
    "            None => Ok(" ++ answer ++ "),\n        },"
  LeanVerus.emit "lra_rqc_philly" "" "try_eval_lra_philly_plan" "exec" n.toString code

run_meta do
  let admitted := [``propext, ``Classical.choice, ``Quot.sound]
  for link in [``evalError_none, ``evalProjection_affine, ``collapseSound_lean, ``evalSound_lean, ``compiled_shape] do
    let unexpected := (← Lean.collectAxioms link).filter fun n => !admitted.contains n
    unless unexpected.isEmpty do throwError "unexpected axioms in {link}: {unexpected}"
  slots.forM emitSlot
  emitCollapseContract
  emitCompileContract
  emitEvalContract

end LeanVerus.LraRuntime
