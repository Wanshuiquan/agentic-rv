import Emit
import PlansModel

open Lean Meta LeanVerus.Numeric

namespace LeanVerus.Plans

private structure Layout where
  moduleName : String
  owner : String
  query : String
  queryWf : String
  leanPlan : Name
  leanBody : Name

private def plans : List Layout :=
  [⟨"compiler", "CTRAPlan", "ExecutableQuery", "lra_query_wf_spec",
    ``CRV.CTRAPlan, ``CRV.ExecutableQuery⟩,
   ⟨"lia_compiler", "LiaCTRAPlan", "LiaExecutableQuery", "lia_query_wf_spec",
    ``CRV.LiaCTRAPlan, ``CRV.LiaExecutableQuery⟩,
   ⟨"nra_compiler", "NraCTRAPlan", "NraExecutableQuery", "nra_query_wf_spec",
    ``CRV.NraCTRAPlan, ``CRV.NraProgram⟩]

private structure PhillyLayout where
  moduleName : String
  owner : String
  innerPlan : String
  query : String
  wf : String
  minEnv : String
  noProject : Option String

private def philly : List PhillyLayout :=
  [⟨"lra_rqc_philly", "LraPhillyCollapsedPlan", "CTRAPlan", "ExecutableQuery",
     "lra_philly_plan_wf_spec", "lra_query_min_env_spec", none⟩,
   ⟨"lia_rqc_philly", "LiaPhillyCollapsedPlan", "LiaCTRAPlan", "LiaExecutableQuery",
     "lia_philly_plan_wf_spec", "lia_query_min_env_spec", some "lia_query_no_project_spec"⟩]

private structure Field where
  source : Name
  rustName : String
  rustType : String
  execBinder : String := "res"
  byRef : Bool := true

private def Field.specName (field : Field) : String := field.rustName ++ "_spec"

private def planFields (query : String) : List Field :=
  [⟨``Plan.body, "body", query, "res", true⟩,
   ⟨``Plan.past, "past", "ExactRat", "res", true⟩,
   ⟨``Plan.future, "future", "ExactRat", "res", true⟩]

private def phillyFields (innerPlan query : String) : List Field :=
  [⟨``Collapsed.plan, "plan", innerPlan, "plan", true⟩,
   ⟨``Collapsed.body, "body", query, "res", true⟩,
   ⟨``Collapsed.past, "past", "ExactRat", "res", true⟩,
   ⟨``Collapsed.future, "future", "ExactRat", "res", true⟩,
   ⟨``Collapsed.sepTp, "sep_tp", "bool", "sep_tp", false⟩,
   ⟨``Collapsed.needsTimesInDomain, "requires_times_in_data_domain", "bool", "required", false⟩,
   ⟨``Collapsed.minEnvLen, "min_env_len", "usize", "len", false⟩]

private def allFields : List Field := planFields "" ++ phillyFields "" ""

private def isProjection (n : Name) : MetaM Bool :=
  return ((← getEnv).getProjectionFnInfo? n).isSome

private def validateLeanProjection (layout : Layout) (field : Field) : MetaM Name := do
  let src := Name.str layout.leanPlan field.rustName
  unless ← isProjection src do throwError "expected Lean plan projection {src}"
  let decl ← getConstInfo src
  forallTelescope decl.type fun xs out => do
    let expectedHead := if field.rustName == "body" then layout.leanBody else ``Rat
    unless xs.size == 3 && out.getAppFn.isConstOf expectedHead &&
        (← inferType xs[2]!).getAppFn.isConstOf layout.leanPlan do
      throwError "unexpected Lean plan projection type {decl.type}"
    return src

private structure Callbacks where
  queryWf : Option (FVarId × String) := none
  planWf : Option FVarId := none
  minEnv : Option (FVarId × String) := none
  noProject : Option (FVarId × String) := none

private structure Env where
  self : FVarId
  receiver : String
  callbacks : Callbacks := {}
  rawField : Bool := false
  liaEnvCast : Bool := false

private def asFVar (x : Expr) : MetaM FVarId :=
  if let .fvar id := x then pure id else throwError "expected a local variable, found {x}"

private def withBody (name : Name) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let some v := (← getConstInfo name).value? | throwError "not a definition: {name}"
  lambdaTelescope v k

private def parens (expr : String) : String := "(" ++ expr ++ ")"
private def method (receiver name : String) : String := receiver ++ "." ++ name ++ "()"

private def isWindowProjection (x : Expr) : Bool :=
  [``Plan.past, ``Plan.future].any (fun n => x.isAppOfArity n 2)

private partial def lower (env : Env) (e : Expr) : MetaM String := do
  let e := e.consumeMData
  if e.isFVar then
    unless e.fvarId! == env.self do throwError "unexpected plan variable: {e}"
    return env.receiver
  let args := e.getAppArgs
  if let .fvar id := e.getAppFn then
    unless args.size == 1 do throwError "unexpected callback arity: {e}"
    let arg ← lower env args[0]!
    if env.callbacks.planWf == some id then return method arg "wf"
    for callback in [env.callbacks.queryWf, env.callbacks.minEnv, env.callbacks.noProject] do
      if let some (candidate, name) := callback then
        if id == candidate then return name ++ parens arg
    throwError "unbound plan callback: {e}"
  let some f := e.getAppFn.constName? | throwError "unsupported plan expression: {e}"
  if let some field := allFields.find? (·.source == f) then
    unless args.size == 2 do throwError "unexpected plan field arity: {e}"
    let recv ← lower env args[1]!
    return if env.rawField then recv ++ "." ++ field.rustName else method recv field.specName
  if e.isAppOfArity ``And 2 then
    return (← lower env args[0]!) ++ "\n    && " ++ (← lower env args[1]!)
  if e.isConstOf ``rat_zero then return "crate::num::rat_zero()"
  if e.isAppOfArity ``rat_wf 1 && isWindowProjection args[0]! then
    return method (← lower env args[0]!) "wf"
  if e.isAppOfArity ``rat_le 2 then
    let pack (x : Expr) : MetaM String := do
      let code ← lower env x
      if x.isConstOf ``rat_zero then return code
      if isWindowProjection x then return method code "view_rat"
      throwError "expected a plan horizon projection: {x}"
    return "crate::num::rat_le(" ++ (← pack args[0]!) ++ ", " ++ (← pack args[1]!) ++ ")"
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool then
    return (← lower env args[1]!) ++ " == " ++ (← lower env args[2]!)
  if e.isAppOfArity ``LE.le 4 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``instLENat then
    return (← lower env args[2]!) ++ " <= " ++ (← lower env args[3]!) ++
      (if env.liaEnvCast && args[3]!.isAppOfArity ``Collapsed.minEnvLen 2 then " as nat" else "")
  throwError "unsupported plan expression: {e}"

private def indent (text : String) : String :=
  String.intercalate "\n" (text.splitOn "\n" |>.map ("    " ++ ·))

private def spec (sig body : String) : String := sig ++ " {\n" ++ indent body ++ "\n}"

private def emitField (moduleName owner : String) (field : Field) (source : Name)
    (openSpec : Bool) (modelBody : String) : IO Unit := do
  let publish := if openSpec then "open" else "closed"
  let specSig := "pub " ++ publish ++ " spec fn " ++ field.specName ++ "(&self) -> " ++ field.rustType
  LeanVerus.emit moduleName owner field.specName "spec" source.toString (spec specSig modelBody)
  let execType := (if field.byRef then "&" else "") ++ field.rustType
  let execSig := "pub fn " ++ field.rustName ++ "(&self) -> (" ++ field.execBinder ++ ": " ++ execType ++ ")"
  let value := (if field.byRef then "*" else "") ++ field.execBinder
  LeanVerus.emit moduleName owner field.rustName "exec" source.toString
    (execSig ++ "\n    ensures\n        " ++ value ++ " == " ++ method "self" field.specName ++ ",")

/-- Lower a projection from either the proved plan storage model or the Philly
metadata record. `validateLeanProjection` additionally checks the corresponding
original declaration for each of the three base layouts. -/
private def lowerProjection (structureName : Name) (field : Field) : MetaM String := do
  withLocalDeclD `Body (mkSort 1) fun typ =>
    withLocalDeclD `plan (mkApp (mkConst structureName) typ) fun recv => do
      let env : Env := ⟨← asFVar recv, "self", {}, true, false⟩
      lower env (mkApp2 (mkConst field.source) typ recv)

private def emitPlan (layout : Layout) : MetaM Unit := do
  for field in planFields layout.query do
    let source ← validateLeanProjection layout field
    let modelBody ← lowerProjection ``Plan field
    emitField layout.moduleName layout.owner field source false modelBody
  withBody ``Plan.wf fun xs body => do
    unless xs.size == 3 do throwError "unexpected base plan well-formedness"
    let callbacks : Callbacks := { queryWf := some (← asFVar xs[2]!, layout.queryWf) }
    let env : Env := { self := ← asFVar xs[1]!, receiver := "self", callbacks := callbacks }
    let code := spec "pub open spec fn wf(&self) -> bool" (← lower env body)
    LeanVerus.emit layout.moduleName layout.owner "wf" "spec" (``Plan.wf).toString code

private def emitPhilly (layout : PhillyLayout) : MetaM Unit := do
  for field in phillyFields layout.innerPlan layout.query do
    if ← isProjection field.source then
      emitField layout.moduleName layout.owner field field.source false (← lowerProjection ``Collapsed field)
    else
      withBody field.source fun xs body => do
        unless xs.size == 2 do throwError "unexpected collapsed plan accessor"
        let env : Env := { self := ← asFVar xs[1]!, receiver := "self" }
        emitField layout.moduleName layout.owner field field.source true (← lower env body)
  let model := if layout.noProject.isSome then ``Collapsed.wfLia else ``Collapsed.wfLra
  withBody model fun xs body => do
    let slots := if layout.noProject.isSome then 5 else 4
    unless xs.size == slots do throwError "unexpected Philly well-formedness"
    let noProject ← match layout.noProject with
      | some name => pure (some (← asFVar xs[3]!, name))
      | none => pure none
    let receiver := if layout.noProject.isSome then "p" else "plan"
    let callbacks : Callbacks := {
      planWf := some (← asFVar xs[2]!)
      minEnv := some (← asFVar xs[slots-1]!, layout.minEnv)
      noProject := noProject
    }
    let env : Env := {
      self := ← asFVar xs[1]!
      receiver := receiver
      callbacks := callbacks
      liaEnvCast := layout.noProject.isSome
    }
    let sig := "pub open spec fn " ++ layout.wf ++ "(" ++ receiver ++ ": " ++ layout.owner ++ ") -> bool"
    LeanVerus.emit layout.moduleName "" layout.wf "spec" model.toString (spec sig (← lower env body))
  if layout.noProject.isSome then
    LeanVerus.emit layout.moduleName layout.owner "wf" "spec" model.toString
      (spec "pub open spec fn wf(&self) -> bool" (layout.wf ++ "(*self)"))

run_meta do
  plans.forM emitPlan
  for layout in plans do
    if layout.leanPlan != ``CRV.NraCTRAPlan then
      let name := if layout.leanPlan == ``CRV.CTRAPlan then "build_lra_ctra" else "build_lia_ctra"
      let fields := planFields layout.query
      let inputs := fields.map fun x => x.rustName ++ ": " ++ x.rustType
      let posts := fields.map fun x => "        out." ++ x.specName ++ "() == " ++ x.rustName ++ ","
      LeanVerus.emit layout.moduleName "" name "exec" (``Plan.mk).toString
        ("pub(crate) fn " ++ name ++ "(" ++ String.intercalate ", " inputs ++ ")\n" ++
          "    -> (out: " ++ layout.owner ++ ")\n    ensures\n" ++ String.intercalate "\n" posts)
  philly.forM emitPhilly

end LeanVerus.Plans
