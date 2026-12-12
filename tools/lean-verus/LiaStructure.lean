import Emit
import CrvBlock5.RqcLIA
import NumericLower

/-! Emit recursive LIA structure tests by compiling the elaborated Lean
constructor equations. The Rust ghost enums merge several source constructors.
The compiler checks all merged equations agree after erasing unused fields. -/

namespace LeanVerus.LiaStructure

open Lean Meta
open LeanVerus.Numeric

def maskLookup (mask : List Bool) (i : Nat) : Bool := (mask[i]?).getD false

theorem maskLookup_index (mask : List Bool) (i : Nat) :
    maskLookup mask i = if h : i < mask.length then mask[i] else false := by
  by_cases h : i < mask.length
  · simp [maskLookup, h]
  · simp [maskLookup, h]

theorem maskLookup_lift {W : Type} (ix : W → Nat) (mask : List Bool) (mark : Bool)
    (v : Option W) :
    maskLookup (mark :: mask) (v.elim 0 fun w => ix w + 1) =
      v.elim mark (fun w => maskLookup mask (ix w)) := by
  cases v <;> simp [maskLookup]

theorem maskLookup_empty (i : Nat) : maskLookup [] i = false := by
  simp [maskLookup]

/-- Erasing bound integer payloads preserves constant detection when later
control flow depends only on the presence of that payload. -/
theorem option_presence_bind {α β : Type} (opt : Option α) (next : α → Option β) (present : Bool)
    (h : ∀ x, (next x).isSome = present) :
    (opt.bind next).isSome = (opt.isSome && present) := by
  cases opt <;> simp [h]

private structure Variant where
  name : String
  fields : List (Nat × String)

private def formulaLayout (ctor : Name) : List Variant :=
  let v := fun name fields => [{name, fields : Variant}]
  match ctor.getString! with
  | "rel" => v "Rel" []
  | "tp" => v "Tp" [(0, "v")]
  | "neg" => v "Unary" [(0, "*p")]
  | "prev" | "once" | "next" | "eventually" => v "Unary" [(1, "*p")]
  | "conj" | "disj" => v "Binary" [(0, "*p"), (1, "*q")]
  | "since" | "until" => v "Binary" [(1, "*p"), (2, "*q")]
  | "exAdom" => v "ExAdom" [(0, "*p")]
  | "exZ" => v "ExZ" [(0, "*p")]
  | _ => []

private def atomLayout (ctor : Name) : List Variant :=
  match ctor.getString! with
  | "cmp" => [⟨"Cmp", [(1, "a"), (2, "b")]⟩]
  | "congr" => [⟨"Congr", [(0, "p")]⟩]
  | _ => []

private def polyLayout (ctor : Name) : List Variant :=
  match ctor.getString! with
  | "const" => [⟨"Const", []⟩]
  | "var" => [⟨"Var", [(0, "v")]⟩]
  | "add" | "sub" => [⟨"AddOrSub", [(0, "*a"), (1, "*b")]⟩]
  | "mul" => [⟨"Mul", [(0, "*a"), (1, "*b")]⟩]
  | _ => []

private def queryLayout (ctor : Name) : List Variant :=
  let v := fun name fields => [{name, fields : Variant}]
  match ctor.getString! with
  | "atom" | "rel" | "tp" => v "Leaf" []
  | "neg" | "adom" => v "Unary" [(0, "*p")]
  | "prev" | "once" | "next" | "eventually" => v "Unary" [(1, "*p")]
  | "conj" | "disj" => v "Binary" [(0, "*p"), (1, "*q")]
  | "since" | "until" => v "Binary" [(1, "*p"), (2, "*q")]
  | "project" => v "Project" []
  | _ => []

private def specs : List (Name × (String × Bool)) := [
  (``CRV.IntFormula.NoExZ, ("no_ex_z_view", false)),
  (``CRV.IntPoly.NoVarIn, ("int_poly_no_var_in", true)),
  (``CRV.IntPoly.LinearIn, ("int_poly_linear_in", true)),
  (``CRV.IntFormula.LinearInExZAux, ("linear_in_ex_z_view", true)),
  (``CRV.IntFormula.NoBoundExZTpAux, ("no_bound_ex_z_tp_view", true)),
  (``CRV.LiaQueryPlan.NoProject, ("lia_query_project_free", false))]

private def renderMask (parent : Expr) (e : Expr) : MetaM String := do
  if e == parent then return "mask"
  return ← lambdaTelescope e fun xs body => do
    unless xs.size == 1 do throwError "expected one binder for lifted target predicate: {e}"
    let v := xs[0]!
    let ty ← inferType v
    unless ty.isAppOfArity ``Option 1 do throwError "expected Option binder in target predicate: {ty}"
    let inner := ty.getAppArgs[0]!
    withLocalDeclD `w inner fun w => do
      let noVar ← mkAppOptM ``Option.none #[some inner]
      let oldVar ← mkAppM ``Option.some #[w]
      unless ← isDefEq (body.replaceFVar v oldVar) (mkApp parent w) do
        throwError "some branch of binder lift changes existing targets: {e}"
      let missing ← whnf (body.replaceFVar v noVar)
      if missing.isConstOf ``Bool.true then return "seq![true] + mask"
      else if missing.isConstOf ``Bool.false then return "seq![false] + mask"
      else throwError "none branch of binder lift is not a Boolean constant: {missing}"

private partial def render (scope : Scope) (predicate : Option Expr) (e : Expr) : MetaM Numeric.Term := do
  let e := e.consumeMData
  if e.isFVar then
    let some text := scope.lookup e.fvarId! | throwError "unbound structural term {e}"
    return ⟨text, 100⟩
  let args := e.getAppArgs
  if let some test := predicate then
    if e.getAppFn == test && args.size == 1 then
      return ⟨"is_ex_z_index(mask, " ++ (← render scope predicate args[0]!).code ++ ")", 100⟩
  let some f := e.getAppFn.constName? | throwError "unsupported structural term {e}"
  let emit := render scope predicate
  if e.isConstOf ``Bool.true then return ⟨"true", 100⟩
  if e.isConstOf ``Bool.false then return ⟨"false", 100⟩
  if args.size == 2 && [``Bool.and,``Bool.or].contains f then
    let conj := f == ``Bool.and
    let x ← emit args[0]!
    let y ← emit args[1]!
    return Numeric.Term.binary (if conj then "&&" else "||") (if conj then 30 else 20) x y
  if e.isAppOfArity ``Bool.not 1 then
    return ⟨"!" ++ (← emit args[0]!).atPrec 81, 80⟩
  if e.isAppOfArity ``Option.isSome 2 then
    let contents := args[1]!
    unless contents.isAppOfArity ``CRV.intPolyConstant 2 do throwError "unsupported option projection: {e}"
    return ⟨"int_poly_is_constant(" ++ (← emit contents.getAppArgs[1]!).code ++ ")", 100⟩
  if let some (name, needsMask) := specs.lookup f then
    let poly := f == ``CRV.IntPoly.LinearIn || f == ``CRV.IntPoly.NoVarIn
    unless args.size == (if poly then 3 else if needsMask then 4 else 3) do
      throwError "unsupported recursive application: {e}"
    let value ← emit args.back!
    let mask ← if needsMask then do
      let some test := predicate | throwError "missing outer target predicate: {e}"
      pure (", " ++ (← renderMask test args[args.size - 2]!))
    else pure ""
    return ⟨name ++ "(" ++ value.code ++ mask ++ ")", 100⟩
  throwError "unsupported structural term {e}"

private partial def renderPresence (scope : Scope) (e : Expr) : MetaM Numeric.Term := do
  let args := e.getAppArgs
  if e.isAppOfArity ``Option.some 2 then return ⟨"true", 100⟩
  if e.isAppOfArity ``Option.none 1 then return ⟨"false", 100⟩
  if e.isAppOfArity ``Pure.pure 4 then
    let someValue ← mkAppM ``Option.some #[args[3]!]
    unless ← isDefEq e someValue do throwError "nonstandard pure in constant detection: {e}"
    return ⟨"true", 100⟩
  if e.isAppOfArity ``CRV.intPolyConstant 2 then
    return ⟨"int_poly_is_constant(" ++ (← render scope none args[1]!).code ++ ")", 100⟩
  if e.isAppOfArity ``Bind.bind 6 then
    let canonical ← mkAppM ``Option.bind (args.extract 4 6)
    unless ← isDefEq e canonical do throwError "non-Option bind in constant detection: {e}"
    let lt ← renderPresence scope args[4]!
    let rt ← lambdaTelescope args[5]! fun xs body => do
      unless xs.size == 1 do throwError "expected one Option payload: {e}"
      -- Payloads do not get a runtime binding. If a Lean branch starts
      -- inspecting one to choose presence, the compiler fails closed.
      renderPresence scope body
    if rt.code == "true" then return lt
    return Numeric.Term.binary "&&" 30 lt rt
  throwError "unsupported integer-constant option: {e}"

private structure Equation where
  ctor : Name
  fields : Array Expr
  parent : Option Expr
  value : Expr

private def equations (decl type : Name) (hasPredicate : Bool)
    (compile : Equation → MetaM (List (String × String))) : MetaM (List (String × String)) := do
  let .inductInfo ty ← getConstInfo type | failure
  let some eqs ← getEqnsFor? decl | throwError "missing constructor equations for {decl}"
  let mut seen := #[]
  let mut output := []
  for eq in eqs do
    let (ctor, arms) ← forallTelescope (← getConstInfo eq).type fun xs body => do
      unless body.isAppOfArity ``Eq 3 do throwError "unsupported constructor equation for {decl}: {body}"
      let lhs := body.getAppArgs[1]!
      unless lhs.getAppFn.isConstOf decl do throwError "foreign constructor equation for {decl}: {body}"
      let inputs := lhs.getAppArgs
      let pat := inputs.back!
      let some ctor := pat.getAppFn.constName? | throwError "expected explicit source constructor: {pat}"
      let .ctorInfo info ← getConstInfo ctor | throwError "expected source constructor: {pat}"
      unless info.induct == type do throwError "unrelated constructor in {decl}: {pat}"
      let fields ← forallTelescope info.type fun params _ => do
        let actual := pat.getAppArgs
        unless params.size == actual.size && actual.size == info.numParams + info.numFields do
          throwError "incorrect constructor application: {pat}"
        let mut fields := #[]
        for i in [info.numParams:params.size] do
          let binderInfo := (← params[i]!.fvarId!.getDecl).binderInfo
          if binderInfo.isExplicit then fields := fields.push actual[i]!.consumeMData
        return fields
      unless fields.all xs.contains do
        throwError "nested or incomplete source constructor in {decl}: {pat}"
      let parent := if hasPredicate then some inputs[inputs.size-2]! else none
      if let some p := parent then
        unless p.isFVar && xs.contains p do throwError "expected a local target predicate: {p}"
      let rows ← compile ⟨ctor, fields, parent, body.getAppArgs[2]!⟩
      return (ctor, rows)
    if seen.contains ctor then throwError "duplicate source constructor in {decl}: {ctor}"
    seen := seen.push ctor
    output := output ++ arms
  unless ty.ctors.all seen.contains do throwError "missing source constructors in {decl}"
  return output

private def oneArm (projection : Variant) (row : Equation) (enumName : String)
    (presence := false) : MetaM (String × String) := do
  let mut scope : Scope := []
  let mut patArgs := #[]
  for (field, name) in projection.fields do
    let some x := row.fields[field]? | throwError "invalid Rust projection for constructor {row.ctor}"
    scope := scope ++ [(x.fvarId!, name)]
    patArgs := patArgs.push (name.dropWhile (· == '*')).toString
  let term ← if presence then renderPresence scope row.value else render scope row.parent row.value
  let args := if patArgs.isEmpty then "" else "(" ++ String.intercalate ", " patArgs.toList ++ ")"
  return (enumName ++ "::" ++ projection.name ++ args, term.code)

private def emitRecursive (decl type : Name) (name rustArg enumeration : String)
    (withMask : Bool) (layout : Name → List Variant) (presence := false) : MetaM Unit := do
  let rows ← equations decl type withMask fun row => do
    if row.ctor == ``CRV.IntFormula.atom then
      if row.value.isAppOfArity ``CRV.IntArithAtom.LinearIn 3
          && row.value.getAppArgs.back! == row.fields[0]! then
        unless some row.value.getAppArgs[1]! == row.parent do throwError "atom uses a different target mask"
        equations ``CRV.IntArithAtom.LinearIn ``CRV.IntArithAtom true fun ar => do
          (atomLayout ar.ctor).mapM fun variant => oneArm variant ar enumeration
      else
        let term ← render [] row.parent row.value
        return [(enumeration ++ "::Cmp(_, _)", term.code), (enumeration ++ "::Congr(_)", term.code)]
    else
      let variants := layout row.ctor
      unless !variants.isEmpty do throwError "no Rust projection for source constructor {row.ctor}"
      variants.mapM fun variant => do
        let arm ← oneArm variant row enumeration presence
        -- These payloads are absent from this predicate's source equation.
        -- Use wildcard patterns for the corresponding emitted arms.
        let pat := if name == "no_ex_z_view" && (variant.name == "Tp" || variant.name == "ExZ") then
            enumeration ++ "::" ++ variant.name ++ "(_)"
          else if name == "linear_in_ex_z_view" && variant.name == "Tp" then enumeration ++ "::Tp(_)"
          else if name == "int_poly_is_constant" && variant.name == "Var" then enumeration ++ "::Var(_)"
          else arm.1
        return (pat, arm.2)
  let mut combined : List (String × String) := []
  for (pat, rhs) in rows do
    if let some other := combined.lookup pat then
      unless rhs == other do throwError "different Lean equations merge into Rust pattern {pat}"
    else
      combined := combined ++ [(pat, rhs)]
  let args := if name == "int_poly_no_var_in" then
      "\n    " ++ rustArg ++ ": " ++ enumeration ++ ",\n    mask: Seq<bool>,\n"
    else
      rustArg ++ ": " ++ enumeration ++ if withMask then ", mask: Seq<bool>" else ""
  let arms := String.join (combined.map fun (pat, rhs) =>
    let rhs := if rhs.length > 100 then rhs.replace " || " "\n            || " else rhs
    "        " ++ pat ++ " => " ++ rhs ++ ",\n")
  let code := "pub open spec fn " ++ name ++ "(" ++ args ++ ") -> bool\n    decreases " ++ rustArg ++ ",\n{\n" ++
    "    match " ++ rustArg ++ " {\n" ++ arms ++ "    }\n}"
  LeanVerus.emit "lia_rqc_philly" "" name "spec" decl.toString code

private def emitMask : MetaM Unit := do
  let decl := ``maskLookup
  withBody decl ["mask", "v"] fun scope body => do
    unless body.isAppOfArity ``Option.getD 3 && body.getAppArgs[2]!.isConstOf ``Bool.false do
      throwError "expected lookup with a false out-of-range value"
    let get := body.getAppArgs[1]!
    unless get.isAppOfArity ``GetElem?.getElem? 7 do throwError "expected a bounded sequence lookup: {get}"
    let xs := get.getAppArgs
    let canonical ← mkAppM ``GetElem?.getElem? (xs.extract 5 7)
    unless ← isDefEq get canonical do throwError "nonstandard binder mask lookup: {get}"
    unless scope.lookup xs[5]!.fvarId! == some "mask" && scope.lookup xs[6]!.fvarId! == some "v" do
      throwError "mask lookup operands changed: {get}"
    LeanVerus.emit "lia_rqc_philly" "" "is_ex_z_index" "spec" decl.toString
      "pub open spec fn is_ex_z_index(mask: Seq<bool>, v: usize) -> bool {\n    (v as int) < mask.len() && mask[v as int]\n}"

private def wrapper (src : Name) (name core : String) (mask : Bool) : MetaM Unit := do
  if mask then
    let some body := (← getConstInfo src).value? | failure
    lambdaTelescope body fun xs call => do
      unless xs.size == 3 && call.getAppArgs.back! == xs[2]! do
        throwError "unexpected Lean LIA scope wrapper: {call}"
      let params := call.getAppArgs
      let expected := if core == "linear_in_ex_z_view" then ``CRV.IntFormula.LinearInExZAux else ``CRV.IntFormula.NoBoundExZTpAux
      unless call.isAppOfArity expected 4 do throwError "unexpected Lean LIA scope predicate: {call}"
      lambdaTelescope params[2]! fun _ result => do
        unless result.isConstOf ``Bool.false do throwError "non-empty initial target predicate: {call}"
  LeanVerus.emit "lia_rqc_philly" "" name "spec" src.toString
    ("pub open spec fn " ++ name ++ "(f: IntFormula) -> bool {\n    " ++
      core ++ "(int_formula_binder_view(f)" ++ (if mask then ", Seq::empty()" else "") ++ ")\n}")

def affineNoProject {σ : RV.Vocabulary} {V : Type} (q : Option (CRV.LiaQueryPlan σ V)) : Bool :=
  match q with
  | some body => body.NoProject
  | none => false

private def emitProjectWrapper : MetaM Unit := do
  let decl := ``affineNoProject
  let rows ← equations decl ``Option false fun row => do
    if row.ctor == ``Option.none then
      return [("None", (← render [] none row.value).code)]
    else
      let rhs ← render [(row.fields[0]!.fvarId!, "body")] none row.value
      return [("Some(body)", rhs.code)]
  let arms := String.join (rows.reverse.map fun (pat, rhs) => "        " ++ pat ++ " => " ++ rhs ++ ",\n")
  LeanVerus.emit "lia_rqc_philly" "" "lia_query_no_project_spec" "spec" decl.toString
    ("pub open spec fn lia_query_no_project_spec(q: LiaExecutableQuery) -> bool {\n" ++
      "    match lia_affine_query_view(q) {\n" ++ arms ++ "    }\n}")

inductive PhillyEvalError where
  | malformedTrace
  | invalidPlan
  | missingTimepoint
  | malformedEnv
  | other

/-- The wrapper's result relation includes Rust-side admission checks.
The expected result is the logical Lean evaluator's result on admitted inputs. -/
def phillyEvalResult (traceOk planOk timesOk envOk : Prop) (expected : Bool) :
    Except PhillyEvalError Bool → Prop
  | .ok ans => traceOk ∧ planOk ∧ timesOk ∧ envOk ∧ ans = expected
  | .error .malformedTrace => ¬traceOk
  | .error .invalidPlan => traceOk ∧ ¬planOk
  | .error .missingTimepoint => traceOk ∧ planOk ∧ ¬timesOk
  | .error .malformedEnv => traceOk ∧ planOk ∧ timesOk ∧ ¬envOk
  | .error .other => False

theorem phillyEvalResult_lean_ok {σ : RV.Vocabulary} {V : Type}
    (plan : CRV.LiaCTRAPlan σ V) (trace : CRV.IntIndexedTrace σ)
    (i : Fin trace.len) (env : V → Int) (required ans : Bool)
    (traceOk planOk envOk : Prop) :
    phillyEvalResult traceOk planOk (required = false ∨ CRV.LiaEventTimesInSnapshot trace)
      envOk (CRV.evalLiaPlan plan trace i env) (.ok ans)
      ↔ traceOk ∧ planOk ∧ (required = false ∨ CRV.LiaEventTimesInSnapshot trace)
        ∧ envOk ∧ ans = CRV.evalLiaPlan plan trace i env :=
  Iff.rfl

private def lowerPhillyResultTerm : Extension := fun _ recur e => do
  if e.isConstOf ``False then return some ⟨"false", 100⟩
  let args := e.getAppArgs
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool then
    requireType args[1]! (mkConst ``Bool)
    requireType args[2]! (mkConst ``Bool)
    return some (Term.binary "==" 40 (← recur args[1]!) (← recur args[2]!))
  return none

private def emitPhillyEval : MetaM Unit := do
  let decl := ``phillyEvalResult
  let names := ["trace_ok", "plan_ok", "times_ok", "env_ok",
    "eval_lia_plan_spec(plan.plan_spec(), *trace, anchor, env@)"]
  let some eqs ← getEqnsFor? decl | throwError "expected Philly result equations"
  let bodies ← eqs.toList.mapM fun name => do
    forallTelescope (← getConstInfo name).type fun xs e => do
      unless e.isAppOfArity ``Eq 3 do throwError "expected a Philly result equation: {e}"
      let lhs := e.getAppArgs[1]!
      unless lhs.isAppOfArity decl 6 && lhs.getAppArgs.extract 0 5 == xs.extract 0 5 do
        throwError "unexpected Philly result arguments: {e}"
      for j in [0:4] do requireType xs[j]! (mkSort .zero)
      requireType xs[4]! (mkConst ``Bool)
      let pattern := lhs.getAppArgs[5]!
      let (tag, bindings) ← if pattern.isAppOfArity ``Except.ok 3 && xs.size == 6 then do
          unless pattern.getAppArgs[2]! == xs[5]! do throwError "expected a bound answer: {pattern}"
          requireType xs[5]! (mkConst ``Bool)
          pure (``Except.ok, names ++ ["ans"])
        else if pattern.isAppOfArity ``Except.error 3 && xs.size == 5 then do
          let error := pattern.getAppArgs[2]!
          let .const ctor _ := error | throwError "expected an explicit Philly error: {error}"
          pure (ctor, names)
        else throwError "unsupported Philly result constructor: {pattern}"
      let term ← translateWith lowerPhillyResultTerm ((xs.toList.map Expr.fvarId!).zip bindings)
        e.getAppArgs[2]!
      return (tag, term.code)
  let arms ← [(``Except.ok, "Ok(ans)"),
      (``PhillyEvalError.malformedTrace, "Err(LiaPhillyRqcError::MalformedTrace)"),
      (``PhillyEvalError.invalidPlan, "Err(LiaPhillyRqcError::InvalidPlan)"),
      (``PhillyEvalError.missingTimepoint, "Err(LiaPhillyRqcError::TimesNotInDataDomain)"),
      (``PhillyEvalError.malformedEnv, "Err(LiaPhillyRqcError::MalformedEnv)"),
      (``PhillyEvalError.other, "Err(_)")].mapM fun (tag, pattern) => do
    let some code := bodies.lookup tag | throwError "missing Philly result case: {tag}"
    let rhs := if tag == ``Except.ok then code.replace " && ans ==" "\n                    && ans ==" else code
    return "            " ++ pattern ++ " => " ++ rhs ++ ",\n"
  unless bodies.length == arms.length do throwError "duplicate Philly result equations"
  LeanVerus.emit "lia_rqc_philly" "" "try_eval_lia_philly_plan" "exec" decl.toString
    ("pub fn try_eval_lia_philly_plan(\n" ++
      "    plan: &LiaPhillyCollapsedPlan,\n    trace: &IntIndexedTrace,\n    anchor: usize,\n    env: &[ExactInt],\n" ++
      ") -> (res: Result<bool, LiaPhillyRqcError>)\n    ensures\n        ({\n" ++
      "            let trace_ok = int_trace_wf_spec(*trace) && (anchor as nat) < int_trace_len_spec(*trace);\n" ++
      "            let plan_ok = plan.wf();\n" ++
      "            let times_ok = !plan.requires_times_in_data_domain_spec()\n" ++
      "                || int_event_times_in_snapshot_spec(*trace);\n" ++
      "            let env_ok = env@.len() >= plan.min_env_len_spec() as nat;\n" ++
      "            match res {\n" ++ String.join (arms.map ("    " ++ ·)) ++ "            }\n        }),")

/-- Properties required of a successful executable collapse and compile.
The Lean theorems below supply the logical facts about Lean's own results.
The external Rust contracts still assume executable formula and plan refinement,
including binder substitution and period enumeration, and preservation of the
abstract evaluation across the Rust window adapter. Rust also supplies the machine
bounds, explicit modulus validity, environment sizing and error precedence. -/
inductive PhillySuccessFact where
  | noExZ | inputModuli | outputModuli | reducedEnv | linear | timepointGuard
  | planWf | separationMode | requiredTimes | originalEnv | nonnegativePast
  | nonnegativeFuture | bodyEnv | inputIntervals | guarded | sameHorizon
  | collapseSound | compileSound

def collapseSuccessFacts : List PhillySuccessFact :=
  [.noExZ, .inputModuli, .outputModuli, .reducedEnv, .linear, .timepointGuard, .collapseSound]

def compileSuccessFacts : List PhillySuccessFact :=
  [.planWf, .separationMode, .requiredTimes, .originalEnv, .nonnegativePast,
   .nonnegativeFuture, .bodyEnv, .linear, .timepointGuard, .inputIntervals,
   .inputModuli, .guarded, .sameHorizon, .compileSound]

inductive PhillyCompileGuard where
  | interval | modulus | finiteHorizon

def phillyCompileGuardOrder : List PhillyCompileGuard :=
  [.interval, .modulus, .finiteHorizon]

def phillyHorizonPairsValid (past future : Pair) : Prop :=
  rat_wf past ∧ rat_wf future ∧ rat_le rat_zero past ∧ rat_le rat_zero future

theorem phillyHorizonPairsValid_iff (past future : Pair) :
    phillyHorizonPairsValid past future ↔
      rat_wf past ∧ rat_wf future ∧ (0 : ℚ) ≤ value past ∧ (0 : ℚ) ≤ value future := by
  constructor
  · rintro ⟨hp, hf, h0, h1⟩
    exact ⟨hp, hf, by simpa [value_zero] using (rat_le_iff wf_zero hp).mp h0,
      by simpa [value_zero] using (rat_le_iff wf_zero hf).mp h1⟩
  · rintro ⟨hp, hf, h0, h1⟩
    exact ⟨hp, hf, (rat_le_iff wf_zero hp).mpr (by simpa [value_zero] using h0),
      (rat_le_iff wf_zero hf).mpr (by simpa [value_zero] using h1)⟩

theorem phillyCollapseLogicalContract {σ : RV.Vocabulary} {V : Type} (sepTp : Bool)
    (p : CRV.IntFormula σ V) (linear : p.LinearInExZ = true)
    (safeTp : sepTp = false → p.NoBoundExZTp = true) :
    (CRV.rqcCollapseLiaPhillyWith sepTp p).NoExZ = true ∧
      ∀ (t : CRV.IntIndexedTrace σ) (i : Fin t.len) (env : V → Int),
        (sepTp = true → CRV.IntTimesInDataDomain t) →
        ((CRV.rqcCollapseLiaPhillyWith sepTp p).sat t i env ↔ p.sat t i env) := by
  refine ⟨CRV.rqcCollapseLiaPhillyWith_noExZ sepTp p, ?_⟩
  intro t i env timepoints
  cases sepTp
  · exact CRV.rqcCollapseLiaPhilly_sound p (safeTp rfl) linear t i env
  · exact CRV.rqcCollapseLiaPhillyWith_sound_timesInAdom t (timepoints rfl) p linear i env

theorem phillyCompileLogicalContract {σ : RV.Vocabulary} {V : Type} (sepTp : Bool)
    (p : CRV.IntFormula σ V) (plan : CRV.LiaCTRAPlan σ V)
    (success : CRV.compileLiaPhillyRqcWith sepTp p = .ok plan) :
    (∃ q : CRV.LiaQueryPlan σ V, plan.body = .affine q ∧ q.NoProject = true) ∧
      (∀ (t : CRV.IntIndexedTrace σ) (i : Fin t.len) (env : V → Int),
        (sepTp = true → CRV.LiaEventTimesInSnapshot t) →
        (CRV.evalLiaPlan plan t i env = true ↔ p.sat t i env)) :=
  ⟨CRV.compileLiaPhillyRqcWith_noProject sepTp p plan success,
   fun t i env timepoints => CRV.compileLiaPhillyRqcWith_sound sepTp p plan success t timepoints i env⟩

theorem phillyCompileLogicalGuards {σ : RV.Vocabulary} {V : Type} (sepTp : Bool)
    (p : CRV.IntFormula σ V) (plan : CRV.LiaCTRAPlan σ V)
    (success : CRV.compileLiaPhillyRqcWith sepTp p = .ok plan) :
    p.wellFormedQ = true ∧ p.guardedAdomQ = true ∧
      (sepTp = false → p.NoBoundExZTp = true) ∧ p.LinearInExZ = true ∧
      p.horizon = (some plan.past, some plan.future) := by
  unfold CRV.compileLiaPhillyRqcWith at success
  split at success
  · contradiction
  · rename_i hw
    split at success
    · contradiction
    · rename_i hg
      split at success
      · contradiction
      · rename_i ht
        split at success
        · contradiction
        · rename_i hl
          split at success
          · rename_i dm dp hh
            split at success
            · split at success
              · cases success
                refine ⟨by simpa using hw, by simpa using hg, ?_, by simpa using hl, hh⟩
                intro hs
                simpa [hs] using ht
              · contradiction
            · contradiction
          · contradiction

private partial def collectClosedTags (elem : Name) (source : Expr) : MetaM (List Name) := do
  let value := source.consumeMData
  if value.isAppOfArity ``List.nil 1 then
    unless value.getAppArgs[0]!.isConstOf elem do throwError "unexpected Philly model element type"
    return []
  unless value.isAppOfArity ``List.cons 3 && value.getAppArgs[0]!.isConstOf elem do
    throwError "expected a closed Philly model list: {value}"
  let head := value.getAppArgs[1]!
  let .const ctor _ := head | throwError "expected a Philly contract constructor: {head}"
  let .ctorInfo info ← getConstInfo ctor | throwError "non-constructor contract member: {head}"
  unless info.induct == elem && info.numFields == 0 do
    throwError "unexpected Philly contract constructor: {ctor}"
  let tail ← collectClosedTags elem value.getAppArgs[2]!
  if tail.contains ctor then throwError "duplicate Philly contract constructor: {ctor}"
  return ctor :: tail

private def collectPhillySpec (decl elem : Name) : MetaM (List Name) := do
  let some e := (← getConstInfo decl).value? | throwError "expected Philly model definition {decl}"
  collectClosedTags elem e

private def renderPhillySemantics (left right timepoints : String) : String :=
  "(forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|\n" ++
  "                    int_trace_wf_spec(t)\n" ++
  "                        && (i as nat) < int_trace_len_spec(t)\n" ++
  "                        && env.len() >= int_formula_min_env_spec(*f)\n" ++
  "                        && (" ++ timepoints ++ ")\n" ++
  "                    ==> #[trigger] " ++ left ++ " == " ++ right ++ ")"

private def renderPhillySuccess (tag : Name) : MetaM String := do
  let mappings := [
    (``PhillySuccessFact.noExZ, "is_no_ex_z_spec(collapsed)"),
    (``PhillySuccessFact.inputModuli, "int_formula_moduli_valid_spec(*f)"),
    (``PhillySuccessFact.outputModuli, "int_formula_moduli_valid_spec(collapsed)"),
    (``PhillySuccessFact.reducedEnv, "int_formula_min_env_spec(collapsed) <= int_formula_min_env_spec(*f)"),
    (``PhillySuccessFact.linear, "is_linear_in_ex_z_spec(*f)"),
    (``PhillySuccessFact.timepointGuard, "(!sep_tp ==> has_no_bound_ex_z_tp_spec(*f))"),
    (``PhillySuccessFact.planWf, "plan.wf()"),
    (``PhillySuccessFact.separationMode, "plan.sep_tp_spec() == sep_tp"),
    (``PhillySuccessFact.requiredTimes, "plan.requires_times_in_data_domain_spec() == sep_tp"),
    (``PhillySuccessFact.originalEnv, "plan.min_env_len_spec() as nat == int_formula_min_env_spec(*f)"),
    (``PhillySuccessFact.nonnegativePast, "rat_le((0, 1), plan.past_spec().view_rat())"),
    (``PhillySuccessFact.nonnegativeFuture, "rat_le((0, 1), plan.future_spec().view_rat())"),
    (``PhillySuccessFact.bodyEnv, "lia_query_min_env_spec(plan.body_spec()) <= int_formula_min_env_spec(*f)"),
    (``PhillySuccessFact.inputIntervals, "int_formula_intervals_wf_spec(*f)"),
    (``PhillySuccessFact.guarded, "int_formula_guarded_adom_spec(*f)"),
    (``PhillySuccessFact.sameHorizon,
      "(match int_formula_horizon_spec(*f) {\n" ++
      "                    (Some(past), Some(future)) =>\n" ++
      "                        rat_eq(past, plan.past_spec().view_rat())\n" ++
      "                            && rat_eq(future, plan.future_spec().view_rat()),\n" ++
      "                    _ => false,\n                })"),
    (``PhillySuccessFact.collapseSound, renderPhillySemantics "eval_lia_spec(collapsed, t, i, env)"
      "eval_lia_spec(*f, t, i, env)" "sep_tp ==> int_times_in_data_domain_spec(t)"),
    (``PhillySuccessFact.compileSound, renderPhillySemantics "eval_lia_plan_spec(plan.plan_spec(), t, i, env)"
      "eval_lia_spec(*f, t, i, env)" "plan.requires_times_in_data_domain_spec() ==> int_event_times_in_snapshot_spec(t)")]
  let some result := mappings.lookup tag | throwError "unsupported Philly success fact {tag}"
  return result

private def emitPhillyCompileGuards : MetaM String := do
  let order ← collectPhillySpec ``phillyCompileGuardOrder ``PhillyCompileGuard
  let bounds ← withBody ``phillyHorizonPairsValid ["past", "future"] translate
  let boundsCode := bounds.code.replace " && rat_le" "\n                        && rat_le"
  let malformed := "res == Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval))"
  let invalid := "res == Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus))"
  let mut tail := "true"
  for guard in order.reverse do
    tail ← if guard == ``PhillyCompileGuard.interval then
      pure ("if !int_formula_intervals_wf_spec(*f) {\n            " ++ malformed ++ "\n        } else " ++ tail)
    else if guard == ``PhillyCompileGuard.modulus then
      pure ("if !int_formula_moduli_valid_spec(*f) {\n            " ++ invalid ++ "\n        } else " ++ tail)
    else if guard == ``PhillyCompileGuard.finiteHorizon then do
      unless tail == "true" do throwError "finite-horizon guard must be last"
      pure ("{\n            match int_formula_horizon_spec(*f) {\n" ++
        "                (Some(past), Some(future)) =>\n" ++
        "                    !(" ++ boundsCode ++ ")\n                    ==> " ++ malformed ++ ",\n" ++
        "                _ => true,\n            }\n        }")
    else throwError "unsupported Philly compile guard {guard}"
  return "        " ++ tail ++ ",\n"

inductive PhillyTransformError where
  | boundTimepoint
  | nonLinear
  | other

def phillyTransformErrorContract (sepTp safeTimepoint linear : Prop) :
    PhillyTransformError → Prop
  | .boundTimepoint => ¬sepTp ∧ ¬safeTimepoint
  | .nonLinear => ¬linear
  | .other => True

def phillyCollapseModulusContract (valid rejected : Prop) : Prop :=
  ¬valid → rejected

private def lowerPhillyTransformTerm : Extension := fun _ _ e => do
  if e.isConstOf ``True then return some ⟨"true", 100⟩
  return none

private def emitPhillyTransformErrors : MetaM String := do
  let decl := ``phillyTransformErrorContract
  let values := ["sep_tp", "has_no_bound_ex_z_tp_spec(*f)", "is_linear_in_ex_z_spec(*f)"]
  let some eqs ← getEqnsFor? decl | throwError "expected Philly transformation error equations"
  let bodies ← eqs.toList.mapM fun name => do
    forallTelescope (← getConstInfo name).type fun xs e => do
      unless xs.size == 3 && e.isAppOfArity ``Eq 3 do
        throwError "expected a Philly transformation error equation: {e}"
      let lhs := e.getAppArgs[1]!
      unless lhs.isAppOfArity decl 4 && lhs.getAppArgs.extract 0 3 == xs do
        throwError "unexpected Philly transformation error arguments: {e}"
      for x in xs do requireType x (mkSort .zero)
      let .const tag _ := lhs.getAppArgs[3]! | throwError "expected an explicit Philly error"
      let scope := (xs.toList.map Expr.fvarId!).zip values
      let code ← translateWith lowerPhillyTransformTerm scope e.getAppArgs[2]!
      return (tag, code.code)
  let arms ← [(``PhillyTransformError.boundTimepoint,
        "Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain) =>\n                "),
      (``PhillyTransformError.nonLinear, "Err(LiaPhillyRqcError::NonLinearExZTarget) => "),
      (``PhillyTransformError.other, "Err(_) => ")].mapM fun (tag, pattern) => do
    let some code := bodies.lookup tag | throwError "missing Philly transformation error case {tag}"
    return "            " ++ pattern ++ code ++ ",\n"
  unless bodies.length == arms.length do throwError "duplicate Philly transformation error cases"
  return String.join arms

private def emitPhillyCollapseGuard : MetaM String := do
  withBody ``phillyCollapseModulusContract
    ["int_formula_moduli_valid_spec(*f)", "res == Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus))"]
    fun scope e => do
      let .forallE _ bad result _ := e | throwError "expected a modulus error implication: {e}"
      if result.hasLooseBVars then throwError "dependent modulus error implication: {e}"
      requireType bad (mkSort .zero)
      requireType result (mkSort .zero)
      let guard ← translate scope bad
      let error ← translate scope result
      return "        " ++ guard.code ++ " ==>\n            " ++ error.code ++ ",\n"

private def emitPhillyResult (name resultTy resultVar : String) (decl spec : Name)
    (guard : String) : MetaM Unit := do
  let tags ← collectPhillySpec spec ``PhillySuccessFact
  let facts ← tags.mapM renderPhillySuccess
  unless !facts.isEmpty do throwError "empty Philly success contract"
  let errors ← emitPhillyTransformErrors
  LeanVerus.emit "lia_rqc_philly" "" name "exec" decl.toString
    ("pub fn " ++ name ++ "(\n    sep_tp: bool,\n    f: &IntFormula,\n" ++
      ") -> (res: Result<" ++ resultTy ++ ", LiaPhillyRqcError>)\n    ensures\n" ++ guard ++
      "        match res {\n            Ok(" ++ resultVar ++ ") => " ++
        String.intercalate "\n                && " facts ++ ",\n" ++
      errors ++ "        },")

private def emitPhillyExternal : MetaM Unit := do
  emitPhillyResult "rqc_collapse_lia_philly" "IntFormula" "collapsed"
    ``CRV.rqcCollapseLiaPhillyWith ``collapseSuccessFacts
    (← emitPhillyCollapseGuard)
  emitPhillyResult "compile_lia_philly_rqc" "LiaPhillyCollapsedPlan" "plan"
    ``CRV.compileLiaPhillyRqcWith ``compileSuccessFacts (← emitPhillyCompileGuards)

-- A projected branch may not merge a preserving constructor with a rejecting
-- constructor, even when both equations type-check independently.
run_meta do
  let conflicting := fun ctor => if ctor == ``CRV.IntFormula.exZ then [⟨"Rel", []⟩] else formulaLayout ctor
  let rejected ← try
    emitRecursive ``CRV.IntFormula.NoExZ ``CRV.IntFormula "no_ex_z_view" "f"
      "IntFormulaBinderView" false conflicting
    pure false
  catch err =>
    unless (← err.toMessageData.toString).startsWith "different Lean equations merge" do throw err
    pure true
  unless rejected do throwError "expected conflicting LIA constructor projection to be rejected"

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``maskLookup_index, ``maskLookup_lift, ``maskLookup_empty, ``option_presence_bind,
      ``phillyEvalResult_lean_ok, ``phillyHorizonPairsValid_iff, ``phillyCollapseLogicalContract,
      ``phillyCompileLogicalContract, ``phillyCompileLogicalGuards] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitRecursive ``CRV.IntFormula.NoExZ ``CRV.IntFormula "no_ex_z_view" "f" "IntFormulaBinderView" false formulaLayout
  wrapper ``CRV.IntFormula.NoExZ "is_no_ex_z_spec" "no_ex_z_view" false
  LeanVerus.emit "lia_rqc_philly" "" "is_no_ex_z" "exec" (``CRV.IntFormula.NoExZ).toString
    "pub fn is_no_ex_z(f: &IntFormula) -> (res: bool)\n    ensures\n        res == is_no_ex_z_spec(*f),"
  emitMask
  emitRecursive ``CRV.IntPoly.NoVarIn ``CRV.IntPoly "int_poly_no_var_in" "p" "IntPolyLinearityView" true polyLayout
  emitRecursive ``CRV.intPolyConstant ``CRV.IntPoly "int_poly_is_constant" "p" "IntPolyLinearityView" false polyLayout true
  emitRecursive ``CRV.IntPoly.LinearIn ``CRV.IntPoly "int_poly_linear_in" "p" "IntPolyLinearityView" true polyLayout
  emitRecursive ``CRV.IntFormula.LinearInExZAux ``CRV.IntFormula "linear_in_ex_z_view" "f" "IntFormulaBinderView" true formulaLayout
  wrapper ``CRV.IntFormula.LinearInExZ "is_linear_in_ex_z_spec" "linear_in_ex_z_view" true
  LeanVerus.emit "lia_rqc_philly" "" "is_linear_in_ex_z" "exec" (``CRV.IntFormula.LinearInExZ).toString
    "pub fn is_linear_in_ex_z(f: &IntFormula) -> (res: bool)\n    ensures\n        res == is_linear_in_ex_z_spec(*f),"
  emitRecursive ``CRV.IntFormula.NoBoundExZTpAux ``CRV.IntFormula "no_bound_ex_z_tp_view" "f" "IntFormulaBinderView" true formulaLayout
  wrapper ``CRV.IntFormula.NoBoundExZTp "has_no_bound_ex_z_tp_spec" "no_bound_ex_z_tp_view" true
  LeanVerus.emit "lia_rqc_philly" "" "has_no_bound_ex_z_tp" "exec" (``CRV.IntFormula.NoBoundExZTp).toString
    "pub fn has_no_bound_ex_z_tp(f: &IntFormula) -> (res: bool)\n    ensures\n        res == has_no_bound_ex_z_tp_spec(*f),"
  emitRecursive ``CRV.LiaQueryPlan.NoProject ``CRV.LiaQueryPlan "lia_query_project_free" "q" "LiaQueryProjectView" false queryLayout
  emitProjectWrapper
  emitPhillyEval
  emitPhillyExternal

end LeanVerus.LiaStructure
