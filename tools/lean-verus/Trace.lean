import Emit
import TraceModel

open Lean Meta LeanVerus.Numeric

namespace LeanVerus.Trace

/-- Rust layout choices are explicit and shared by both trace interfaces. -/
private inductive Projection where
  | times
  | snapshots
  | base
  deriving DecidableEq

private def Projection.leanName : Projection → Name
  | .times => ``Storage.times
  | .snapshots => ``Storage.snapshots
  | .base => ``Storage.baseIdx

private def Projection.rustField : Projection → String
  | .times => "ts"
  | .snapshots => "snapshots"
  | .base => "base_idx"

private def Projection.hasSeq (f : Projection) : Bool := f != .base

private structure Layout where
  moduleName : String
  owner : String
  snapshot : String
  needsSnapshotWf : Bool

private def Layout.wfName (layout : Layout) : Name :=
  if layout.needsSnapshotWf then ``Storage.wfRat else ``Storage.wfInt

private def layouts : List Layout :=
  [⟨"trace", "IndexedTrace", "Snapshot", true⟩,
   ⟨"lia_compiler", "IntIndexedTrace", "IntSnapshot", false⟩]

private structure Env where
  bindings : List (FVarId × String) := []
  snapshotWf : Option FVarId := none
  rawProjection : Bool := false

private def Env.add (env : Env) (x : Expr) (value : String) : MetaM Env :=
  if let .fvar id := x then
    pure { env with bindings := (id, value) :: env.bindings }
  else
    throwError "expected local binder, received {x}"

private def indent (text : String) : String :=
  String.intercalate "\n" (text.splitOn "\n" |>.map ("    " ++ ·))

private def call (name receiver : String) (args : List String := []) : String :=
  receiver ++ "." ++ name ++ "(" ++ String.intercalate ", " args ++ ")"

/-- Translate the first-order fragment used by the trace representation.
Storage projections, instance dictionaries and bound predicates are resolved
before any Rust is rendered. The additional `allAt` and `allIncreasingPairs`
rules are justified by the corresponding definitional lemmas in TraceModel. -/
private partial def lower (env : Env) (e : Expr) : MetaM String := do
  let e := e.consumeMData
  if let .fvar id := e then
    let some text := env.bindings.lookup id | throwError "unbound: {e}"
    return text
  let some f := e.getAppFn.constName? | throwError "unsupported trace expression: {e}"
  let args := e.getAppArgs
  if let some field := ([.times, .snapshots, .base] : List Projection).find? (·.leanName == f) then
    unless args.size == 2 do throwError "projection arity: {e}"
    let receiver ← lower env args[1]!
    if env.rawProjection then
      return receiver ++ "." ++ field.rustField ++ (if field.hasSeq then "@" else "")
    return call (field.rustField ++ "_spec") receiver
  if [``Storage.bounded, ``Storage.len].contains f then
    return ← lower env (← unfoldDefinition e)
  if e.isAppOfArity ``List.length 2 then
    return call "len" (← lower env args[1]!)
  if e.isAppOfArity ``And 2 then
    return (← lower env args[0]!) ++ "\n    && " ++ (← lower env args[1]!)
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Nat then
    let some n := args[1]!.rawNatLit? | throwError "expected literal: {e}"
    let expected := mkApp (mkConst ``instOfNatNat) args[1]!
    unless ← isDefEq args[2]! expected do throwError "unexpected Nat literal instance: {e}"
    return toString n
  if [``LT.lt, ``LE.le, ``Eq].contains f && args[0]!.isConstOf ``Nat then
    let (a, b, op) ←
      if f == ``Eq && args.size == 3 then pure (args[1]!, args[2]!, " == ")
      else if f == ``LT.lt && args.size == 4 && args[1]!.isConstOf ``instLTNat then
        pure (args[2]!, args[3]!, " < ")
      else if f == ``LE.le && args.size == 4 && args[1]!.isConstOf ``instLENat then
        pure (args[2]!, args[3]!, " <= ")
      else throwError "unexpected Nat comparison instance: {e}"
    return (← lower env a) ++ op ++ (← lower env b)
  if e.isAppOfArity ``HAdd.hAdd 6 && (args.extract 0 3).all (·.isConstOf ``Nat) then
    let expected := mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat)
    unless ← isDefEq args[3]! expected do throwError "unexpected Nat addition instance: {e}"
    return (← lower env args[4]!) ++ " + " ++ (← lower env args[5]!)
  if e.isAppOfArity ``monotoneTimes 1 then
    return "monotone_times_spec(" ++ (← lower env args[0]!) ++ ")"
  if e.isAppOfArity ``allSnapshotValuesWf 3 && args[1]!.fvarId? == env.snapshotWf &&
      env.snapshotWf.isSome then
    return "all_snapshot_values_wf(" ++ (← lower env args[2]!) ++ ")"
  if e.isAppOfArity ``allAt 3 then
    let xs ← lower env args[1]!
    let start name := "forall|" ++ name ++ ": int| 0 <= " ++ name ++ " < " ++ xs ++ ".len() ==> "
    if args[0]!.isConstOf ``Pair && args[2]!.isConstOf ``rat_wf then
      return "(" ++ start "i" ++ "(#[trigger] " ++ xs ++ "[i]).wf())"
    if env.snapshotWf.isSome && args[2]!.fvarId? == env.snapshotWf then
      return start "k" ++ "#[trigger] snapshot_wf_spec(" ++ xs ++ "[k])"
    throwError "unsupported element predicate: {e}"
  if e.isAppOfArity ``allIncreasingPairs 3 && args[0]!.isConstOf ``Pair then
    let relation ← if args[2]!.isConstOf ``rat_le then pure "rat_le"
                   else if args[2]!.isConstOf ``rat_lt then pure "rat_lt"
                   else throwError "unsupported pair predicate: {e}"
    let xs ← lower env args[1]!
    let element i := "(#[trigger] " ++ xs ++ "[" ++ i ++ "]).view_rat()"
    return "(forall|i: int, j: int|\n    0 <= i < j < " ++ xs ++ ".len() ==> " ++
      relation ++ "(" ++ element "i" ++ ", " ++ element "j" ++ "))"
  throwError "unsupported trace expression: {e}"

private def withBody (name : Name) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let some v := (← getConstInfo name).value? | throwError "not a definition: {name}"
  lambdaTelescope v k

private def bindWf (xs : Array Expr) (needsSnapshotWf : Bool) : MetaM Env := do
  unless xs.size == (if needsSnapshotWf then 4 else 3) do
    throwError "unexpected trace wf signature"
  let env ← Env.add {} xs[1]! "self"
  let env ← env.add xs[2]! "usize::MAX"
  return { env with snapshotWf := if needsSnapshotWf then xs[3]!.fvarId? else none }

private def spec (sig body : String) : String := sig ++ " {\n" ++ indent body ++ "\n}"
private def ensure (sig post : String) : String :=
  sig ++ "\n    ensures\n        " ++ post ++ ","
private def requireEnsure (sig : String) (pre : List String) (post : String) : String :=
  ensure (sig ++ "\n    requires\n" ++ String.intercalate "\n" (pre.map ("        " ++ · ++ ","))) post

private def emitSpec (layout : Layout) (name : String) (source : Name) (sig body : String) : IO Unit :=
  LeanVerus.emit layout.moduleName layout.owner name "spec" source.toString (spec sig body)

private def emitExec (layout : Layout) (name : String) (source : Name) (text : String) : IO Unit :=
  LeanVerus.emit layout.moduleName layout.owner name "exec" source.toString text

private def emitProjections (layout : Layout) : MetaM Unit := do
  for f in [Projection.times, .snapshots, .base] do
    let type := if f == .times then "ExactRat" else if f == .snapshots then layout.snapshot else "usize"
    let execType := if f.hasSeq then "&[" ++ type ++ "]" else type
    let specType := if f.hasSeq then "Seq<" ++ type ++ ">" else type
    withLocalDeclD `Snapshot (mkSort 1) fun s =>
      withLocalDeclD `trace (mkApp (mkConst ``Storage) s) fun t => do
        let env ← Env.add { rawProjection := true } t "self"
        let body ← lower env (mkApp2 (mkConst f.leanName) s t)
        let name := f.rustField ++ "_spec"
        let sig := "pub closed spec fn " ++ name ++ "(&self) -> " ++ specType
        -- Both columns use the same validated backing interval. A malformed
        -- or absent interval denotes the original columns in their entirety.
        let projection := if f.hasSeq then
            "match self.range {\n" ++
            "    Some((lo, hi)) if lo <= hi && hi <= self.ts@.len() && hi <= self.snapshots@.len() =>\n" ++
            "        " ++ body ++ ".subrange(lo as int, hi as int),\n" ++
            "    _ => " ++ body ++ ",\n}"
          else body
        emitSpec layout name f.leanName sig projection
        let execSig := "pub fn " ++ f.rustField ++ "(&self) -> (res: " ++ execType ++ ")"
        let res := if f.hasSeq then "res@" else "res"
        emitExec layout f.rustField f.leanName (ensure execSig (res ++ " == " ++ call name "self"))

private def emitWf (layout : Layout) : MetaM Unit := do
  let source := layout.wfName
  withBody source fun xs body => do
    let env ← bindWf xs layout.needsSnapshotWf
    let clauses ← if layout.needsSnapshotWf then do
      unless body.isAppOfArity ``And 2 do throwError "unexpected rational trace wf: {body}"
      let args := body.getAppArgs
      unless args[0]!.isAppOfArity ``Storage.wfInt 3 do
        throwError "expected shared frame well-formedness: {body}"
      pure ((← lower env (← unfoldDefinition args[0]!)) ++ "\n    && " ++ (← lower env args[1]!))
    else lower env body
    emitSpec layout "wf_spec" source "pub open spec fn wf_spec(&self) -> bool" clauses
    emitSpec layout "wf" source "pub open spec fn wf(&self) -> bool" (call "wf_spec" "self")
    emitExec layout "is_wf" source (ensure "pub fn is_wf(&self) -> (b: bool)" ("b == " ++ call "wf" "self"))

private def emitGlobalIdx (layout : Layout) : MetaM Unit := do
  let post ← withBody ``Storage.globalIdx fun xs body => do
    unless xs.size == 3 do throwError "unexpected index model"
    let env ← Env.add {} xs[1]! "self"
    lower (← env.add xs[2]! "local_idx") body
  let pre ← withBody ``Storage.validGlobalIdx fun xs body => do
    unless xs.size == 4 && body.isAppOfArity ``And 2 do throwError "unexpected index precondition model"
    let env ← Env.add {} xs[1]! "self"
    let env ← env.add xs[2]! "local_idx"
    let env ← env.add xs[3]! "usize::MAX"
    body.getAppArgs.toList.mapM (lower env)
  emitExec layout "global_idx" ``Storage.globalIdx
    (requireEnsure "pub fn global_idx(&self, local_idx: usize) -> (res: usize)" pre ("res == " ++ post))

private def emitSharedTimes : MetaM Unit := do
  for (source, name) in [(``monotoneTimes, "monotone_times_spec"), (``strictMonoTimes, "strict_mono_times_spec")] do
    withBody source fun xs body => do
      unless xs.size == 1 do throwError "unexpected clock predicate model"
      let clauses ← lower (← Env.add {} xs[0]! "ts") body
      LeanVerus.emit "trace" "" name "spec" source.toString
        (spec ("pub open spec fn " ++ name ++ "(ts: Seq<ExactRat>) -> bool") clauses)
  withBody ``allSnapshotValuesWf fun xs body => do
    unless xs.size == 3 do throwError "unexpected snapshot validation model"
    let env ← Env.add { snapshotWf := xs[1]!.fvarId? } xs[2]! "snaps"
    LeanVerus.emit "trace" "" "all_snapshot_values_wf" "spec" (``allSnapshotValuesWf).toString
      (spec "pub open spec fn all_snapshot_values_wf(snaps: Seq<Snapshot>) -> bool" (← lower env body))

private def emitAdditionalApis (layout : Layout) : MetaM Unit := do
  if layout.needsSnapshotWf then
    emitExec layout "is_strict_mono" ``strictMonoTimes
      (requireEnsure "pub fn is_strict_mono(&self) -> (b: bool)"
        [call "wf_spec" "self"] ("b == strict_mono_times_spec(" ++ call "ts_spec" "self" ++ ")"))
  else
    let body ← withBody ``Storage.len fun xs body => do
      unless xs.size == 2 do throwError "unexpected length model"
      lower (← Env.add {} xs[1]! "self") body
    emitExec layout "len" ``Storage.len (ensure "pub fn len(&self) -> (res: usize)" ("res == " ++ body))
    let body ← withBody ``Storage.len fun xs body => do
      lower (← Env.add {} xs[1]! "trace") body
    LeanVerus.emit layout.moduleName "" "int_trace_len_spec" "spec" (``Storage.len).toString
      (spec "pub open spec fn int_trace_len_spec(trace: IntIndexedTrace) -> nat" body)
    LeanVerus.emit layout.moduleName "" "int_trace_wf_spec" "spec" (``Storage.wfInt).toString
      (spec "pub open spec fn int_trace_wf_spec(trace: IntIndexedTrace) -> bool" (call "wf_spec" "trace"))

run_meta do
  emitSharedTimes
  for layout in layouts do
    emitProjections layout
    emitWf layout
    emitGlobalIdx layout
    emitAdditionalApis layout

end LeanVerus.Trace
