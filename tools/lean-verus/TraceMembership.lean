import Emit
import TraceMembershipModel

open Lean Meta LeanVerus.Numeric

namespace LeanVerus.Trace

private structure Layout where
  moduleName : String
  traceType : String
  rational : Bool
  snapshotContains : String
  domainContains : String
  eventTimes : String
  domainTimes : String
  impliesLemma : String
  sliceLemma : String
  domainBinder : String

private def lra : Layout :=
  ⟨"lra_rqc_philly", "IndexedTrace", true, "snapshot_contains_rat", "trace_active_domain_contains",
   "lra_event_times_in_snapshot_spec", "lra_times_in_data_domain_spec",
   "lemma_event_times_in_snapshot_implies_times_in_data_domain",
   "lemma_event_times_in_snapshot_slice", "trace"⟩

private def lia : Layout :=
  ⟨"lia_rqc_philly", "IntIndexedTrace", false, "int_snapshot_contains_spec",
   "int_trace_active_domain_contains_spec", "int_event_times_in_snapshot_spec",
   "int_times_in_data_domain_spec", "lemma_int_event_times_in_snapshot_implies_times_in_data_domain",
   "lemma_int_event_times_in_snapshot_slice", "t"⟩

private structure Env where
  layout : Layout := lra
  vars : List (FVarId × String) := []
  contains : Option FVarId := none
  encode : Option FVarId := none
  trigger : Bool := true
  signed : Bool := false

private def fvar (x : Expr) : MetaM FVarId :=
  if let .fvar id := x then pure id else throwError "expected local binder: {x}"

private def Env.bind (env : Env) (x : Expr) (value : String) : MetaM Env :=
  return { env with vars := (← fvar x, value) :: env.vars }

private def withBindings (env : Env) (xs : Array Expr) (items : List (Nat × String)) : MetaM Env :=
  items.foldlM (fun env (i, code) => env.bind xs[i]! code) env

private def withDefinition (name : Name) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let some v := (← getConstInfo name).value? | throwError "not a definition: {name}"
  lambdaTelescope v k

private def Layout.len (layout : Layout) (receiver : String) : String :=
  if layout.rational then receiver ++ ".ts_spec().len()" else "int_trace_len_spec(" ++ receiver ++ ")"

private def Layout.call (name : String) (values : List String) : String :=
  name ++ "(" ++ String.intercalate ", " values ++ ")"

private partial def conjuncts (expr : Expr) : List Expr :=
  if expr.isAppOfArity ``And 2 then
    let args := expr.getAppArgs
    conjuncts args[0]! ++ conjuncts args[1]!
  else [expr]

private def indent (width : Nat) (text : String) : String :=
  let pad := String.ofList (List.replicate width ' ')
  String.intercalate "\n" (text.splitOn "\n" |>.map (pad ++ ·))

private def indexOperand (render : Expr → MetaM String) (term : Expr) : MetaM String := do
  let code ← render term
  return if term.isAppOfArity ``HAdd.hAdd 6 || term.isAppOfArity ``HSub.hSub 6 then
    "(" ++ code ++ ")" else code

private partial def lower (env : Env) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if let .fvar id := e then
    let some text := env.vars.lookup id | throwError "unbound: {e}"
    return text
  if let .forallE name ty body binder := e then
    if ty.isAppOfArity ``Fin 1 then
      let length ← lower env ty.getAppArgs[0]!
      return ← withLocalDecl name binder ty fun x => do
        let body ← lower (← env.bind x "i") (body.instantiate1 x)
        return "forall|i: int| 0 <= i < " ++ length ++ "\n    ==> " ++ body
    if !body.hasLooseBVars && (← isProp ty) then
      let conditions ← (conjuncts body).mapM (lower env)
      return (← lower env ty) ++ " ==> (" ++ String.intercalate " && " conditions ++ ")"
    throwError "unsupported quantified body: {e}"
  let args := e.getAppArgs
  let trigger := if env.trigger then "#[trigger] " else ""
  if let .fvar id := e.getAppFn then
    if env.contains == some id && args.size == 2 then
      let values ← args.toList.mapM (lower env)
      return trigger ++ Layout.call env.layout.snapshotContains values
    if env.encode == some id && args.size == 1 then
      let code ← lower env args[0]!
      return if env.layout.rational then "(" ++ code ++ ", 1)" else code
    throwError "unsupported callback: {e}"
  let some f := e.getAppFn.constName? | throwError "unsupported membership expression: {e}"
  if e.isAppOfArity ``Storage.len 2 then
    return env.layout.len (← lower env args[1]!)
  if e.isAppOfArity ``Storage.snapshots 2 then
    return (← lower env args[1]!) ++ ".snapshots_spec()"
  if e.isAppOfArity ``Storage.baseIdx 2 then
    return (← lower env args[1]!) ++ ".base_idx_spec()" ++ (if env.signed then " as int" else "")
  if e.isAppOfArity ``Storage.globalIdx 3 then
    return ← lower { env with signed := true } (← unfoldDefinition e)
  if e.isAppOfArity ``Fin.val 2 then
    return ← lower env args[1]!
  if e.isAppOfArity ``List.length 2 then
    return (← lower env args[1]!) ++ ".len()"
  if e.isAppOfArity ``List.get 3 then
    return (← lower env args[1]!) ++ "[" ++ (← lower env args[2]!) ++ "]"
  if e.isAppOfArity ``Storage.containsAt 6 && args[3]!.fvarId? == env.contains && env.contains.isSome then
    let value ← lower env args[5]!
    let snapshot := (← lower env args[2]!) ++ "[" ++ (← lower env args[4]!) ++ "]"
    return trigger ++ Layout.call env.layout.snapshotContains [snapshot, value]
  if e.isAppOfArity ``Exists 2 then
    let domain := args[0]!
    unless domain.isAppOfArity ``Fin 1 do throwError "expected bounded existence: {e}"
    let bound ← lower env domain.getAppArgs[0]!
    let predicate ← lambdaTelescope args[1]! fun xs body => do
      unless xs.size == 1 do throwError "unexpected existential binder: {e}"
      lower (← env.bind xs[0]! "j") body
    return "exists|j: int| 0 <= j < " ++ bound ++ "\n    && " ++ predicate
  if e.isAppOfArity ``Storage.containsAny 5 && args[3]!.fvarId? == env.contains && env.contains.isSome then
    return trigger ++ Layout.call env.layout.domainContains [← lower env args[2]!, ← lower env args[4]!]
  if [``Storage.eventTimes, ``Storage.timesInDataDomain].contains f && args.size == 5 &&
      args[3]!.fvarId? == env.contains && env.contains.isSome &&
      args[4]!.fvarId? == env.encode && env.encode.isSome then
    let name := if f == ``Storage.eventTimes then env.layout.eventTimes else env.layout.domainTimes
    return Layout.call name [← lower env args[2]!]
  if e.isAppOfArity ``Storage.subrange 4 then
    return (← lower env args[1]!) ++ ".subrange(" ++ (← lower env args[2]!) ++ ", " ++
      (← lower env args[3]!) ++ ")"
  if e.isAppOfArity ``Eq 3 && (args[0]!.isConstOf ``Nat || args[0]!.isAppOfArity ``List 1) then
    let symbol := if args[2]!.isAppOfArity ``Storage.subrange 4 then " =~= " else " == "
    return (← lower env args[1]!) ++ symbol ++ (← lower env args[2]!)
  if e.isAppOfArity ``LE.le 4 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``instLENat then
    return (← lower env args[2]!) ++ " <= " ++ (← lower env args[3]!)
  if (f == ``HAdd.hAdd || f == ``HSub.hSub) && args.size == 6 &&
      (args.extract 0 3).all (·.isConstOf ``Nat) then
    let (a, inst, op) := if f == ``HAdd.hAdd then (``instHAdd, ``instAddNat, " + ")
                         else (``instHSub, ``instSubNat, " - ")
    let expected := mkApp2 (mkConst a [.zero]) (mkConst ``Nat) (mkConst inst)
    unless ← isDefEq args[3]! expected do throwError "unexpected Nat arithmetic instance: {e}"
    return (← indexOperand (lower env) args[4]!) ++ op ++ (← indexOperand (lower env) args[5]!)
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Nat then
    let some n := args[1]!.rawNatLit? | throwError "expected Nat literal: {e}"
    unless ← isDefEq args[2]! (mkApp (mkConst ``instOfNatNat) args[1]!) do
      throwError "unexpected Nat literal instance: {e}"
    return toString n
  if e.isConstOf ``rat_zero then return "rat_zero()"
  if let some arity := [(``rat_wf, 1), (``rat_eq, 2), (``rat_le, 2), (``rat_lt, 2),
                        (``rat_add, 2), (``rat_sub, 2)].lookup f then
    unless args.size == arity do throwError "unexpected rational operator arity: {e}"
    return Layout.call f.getString! (← args.toList.mapM (lower env))
  throwError "unsupported membership expression: {e}"

private def lowerDefinition (layout : Layout) (name : Name) (receiver : String) (k : List String → IO Unit) : MetaM Unit := do
  withDefinition name fun xs body => do
    unless xs.size == 5 do throwError "unexpected snapshot membership model"
    let env ← withBindings { layout := layout } xs [(2, receiver)]
    let env := { env with contains := some (← fvar xs[3]!), encode := some (← fvar xs[4]!) }
    k (← (conjuncts body).mapM (lower env))

private def emitContainsAny : MetaM Unit := do
  withDefinition ``Storage.containsAny fun xs body => do
    unless xs.size == 5 do throwError "unexpected data domain model"
    let env ← withBindings { layout := lia } xs [(2, "t"), (4, "value")]
    let code ← lower { env with contains := some (← fvar xs[3]!) } body
    LeanVerus.emit lia.moduleName "" lia.domainContains "spec" (``Storage.containsAny).toString
      ("pub open spec fn " ++ lia.domainContains ++ "(t: IntIndexedTrace, value: int) -> bool {\n" ++
        indent 4 code ++ "\n}")

private def emitPredicates (layout : Layout) : MetaM Unit := do
  lowerDefinition layout ``Storage.eventTimes "trace" fun clauses =>
    LeanVerus.emit layout.moduleName "" layout.eventTimes "spec" (``Storage.eventTimes).toString
      ("pub open spec fn " ++ layout.eventTimes ++ "(trace: " ++ layout.traceType ++ ") -> bool {\n" ++
        String.intercalate "\n" (clauses.map (fun x => "    &&& " ++ x.replace "\n" "\n    ")) ++ "\n}")
  lowerDefinition layout ``Storage.timesInDataDomain layout.domainBinder fun clauses =>
    LeanVerus.emit layout.moduleName "" layout.domainTimes "spec" (``Storage.timesInDataDomain).toString
      ("pub open spec fn " ++ layout.domainTimes ++ "(" ++ layout.domainBinder ++ ": " ++ layout.traceType ++
        ") -> bool {\n" ++ indent 4 (String.intercalate "\n    && " clauses) ++ "\n}")

private def emitProof (mod name : String) (source : Name) (sig : String) (pre post : List String) : IO Unit := do
  let formatClauses (xs : List String) := String.intercalate "\n" (xs.map (fun x => "        " ++ x ++ ","))
  LeanVerus.emit mod "" name "proof" source.toString
    (sig ++ "\n    requires\n" ++ formatClauses pre ++ "\n    ensures\n" ++ formatClauses post)

private def emitMembershipProofs (layout : Layout) : MetaM Unit := do
  let context := { layout := layout, trigger := false : Env }
  let source := ``Storage.eventTimes_implies
  forallTelescope (← getConstInfo source).type fun xs body => do
    unless xs.size == 6 do throwError "unexpected snapshot implication theorem"
    let env ← withBindings context xs [(2, "trace")]
    let env := { env with contains := some (← fvar xs[3]!), encode := some (← fvar xs[4]!) }
    let sig := "pub proof fn " ++ layout.impliesLemma ++ "(trace: " ++ layout.traceType ++ ")"
    emitProof layout.moduleName layout.impliesLemma source sig
      [← lower env (← inferType xs[5]!)] [← lower env body]
  let source := if layout.rational then ``Storage.eventTimes_slice_and_domain else ``Storage.eventTimes_slice
  forallTelescope (← getConstInfo source).type fun xs body => do
    unless xs.size == 15 do throwError "unexpected snapshot slicing theorem"
    let env ← withBindings { context with signed := true } xs [(2, "trace"), (3, "slice"), (6, "lo"), (7, "hi_excl")]
    let env := { env with contains := some (← fvar xs[4]!), encode := some (← fvar xs[5]!) }
    let conditions ← (xs.extract 8 xs.size).toList.mapM (fun x => do lower env (← inferType x))
    let post ← (conjuncts body).mapM (lower env)
    let sig := "pub proof fn " ++ layout.sliceLemma ++ "(\n" ++
      "    trace: " ++ layout.traceType ++ ", slice: " ++ layout.traceType ++ ", lo: int, hi_excl: int,\n)"
    emitProof layout.moduleName layout.sliceLemma source sig conditions post

private def emitRationalBounds : MetaM Unit := do
  for source in [``lemma_rat_sub_window_bounds, ``lemma_rat_add_window_bounds] do
    forallTelescope (← getConstInfo source).type fun xs body => do
      unless xs.size == 10 do throwError "unexpected rational window theorem"
      let mut env : Env := {}
      let mut args := []
      for x in xs.extract 0 4 do
        unless (← inferType x).isConstOf ``Pair do throwError "expected rational pair argument: {x}"
        let arg := (← x.fvarId!.getDecl).userName.toString
        args := args ++ ["    " ++ arg ++ ": (int, int),"]
        env ← env.bind x arg
      let pre ← (xs.extract 4 xs.size).toList.mapM (fun x => do lower env (← inferType x))
      let post ← (conjuncts body).mapM (lower env)
      let name := source.getString!
      let sig := "pub proof fn " ++ name ++ "(\n" ++ String.intercalate "\n" args ++ "\n)"
      emitProof "trace" name source sig pre post

run_meta do
  emitContainsAny
  for layout in [lra, lia] do
    emitPredicates layout
    emitMembershipProofs layout
  emitRationalBounds

end LeanVerus.Trace
