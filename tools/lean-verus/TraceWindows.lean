import Emit
import TraceWindowsModel

open Lean Meta LeanVerus.Numeric

namespace LeanVerus.Trace

private structure Layout where
  moduleName : String
  owner : String
  snapshot : String
  deriving Inhabited

private def layouts : List Layout :=
  [⟨"trace", "IndexedTrace", "Snapshot"⟩,
   ⟨"lia_compiler", "IntIndexedTrace", "IntSnapshot"⟩]

private structure Env where
  bindings : List (FVarId × String) := []
  methods : List (FVarId × String) := []
  contains : Option FVarId := none
  triggerIndex : Option FVarId := none
  signed : Bool := false
  clockOnly : Bool := false

private def fvar (x : Expr) : MetaM FVarId :=
  if let .fvar id := x then pure id else throwError "expected local binder: {x}"

private def Env.bind (env : Env) (x : Expr) (value : String) : MetaM Env :=
  return { env with bindings := (← fvar x, value) :: env.bindings }

private def Env.bindMethod (env : Env) (x : Expr) (name : String) : MetaM Env :=
  return { env with methods := (← fvar x, name) :: env.methods }

private def indent (width : Nat) (text : String) : String :=
  let pad := String.ofList (List.replicate width ' ')
  String.intercalate "\n" (text.splitOn "\n" |>.map (pad ++ ·))

private def call (receiver name : String) : String := receiver ++ "." ++ name ++ "()"

private partial def conjuncts (expr : Expr) : List Expr :=
  if expr.isAppOfArity ``And 2 then
    let args := expr.getAppArgs
    conjuncts args[0]! ++ conjuncts args[1]!
  else [expr]

private def listBinders (xs : Array Expr) (bindings : List (Nat × String)) : MetaM Env :=
  bindings.foldlM (fun env (i, code) => env.bind xs[i]! code) ({} : Env)

private def withBody (name : Name) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let some v := (← getConstInfo name).value? | throwError "not a definition: {name}"
  lambdaTelescope v k

/-- The window lowers natural index arithmetic into signed Verus integers under
the emitted range conditions. Parenthesize nested arithmetic before rendering a
binary operation to preserve the grouping present in the Lean expression. -/
private def indexOperand (render : Expr → MetaM String) (term : Expr) : MetaM String := do
  let code ← render term
  if term.isAppOfArity ``HAdd.hAdd 6 then return "(" ++ code ++ ")"
  return code

private partial def lower (env : Env) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if let .fvar id := e then
    let some text := env.bindings.lookup id | throwError "unbound: {e}"
    return text
  let args := e.getAppArgs
  if let .fvar id := e.getAppFn then
    if let some name := env.methods.lookup id then
      unless args.size == 1 do throwError "unexpected method arity: {e}"
      return call (← lower env args[0]!) name
    if env.contains == some id && args.size == 2 then
      return "#[trigger] snapshot_contains_rat(" ++ (← lower env args[0]!) ++ ", " ++
        (← lower env args[1]!) ++ ")"
    throwError "unbound callback: {e}"
  let some f := e.getAppFn.constName? | throwError "unsupported trace expression: {e}"
  if let some spec := [(``Storage.times, "ts_spec"), (``Storage.snapshots, "snapshots_spec"),
                        (``Storage.baseIdx, "base_idx_spec")].lookup f then
    unless args.size == 2 do throwError "unexpected projection arity: {e}"
    if env.clockOnly then
      unless f == ``Storage.times do throwError "expected clock-only projection: {e}"
      return ← lower env args[1]!
    return call (← lower env args[1]!) spec
  if [``Storage.bounded, ``Storage.len, ``Storage.globalIdx, ``Storage.sliceTimes].contains f then
    return ← lower env (← unfoldDefinition e)
  if e.isAppOfArity ``List.length 2 then
    return call (← lower env args[1]!) "len" ++ (if env.signed then " as int" else "")
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let text ← lower env args[2]!
    return text ++ (if f == ``Prod.fst then ".0" else ".1")
  if e.isAppOfArity ``Storage.subrange 4 then
    return (← lower env args[1]!) ++ ".subrange(" ++ (← lower env args[2]!) ++ ", " ++
      (← lower env args[3]!) ++ ")"
  if e.isAppOfArity ``Storage.timeAt 3 then
    let source ← lower env args[1]!
    let seq := if env.clockOnly then source else call source "ts_spec"
    let idx ← lower env args[2]!
    let trigger := env.triggerIndex.isSome && args[2]!.fvarId? == env.triggerIndex
    let cast := if !trigger && !env.signed then idx ++ " as int" else idx
    let elem := seq ++ "[" ++ cast ++ "]"
    return call (if trigger then "(#[trigger] " ++ elem ++ ")" else elem) "view_rat"
  if e.isConstOf ``rat_zero then return "rat_zero()"
  if e.isAppOfArity ``rat_wf 1 && args[0]!.isFVar then
    return call (← lower env args[0]!) "wf"
  if [``rat_le,``rat_lt,``rat_eq,``rat_sub,``rat_add].contains f && args.size == 2 then
    let pair (x : Expr) : MetaM String := do
      let code ← lower env x
      return if x.isFVar then call code "view_rat" else code
    return f.getString! ++ "(" ++ (← pair args[0]!) ++ ", " ++ (← pair args[1]!) ++ ")"
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Nat then
    let some n := args[1]!.rawNatLit? | throwError "expected Nat literal: {e}"
    unless ← isDefEq args[2]! (mkApp (mkConst ``instOfNatNat) args[1]!) do
      throwError "unexpected Nat literal instance: {e}"
    return toString n
  if e.isAppOfArity ``LT.lt 4 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``instLTNat then
    return (← lower env args[2]!) ++ " < " ++ (← lower env args[3]!)
  if e.isAppOfArity ``List.get 3 then
    return (← lower env args[1]!) ++ "[" ++ (← lower env args[2]!) ++ "]"
  if e.isAppOfArity ``LE.le 4 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``instLENat then
    return (← lower env args[2]!) ++ " <= " ++ (← lower env args[3]!)
  if e.isAppOfArity ``Eq 3 && (args[0]!.isConstOf ``Nat || args[0]!.isAppOfArity ``List 1) then
    let op := if args[2]!.isAppOfArity ``Storage.subrange 4 then " =~= " else " == "
    return (← lower env args[1]!) ++ op ++ (← lower env args[2]!)
  if e.isAppOfArity ``HSub.hSub 6 && (args.extract 0 3).all (·.isConstOf ``Nat) then
    let expected := mkApp2 (mkConst ``instHSub [.zero]) (mkConst ``Nat) (mkConst ``instSubNat)
    unless ← isDefEq args[3]! expected do throwError "unexpected Nat subtraction instance: {e}"
    let lhs ← indexOperand (lower env) args[4]!
    let rhs ← indexOperand (lower env) args[5]!
    let rhs := if env.signed && args[5]!.isAppOfArity ``HSub.hSub 6 then "(" ++ rhs ++ ")" else rhs
    let expr := lhs ++ " - " ++ rhs
    return if env.signed then expr else "(" ++ expr ++ ")"
  if e.isAppOfArity ``HAdd.hAdd 6 && (args.extract 0 3).all (·.isConstOf ``Nat) then
    let expected := mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat)
    unless ← isDefEq args[3]! expected do throwError "unexpected Nat addition instance: {e}"
    return (← indexOperand (lower env) args[4]!) ++ " + " ++ (← indexOperand (lower env) args[5]!)
  if e.isAppOfArity ``And 2 then
    let clauses ← (conjuncts e).mapM (lower env)
    let first :: rest := clauses | throwError "expected conjunction"
    return first ++ String.join (rest.map (fun x => "\n    && " ++ x.replace "\n" "\n    "))
  if e.isAppOfArity ``Storage.sliceWindow 7 then
    let body ← unfoldDefinition e
    let .letE n1 t1 v1 body _ := body | throwError "expected the low endpoint binder: {body}"
    let .letE n2 t2 v2 body _ := body | throwError "expected the high endpoint binder: {body}"
    -- Nat subtraction is exact here because the surrounding postcondition
    -- already asserts that the rebased anchor is at most the original.
    let anchor ← fvar args[3]!
    let anchorCode ← lower env args[3]!
    let signedEnv := { env with
      signed := true
      bindings := (anchor, "(" ++ anchorCode ++ " as int)") :: env.bindings
    }
    let lowCode ← lower signedEnv v1
    -- The second operand is a projected usize, so cast the value of the
    -- projection before subtraction instead of casting the result.
    let .app _ second := v1 | throwError "expected subtraction in the low endpoint: {v1}"
    unless v1.isAppOfArity ``HSub.hSub 6 && v1.getAppArgs[4]! == args[3]! &&
        second == args[4]! && second.isAppOfArity ``Prod.snd 3 do
      throwError "unexpected rebased anchor expression: {v1}"
    return ← withLetDecl n1 t1 v1 fun first => do
      let signedEnv ← signedEnv.bind first "lo"
      let v2 := v2.instantiate1 first
      let highCode ← lower signedEnv v2
      withLetDecl n2 t2 v2 fun last => do
        let signedEnv ← signedEnv.bind last "hi_excl"
        let body := body.instantiateRev #[first,last]
        let expr ← lower signedEnv body
        return "({\n    let lo: int = " ++ lowCode ++ " as int;\n    let hi_excl: int = " ++
          highCode ++ ";\n" ++ indent 4 expr ++ "\n})"
  if f == ``Storage.everyClosed || f == ``Storage.everyHalfOpen then
    unless args.size == 3 do throwError "unexpected window index quantifier: {e}"
    let stop := if f == ``Storage.everyClosed then " <= " else " < "
    let lowerBound ← lower env args[0]!
    let upperBound ← lower env args[1]!
    let predicate ← lambdaTelescope args[2]! fun xs body => do
      unless xs.size == 1 && (← inferType xs[0]!).isConstOf ``Nat do
        throwError "unexpected window index type: {e}"
      let env ← env.bind xs[0]! "k"
      (conjuncts body).mapM (lower { env with triggerIndex := some (← fvar xs[0]!) })
    return "(forall|k: int|\n    " ++ lowerBound ++ " <= k" ++ stop ++ upperBound ++
      "\n        ==> " ++ String.intercalate "\n        && " predicate ++ ")"
  if e.isConstOf ``True then return "true"
  if e.isAppOfArity ``Option.casesOn 5 then
    let ty := args[0]!
    unless ty.isAppOfArity ``Storage 1 do throwError "unexpected option payload type: {ty}"
    let noneCode ← lower env args[3]!
    let someCode ← lambdaTelescope args[4]! fun xs body => do
      unless xs.size == 1 do throwError "unexpected Some case for trace result"
      let env ← env.bind xs[0]! "t"
      let clauses ← (conjuncts body).mapM (lower env)
      return String.intercalate "\n        && " clauses
    return "match " ++ (← lower env args[2]!) ++ " {\n    Some(t) => " ++ someCode ++
      ",\n    None => " ++ noneCode ++ ",\n}"
  if e.isAppOfArity ``Exists 2 then
    let typ := args[0]!
    unless typ.isAppOfArity ``Fin 1 do throwError "expected bounded existence: {e}"
    let bound ← lower env typ.getAppArgs[0]!
    let predicate ← lambdaTelescope args[1]! fun xs p => do
      unless xs.size == 1 do throwError "unexpected existential binder: {e}"
      lower (← env.bind xs[0]! "k") p
    return "exists|k: int|\n    0 <= k < " ++ bound ++ "\n        && " ++ predicate
  throwError "unsupported trace expression: {e}"

private def emitTryNew (layout : Layout) : MetaM Unit := do
  let name := ``Storage.tryNewPost
  withBody name fun xs body => do
    unless xs.size == 8 do throwError "unexpected trace constructor model"
    let env ← listBinders xs
      [(3, "usize::MAX"), (4, "ts@"), (5, "snapshots@"), (6, "base_idx"), (7, "res")]
    let env ← env.bindMethod xs[1]! "wf"
    let env ← env.bindMethod xs[2]! "wf_spec"
    let code ← lower env body
    let sig := "pub fn try_new(ts: Vec<ExactRat>, snapshots: Vec<" ++ layout.snapshot ++
      ">, base_idx: usize) -> (res: Option<Self>)"
    LeanVerus.emit layout.moduleName layout.owner "try_new" "exec" name.toString
      (sig ++ "\n    ensures\n" ++ indent 8 code ++ ",")

private def emitDataDomain : MetaM Unit := do
  let name := ``Storage.dataDomainContains
  withBody name fun xs body => do
    unless xs.size == 4 do throwError "unexpected trace data domain model"
    let env ← listBinders xs [(1, "t"), (3, "val")]
    let expr ← lower { env with contains := some (← fvar xs[2]!) } body
    LeanVerus.emit "trace" "" "trace_active_domain_contains" "spec" name.toString
      ("pub open spec fn trace_active_domain_contains(t: IndexedTrace, val: (int, int)) -> bool {\n" ++
        indent 4 expr ++ "\n}")

private def isRebaseGuard (anchor result clause : Expr) : Bool :=
  if clause.isAppOfArity ``LE.le 4 then
    let terms := clause.getAppArgs
    terms[0]!.isConstOf ``Nat && terms[1]!.isConstOf ``instLENat && terms[3]! == anchor &&
      terms[2]!.isAppOfArity ``Prod.snd 3 && terms[2]!.getAppArgs[2]! == result
  else false

private def emitSlice (layout : Layout) : MetaM Unit := do
  let pre ← withBody ``Storage.slicePre fun xs body => do
    unless xs.size == 7 do throwError "unexpected trace slice precondition model"
    let env ← listBinders xs [(1, "self"), (3, "anchor"), (4, "dm"), (5, "dp"), (6, "usize::MAX")]
    (conjuncts body).mapM (lower (← env.bindMethod xs[2]! "wf_spec"))
  let post ← withBody ``Storage.slicePost fun xs body => do
    unless xs.size == 7 do throwError "unexpected trace slice postcondition model"
    let env ← listBinders xs [(1, "self"), (3, "anchor"), (4, "dm"), (5, "dp"), (6, "res")]
    let clauses := conjuncts body
    unless clauses.any (isRebaseGuard xs[3]! xs[6]!) do
      throwError "slice trace requires the rebase bound before signed subtraction can be emitted"
    clauses.mapM (lower (← env.bindMethod xs[2]! "wf_spec"))
  let signature := "pub fn slice_trace(&self, anchor: usize, dm: &ExactRat, dp: &ExactRat) -> (res: (" ++
    layout.owner ++ ", usize))"
  let formatClauses (xs : List String) : String := String.intercalate "\n" (xs.map (fun x => indent 8 x ++ ","))
  LeanVerus.emit layout.moduleName layout.owner "slice_trace" "exec" (``Storage.slicePost).toString
    (signature ++ "\n    requires\n" ++ formatClauses pre ++ "\n    ensures\n" ++ formatClauses post)

/-- Reuse the exact window constraints from slice_trace for evaluating
plans on the original storage. The upper endpoint is exclusive. -/
def planWindow (t : Storage Unit) (anchor : Nat) (past future : Pair) (lo hi : Nat) : Prop :=
  0 ≤ lo ∧ lo ≤ anchor ∧ anchor < hi ∧ hi ≤ t.len ∧
  t.sliceTimes lo hi anchor past future

private def emitWindow : MetaM Unit := do
  let name := ``planWindow
  withBody name fun xs body => do
    unless xs.size == 6 do throwError "window arity changed"
    let env ← listBinders xs [(0,"ts"), (1,"anchor"), (2,"dm"), (3,"dp"), (4,"lo"), (5,"hi")]
    let expr ← lower {env with signed := true, clockOnly := true} body
    LeanVerus.emit "trace" "" "window_bounds" "spec" name.toString
      ("pub open spec fn window_bounds(ts: Seq<ExactRat>, anchor: int, dm: ExactRat, dp: ExactRat, lo: int, hi: int) -> bool {\n" ++
        indent 4 expr ++ "\n}")

private def emitSliceWitness (layout : Layout) : MetaM Unit := do
  let name := if layout.owner == "IndexedTrace" then "lemma_trace_slice" else "lemma_int_trace_slice"
  let trace := layout.owner
  LeanVerus.emit layout.moduleName "" name "proof" (``Storage.slicePost_of_window).toString
    ("pub(crate) proof fn " ++ name ++ "(t: " ++ trace ++ ", lo: int, hi: int) -> (w: " ++ trace ++ ")
    requires
        t.wf_spec(),
        0 <= lo < hi <= t.ts_spec().len(),
    ensures
        w.wf_spec(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),")

run_meta do
  emitWindow
  emitDataDomain
  layouts.forM emitTryNew
  layouts.forM emitSlice
  layouts.forM emitSliceWitness
  LeanVerus.emit "locality" "" "lemma_window_exists" "proof" (``planWindow).toString
    "pub(crate) proof fn lemma_window_exists(ts: Seq<ExactRat>, i: int, dm: ExactRat, dp: ExactRat)
    requires
        monotone_times_spec(ts), 0 <= i < ts.len(),
        dm.wf(), dp.wf(), rat_le(rat_zero(), dm.view_rat()), rat_le(rat_zero(), dp.view_rat()),
    ensures exists|lo: int, hi: int| #[trigger] window_bounds(ts,i,dm,dp,lo,hi),"

/-- Membership of a clock index in the temporal operator's search interval.
The direction restricts which occurrence can serve as the temporal witness. -/
def temporalMember (clock : Nat → ℚ) (iv : RV.Interval) (anchor j : Nat) (past : Bool) : Prop :=
  if past then j ≤ anchor ∧ iv.Contains ((clock anchor : ℝ) - (clock j : ℝ))
  else anchor ≤ j ∧ iv.Contains ((clock j : ℝ) - (clock anchor : ℝ))

theorem temporalMember_rat (clock : Nat → ℚ) (iv : RV.Interval) (anchor j : Nat) (past : Bool) :
    temporalMember clock iv anchor j past ↔
      if past then j ≤ anchor ∧ CRV.containsQ iv (clock anchor - clock j) = true
      else anchor ≤ j ∧ CRV.containsQ iv (clock j - clock anchor) = true := by
  cases past <;> simp only [temporalMember, Bool.false_eq_true, ite_false, ite_true,
    CRV.containsQ_iff, Rat.cast_sub]

/-- Postcondition for a half-open range selected from a monotone clock. -/
def temporalBand (clock : Nat → ℚ) (len : Nat) (iv : RV.Interval) (anchor start stop : Nat) (past : Bool) : Prop :=
  (if past then start ≤ stop ∧ stop ≤ anchor + 1
   else anchor ≤ start ∧ start ≤ stop ∧ stop ≤ len) ∧
  ∀ j, j < len → (start ≤ j ∧ j < stop) ↔ temporalMember clock iv anchor j past

private def emitTemporalBands : MetaM Unit := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := (← Lean.collectAxioms ``temporalMember_rat).filter (!allowed.contains ·)
  unless unexpected.isEmpty do
    throwError "unexpected axioms in temporalMember_rat: {unexpected}"
  LeanVerus.emit "ast_macros" "" "time_window_member" "spec" (``temporalMember).toString
    "pub(crate) open spec fn time_window_member(ts: Seq<ExactRat>, iv: Interval, i: int, j: int, past: bool) -> bool {
    if past {
        j <= i && crate::compiler::lra_real_interval(iv, crate::lra_rqc_philly::lra_rat_value(ts[i].view_rat()) - crate::lra_rqc_philly::lra_rat_value(ts[j].view_rat()))
    } else {
        i <= j && crate::compiler::lra_real_interval(iv, crate::lra_rqc_philly::lra_rat_value(ts[j].view_rat()) - crate::lra_rqc_philly::lra_rat_value(ts[i].view_rat()))
    }
}"
  LeanVerus.emit "ast_macros" "" "lemma_time_window_member_rat" "proof" (``temporalMember_rat).toString
    "pub(crate) proof fn lemma_time_window_member_rat(ts: Seq<ExactRat>, iv: Interval, i: int, j: int, past: bool)
    requires
        0 <= i < ts.len(), 0 <= j < ts.len(), ts[i].wf(), ts[j].wf(), iv.wf(),
    ensures
        time_window_member(ts, iv, i, j, past) == if past {
            j <= i && iv.contains_rat_spec(crate::num::rat_sub(ts[i].view_rat(), ts[j].view_rat()))
        } else {
            i <= j && iv.contains_rat_spec(crate::num::rat_sub(ts[j].view_rat(), ts[i].view_rat()))
        },"
  for past in [true, false] do
    let name := if past then "verified_past_window_range" else "verified_future_window_range"
    let bounds := if past then "r.start <= r.end <= anchor + 1" else "anchor <= r.start <= r.end <= ts@.len()"
    LeanVerus.emit "ast_macros" "" name "exec" (``temporalBand).toString
      (String.intercalate "\n" [
        s!"pub(crate) fn {name}(ts: &[ExactRat], iv: &Interval, anchor: usize) -> (r: std::ops::Range<usize>)",
        "    requires crate::trace::monotone_times_spec(ts@), anchor < ts@.len(), iv.wf(),",
        "    ensures",
        "        " ++ bounds ++ ",",
        "        forall|j: int| 0 <= j < ts@.len() ==> (r.start <= j < r.end) ==",
        s!"            #[trigger] time_window_member(ts@, *iv, anchor as int, j, {past}),"])

run_meta emitTemporalBands

end LeanVerus.Trace
