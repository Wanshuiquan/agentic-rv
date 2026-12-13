import Emit
import CrvBlock3.CompilerSoundness

open Lean Meta

namespace LeanVerus.RealEval

/-- A sliced trace's local timepoint translates to its original global index. -/
theorem rebaseIndex (base lo i : Nat) (valid : lo ≤ i) :
    base + lo + (i - lo) = base + i := by omega

theorem rebasePrev (lo i : Nat) (valid : lo < i) (j : Nat) :
    (i - lo) - 1 = j ↔ i - 1 = lo + j := by omega

theorem rebaseNext (lo i hi : Nat) (valid : lo ≤ i) :
    i - lo + 1 < hi - lo ↔ i + 1 < hi := by omega

private def globalIndex {σ : RV.Vocabulary} (τ : CRV.IndexedTrace σ) (i : Fin τ.len) : ℝ :=
  (τ.baseIdx + i.val : Nat)

private def expected (actual model : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual model) do
    throwError "expected {model}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private structure Shape where
  ctor : Name
  pattern : String
  fields : Array String

private def shapes : List Shape := [
  ⟨``CRV.CoreFormula.atom, "LraEvalTree::Atom(op, l, r)", #["_"]⟩,
  ⟨``CRV.CoreFormula.rel, "LraEvalTree::Rel(rel, args)", #["rel", "args"]⟩,
  ⟨``CRV.CoreFormula.tp, "LraEvalTree::Tp(v)", #["v"]⟩,
  ⟨``CRV.CoreFormula.neg, "LraEvalTree::Unary(LraUnary::Neg, p)", #["p"]⟩,
  ⟨``CRV.CoreFormula.conj, "LraEvalTree::Binary(LraBinary::Conj, p, q)", #["p", "q"]⟩,
  ⟨``CRV.CoreFormula.disj, "LraEvalTree::Binary(LraBinary::Disj, p, q)", #["p", "q"]⟩,
  ⟨``CRV.CoreFormula.prev, "LraEvalTree::Unary(LraUnary::Prev(iv), p)", #["iv", "p"]⟩,
  ⟨``CRV.CoreFormula.once, "LraEvalTree::Unary(LraUnary::Once(iv), p)", #["iv", "p"]⟩,
  ⟨``CRV.CoreFormula.since, "LraEvalTree::Binary(LraBinary::Since(iv), p, q)", #["iv", "p", "q"]⟩,
  ⟨``CRV.CoreFormula.next, "LraEvalTree::Unary(LraUnary::Next(iv), p)", #["iv", "p"]⟩,
  ⟨``CRV.CoreFormula.eventually, "LraEvalTree::Unary(LraUnary::Eventually(iv), p)", #["iv", "p"]⟩,
  ⟨``CRV.CoreFormula.until, "LraEvalTree::Binary(LraBinary::Until(iv), p, q)", #["iv", "p", "q"]⟩,
  ⟨``CRV.CoreFormula.exAdom, "LraEvalTree::Unary(LraUnary::ExAdom, p)", #["p"]⟩,
  ⟨``CRV.CoreFormula.exR, "LraEvalTree::Unary(LraUnary::ExR, p)", #["p"]⟩
]

private structure Context where
  lhs : Array Expr
  fields : Array Expr
  scope : List (FVarId × String)

private def Context.len (ctx : Context) : Expr :=
  mkApp2 (mkConst ``CRV.IndexedTrace.len) ctx.lhs[0]! ctx.lhs[2]!

private def Context.fin (ctx : Context) : Expr :=
  mkApp (mkConst ``Fin) ctx.len

private def Context.lookup (ctx : Context) (e : Expr) : MetaM String := do
  let .fvar id := e.consumeMData | throwError "expected a scoped operand, found {e}"
  let some name := ctx.scope.lookup id | throwError "unbound semantic operand {e}"
  return name

private def Context.bind (ctx : Context) (e : Expr) (name : String) : MetaM Context := do
  if ctx.scope.any (·.2 == name) then throwError "nested quantifier shadows {name}"
  return { ctx with scope := (e.fvarId!, name) :: ctx.scope }

private def realType := mkConst ``Real
private def natType := mkConst ``Nat

private def checkLt (expr a b : Expr) : MetaM Unit := do
  expected expr (← mkAppM ``LT.lt #[a, b])

private partial def absoluteIndex (ctx : Context) (e : Expr) : MetaM String := do
  if e.isFVar then return ← ctx.lookup e
  let mk ← appArgs e ``Fin.mk 3
  expected mk[0]! ctx.len
  let offset := mk[1]!
  let plus := offset.isAppOfArity ``HAdd.hAdd 6
  let minus := offset.isAppOfArity ``HSub.hSub 6
  unless plus || minus do throwError "unsupported neighboring timepoint {e}"
  let args := offset.getAppArgs
  for ty in args.extract 0 3 do expected ty natType
  let unit ← mkAppM (if plus then ``HAdd.hAdd else ``HSub.hSub) #[args[4]!, toExpr (1 : Nat)]
  expected offset unit
  let j ← appArgs args[4]! ``Fin.val 2
  expected j[0]! ctx.len
  expected j[1]! ctx.lhs[3]!
  return if plus then "i + 1" else "i - 1"

private def timeTerm (ctx : Context) (e : Expr) : MetaM String := do
  let cast ← appArgs e ``Rat.cast 3
  expected cast[0]! realType
  let ts ← appArgs cast[2]! ``CRV.IndexedTrace.ts 3
  expected ts[0]! ctx.lhs[0]!
  expected ts[1]! ctx.lhs[2]!
  expected e (← mkAppOptM ``Rat.cast #[some realType, none, some cast[2]!])
  return "time(" ++ (← absoluteIndex ctx ts[2]!) ++ ")"

private def environment (ctx : Context) (e : Expr) : MetaM String := do
  if e.eqv ctx.lhs[4]! then return "env"
  let extend ← appArgs e ``RV.extend 3
  expected extend[0]! ctx.lhs[1]!
  expected extend[1]! ctx.lhs[4]!
  return "seq![" ++ (← ctx.lookup extend[2]!) ++ "] + env"

private def witnessCondition (ctx : Context) (e : Expr) : MetaM String := do
  let zero := toExpr (0 : Nat)
  let current := mkApp2 (mkConst ``Fin.val) ctx.len ctx.lhs[3]!
  let succ ← mkAppM ``HAdd.hAdd #[current, toExpr (1 : Nat)]
  let args ← appArgs e ``LT.lt 4
  if ← isDefEq args[2]! zero then
    checkLt e zero current
    return "lo < i"
  checkLt e succ ctx.len
  return "i + 1 < hi"

private def relation (ctx : Context) (e : Expr) : MetaM String := do
  let args ← appArgs e ``CRV.IndexedTrace.Holds 5
  expected args[0]! ctx.lhs[0]!
  expected args[1]! ctx.lhs[2]!
  expected args[2]! ctx.lhs[3]!
  expected args[3]! ctx.fields[0]!
  lambdaTelescope args[4]! fun fs rhs => do
    unless fs.size == 1 do throwError "expected one relation tuple index"
    expected rhs (mkApp ctx.lhs[4]! (mkApp ctx.fields[1]! fs[0]!))
  return "(forall|k: int| 0 <= k < args.len() ==> #[trigger] lra_real_poly_eval(args[k], env).is_some())
" ++
    "                && snapshot_holds_spec(snapshots[i], rel, Seq::new(args.len(), |k: int|
" ++
    "                    lra_real_poly_eval(args[k], env).unwrap()))"

private partial def lower (ctx : Context) (raw : Expr) : MetaM String := do
  let e := raw.headBeta.consumeMData
  if let .letE _ _ value body _ := e then
    return ← lower ctx (body.instantiate1 value)
  if let .forallE name ty body _ := e then
    return ← withLocalDeclD name ty fun binder => do
      if ← isDefEq ty ctx.fin then
        let childCtx ← ctx.bind binder "k"
        return "(forall|k: int| #[trigger] lra_eval_in_range(k, lo, hi) ==> " ++
          (← lower childCtx (body.instantiate1 binder)) ++ ")"
      unless ← isProp ty do throwError "unsupported universal domain {ty}"
      return "(" ++ (← lower ctx ty) ++ " ==> " ++ (← lower ctx (body.instantiate1 binder)) ++ ")"
  let some head := e.getAppFn.constName? | throwError "unsupported satisfaction expression {e}"
  let args := e.getAppArgs
  let emit := lower ctx
  if (head == ``And || head == ``Or) && args.size == 2 then
    let op := if head == ``And then " && " else " || "
    return "(" ++ (← emit args[0]!) ++ op ++ (← emit args[1]!) ++ ")"
  if e.isAppOfArity ``Not 1 then return "!(" ++ (← emit args[0]!) ++ ")"
  if e.isAppOfArity ``Exists 2 then
    let ty := args[0]!
    return ← lambdaTelescope args[1]! fun formals body => do
      unless formals.size == 1 do throwError "expected one existential variable"
      let v := formals[0]!
      if ← isDefEq ty ctx.fin then
        let childCtx ← ctx.bind v "j"
        return "(exists|j: int| #![trigger ts[j]] lo <= j < hi && " ++ (← lower childCtx body) ++ ")"
      if ← isDefEq ty realType then
        let childCtx ← ctx.bind v "a"
        return "(exists|a: real| #![trigger Seq::<real>::empty().push(a)] " ++ (← lower childCtx body) ++ ")"
      unless ← isProp ty do throwError "unsupported existential domain {ty}"
      return "(" ++ (← witnessCondition ctx ty) ++ " && " ++ (← emit body) ++ ")"
  if e.isAppOfArity ``CRV.CoreFormula.sat 6 then
    expected args[0]! ctx.lhs[0]!
    expected args[2]! ctx.lhs[2]!
    let index ← absoluteIndex ctx args[3]!
    let valuation ← environment ctx args[4]!
    let child ← ctx.lookup args[5]!
    unless child == "p" || child == "q" do throwError "satisfaction must recurse on a child"
    return s!"lra_eval_tree(*{child}, t, {index}, {valuation}, lo, hi)"
  if e.isAppOfArity ``RV.Interval.Contains 2 then
    expected args[0]! ctx.fields[0]!
    let delta ← appArgs args[1]! ``HSub.hSub 6
    expected args[1]! (← mkAppM ``HSub.hSub #[delta[4]!, delta[5]!])
    return "lra_real_interval(iv, " ++ (← timeTerm ctx delta[4]!) ++ " - " ++
      (← timeTerm ctx delta[5]!) ++ ")"
  if (head == ``LT.lt || head == ``LE.le) && args.size == 4 then
    expected args[0]! ctx.fin
    expected e (← mkAppM head #[args[2]!, args[3]!])
    let op := if head == ``LT.lt then " < " else " <= "
    return "(" ++ (← absoluteIndex ctx args[2]!) ++ op ++ (← absoluteIndex ctx args[3]!) ++ ")"
  if e.isAppOfArity ``Membership.mem 5 then
    expected args[0]! realType
    expected args[3]! (mkApp2 (mkConst ``CRV.IndexedTrace.dataDomain) ctx.lhs[0]! ctx.lhs[2]!)
    expected e (← mkAppM ``Membership.mem #[args[3]!, args[4]!])
    return "lra_eval_active_domain(t, " ++ (← ctx.lookup args[4]!) ++ ", lo, hi)"
  if e.isAppOfArity ``RV.ArithAtom.eval 3 then
    expected args[1]! ctx.lhs[4]!
    expected args[2]! ctx.fields[0]!
    return "match (lra_real_poly_eval(l, env), lra_real_poly_eval(r, env)) {
" ++
      "            (Some(x), Some(y)) => lra_real_cmp(op, x, y),
            _ => false,
        }"
  if e.isAppOfArity ``CRV.IndexedTrace.Holds 5 then return ← relation ctx e
  if e.isAppOfArity ``Eq 3 then
    expected args[0]! realType
    expected args[1]! (mkApp3 (mkConst ``globalIndex) ctx.lhs[0]! ctx.lhs[2]! ctx.lhs[3]!)
    expected args[2]! (mkApp ctx.lhs[4]! ctx.fields[0]!)
    return "0 <= v < env.len() && ((t.base_idx_spec() as int + i) as real) == env[v]"
  throwError "unsupported satisfaction expression {e}"

private def compileEquation (equation : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo equation).type fun _ goal => do
    let eq ← appArgs goal ``Eq 3
    let lhs ← appArgs eq[1]! ``CRV.CoreFormula.sat 6
    let ctor := lhs[5]!.getAppFn.constName!
    let some shape := shapes.find? (·.ctor == ctor) | throwError "unknown formula constructor {ctor}"
    let fields ← appArgs lhs[5]! ctor (shape.fields.size + 2)
    let fields := fields.extract 2 fields.size
    let mut scope := [(lhs[3]!.fvarId!, "i")]
    for field in fields, name in shape.fields do
      unless field.isFVar do throwError "expected a structural formula operand"
      if name != "_" then scope := (field.fvarId!, name) :: scope
    let rhs ← lower { lhs, fields, scope } eq[2]!
    return (ctor, shape.pattern, rhs)

private def emitSpec (name : String) (source : Name) (code : String) : IO Unit :=
  LeanVerus.emit "compiler" "" name "spec" source.toString ("pub open spec fn " ++ name ++ code)

private def compileSemantic : MetaM Unit := do
  let source := ``CRV.CoreFormula.sat
  let some equations ← getEqnsFor? source | throwError "missing CoreFormula.sat source equations"
  let arms ← equations.toList.mapM compileEquation
  let info ← getConstInfoInduct ``CRV.CoreFormula
  let seen := arms.map (·.1)
  unless seen.Nodup && seen.length == info.ctors.length && info.ctors.all seen.contains do
    throwError "incomplete satisfaction constructor mapping"
  let arms := arms.map (fun (_, pat, expr) => "        " ++ pat ++ " => " ++ expr ++ ",
")
  let _ ← getConstInfo ``CRV.tieredDecide1_sound
  let code := "(
    f: LraEvalTree, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
) -> bool
" ++
    "    decreases f,
{
    let ts = t.ts_spec();
    let snapshots = t.snapshots_spec();
" ++
    "    let time = |j: int| lra_rat_value(ts[j].view_rat());
    match f {
" ++
    String.join arms ++
    "        LraEvalTree::Matrix(m) => exists|z: real| lra_real_matrix(m, env, z),
    }
}"
  -- Trigger on indices and singleton environments. A trigger on a recursive
  -- child carries Verus's private fuel and cannot be instantiated by callers.
  emitSpec "lra_eval_in_range" source
    "(k: int, lo: int, hi: int) -> bool {
    0 <= k < hi && lo <= k
}"
  emitSpec "lra_eval_tree" source code
  emitSpec "eval_lra_formula_bounds" source
    ("(
    f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
) -> bool {
" ++
      "    0 <= lo <= i < hi <= t.ts_spec().len() && hi <= t.snapshots_spec().len()
" ++
      "        && lra_eval_tree(lra_formula_eval_tree(f), t, i, env, lo, hi)
}")
  emitSpec "eval_lra_spec" source
    ("(f: CoreFormula, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool {
" ++
      "    eval_lra_formula_bounds(
        lra_formula_view(f), trace, i as int, core_lra_real_env(env), 0, trace.ts_spec().len() as int,
    )
}")

private def compileAuxiliary : MetaM Unit := do
  let domain := ``CRV.IndexedTrace.mem_dataDomain
  forallTelescope (← getConstInfo domain).type fun formals goal => do
    unless formals.size == 3 do throwError "unexpected domain theorem"
    let iff ← appArgs goal ``Iff 2
    let member ← appArgs iff[0]! ``Membership.mem 5
    expected member[3]! (mkApp2 (mkConst ``CRV.IndexedTrace.dataDomain) formals[0]! formals[1]!)
    expected member[4]! formals[2]!
    let witness ← appArgs iff[1]! ``Exists 2
    expected witness[0]! (mkApp (mkConst ``Fin)
      (mkApp2 (mkConst ``CRV.IndexedTrace.len) formals[0]! formals[1]!))
  emitSpec "lra_eval_active_domain" domain
    ("(t: IndexedTrace, a: real, lo: int, hi: int) -> bool {
" ++
      "    exists|j: int| lo <= j < hi && #[trigger] snapshot_contains_real(t.snapshots_spec()[j], a)
}")
  emitSpec "core_lra_real_env" ``Rat.cast
    "(env: Seq<ExactRat>) -> Seq<real> {
    Seq::new(env.len(), |i: int| lra_rat_value(env[i].view_rat()))
}"
  emitSpec "lra_formula_eval_tree" ``CRV.CoreFormula
    ("(f: LraFormula) -> LraEvalTree
    decreases f,
{
    match f {
" ++
      "        LraFormula::Atom(op, l, r) => LraEvalTree::Atom(op, l, r),
" ++
      "        LraFormula::Rel(rel, args) => LraEvalTree::Rel(rel, Seq::new(args.len(), |k: int| LraPoly::Var(args[k]))),
" ++
      "        LraFormula::Tp(v) => LraEvalTree::Tp(v),
" ++
      "        LraFormula::Unary(op, p) => LraEvalTree::Unary(op, Box::new(lra_formula_eval_tree(*p))),
" ++
      "        LraFormula::Binary(op, p, q) => LraEvalTree::Binary(op, Box::new(lra_formula_eval_tree(*p)), Box::new(lra_formula_eval_tree(*q))),
" ++
      "    }
}")

private def compilePlan : MetaM Unit := do
  let source := ``CRV.evalPlan
  let .defnInfo info ← getConstInfo source | throwError "missing plan evaluation definition"
  lambdaTelescope info.value fun xs expr => do
    unless xs.size == 6 do throwError "unexpected plan evaluation arguments"
    let .letE _ _ window rest _ := expr | throwError "expected plan's runtime window"
    let .letE _ _ index body _ := rest | throwError "expected plan's local anchor"
    let range ← appArgs window ``CRV.RationalIndexedTrace.window 7
    let point ← appArgs index ``CRV.RationalIndexedTrace.windowIndex 7
    for a in range, b in point do expected a b
    expected range[1]! xs[3]!
    expected range[2]! xs[4]!
    expected range[3]! (mkApp3 (mkConst ``CRV.CTRAPlan.past) xs[0]! xs[1]! xs[2]!)
    expected range[4]! (mkApp3 (mkConst ``CRV.CTRAPlan.future) xs[0]! xs[1]! xs[2]!)
    let some evaluator := body.getAppFn.constName? | throwError "expected plan program evaluator"
    unless privateToUserName evaluator == `CRV.evalProgram do throwError "unexpected evaluator {evaluator}"
    let args ← appArgs body evaluator 6
    unless args[2]! == .bvar 1 && args[3]! == .bvar 0 do
      throwError "program must use its selected trace window and local anchor"
    expected args[4]! xs[5]!
    expected args[5]! (mkApp3 (mkConst ``CRV.CTRAPlan.body) xs[0]! xs[1]! xs[2]!)
  emitSpec "eval_plan_spec" source
    ("(plan: CTRAPlan, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool {
" ++
      "    exists|lo: int, hi: int|
" ++
      "        #[trigger] window_bounds(trace.ts_spec(), i as int, plan.past_spec(), plan.future_spec(), lo, hi)
" ++
      "        && hi <= trace.snapshots_spec().len()
" ++
      "        && lra_eval_tree(lra_query_eval_tree(plan.body_spec()), trace, i as int, core_lra_real_env(env), lo, hi)
}")

  LeanVerus.emit "compiler" "" "eval_plan" "exec" source.toString
    ("pub fn eval_plan(plan: &CTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat]) -> (ans: bool)
" ++
      "    requires
" ++
      "        plan.wf(),
" ++
      "        trace.wf_spec(),
" ++
      "        anchor < trace.ts_spec().len(),
" ++
      "        trace.base_idx_spec() + trace.ts_spec().len() <= usize::MAX,
" ++
      "        env_rat_wf(env@),
" ++
      "        (env@.len() as nat) >= lra_query_min_env_spec(plan.body_spec()),
" ++
      "    ensures
" ++
      "        ans == eval_plan_spec(*plan, *trace, anchor, env@),")


/-- The Lean compiler theorem gives semantics on successful compilation.
    The Rust ABI also requires a well-formed output and identical free-variable
    capacity. These representation obligations belong to the implementation. -/
theorem compiledPlan_semantics {σ : RV.Vocabulary} {V : Type}
    (f : CRV.CoreFormula σ V) (plan : CRV.CTRAPlan σ V)
    (ok : CRV.compileLRA f = .ok plan)
    (τ : CRV.RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ) :
    CRV.evalPlan plan τ i ν = true ↔ f.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) :=
  CRV.compileLRA_sound f plan ok τ i ν

/-- After validating the plan, trace, anchor and rational entries, the
    finite environment may still be too short to represent the valuation.
    None is the MalformedEnv branch of this interface. -/
def checkedResult (need supplied : Nat) (answer : Bool) : Option Bool :=
  if need ≤ supplied then some answer else none

theorem checkedResult_cases (need supplied : Nat) (answer : Bool) :
    (need ≤ supplied → checkedResult need supplied answer = some answer) ∧
    (supplied < need → checkedResult need supplied answer = none) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right (Nat.not_le.mpr h)⟩

private def compileFallible : MetaM Unit := do
  let src := ``checkedResult_cases
  forallTelescope (← getConstInfo src).type fun xs body => do
    unless xs.size == 3 do throwError "expected required length, supplied length and answer"
    let branches ← appArgs body ``And 2
    let mut arms := #[]
    for branch in branches do
      let .forallE _ condition eq _ := branch | throwError "expected conditional result"
      let sides ← appArgs eq ``Eq 3
      expected sides[1]! (mkApp3 (mkConst ``checkedResult) xs[0]! xs[1]! xs[2]!)
      let (comparison, result) ← if condition.isAppOfArity ``LE.le 4 then do
          expected condition (← mkAppM ``LE.le #[xs[0]!, xs[1]!])
          expected sides[2]! (← mkAppM ``Option.some #[xs[2]!])
          pure (">=", "Ok(eval_plan_spec(*plan, *trace, anchor, env@))")
        else do
          expected condition (← mkAppM ``LT.lt #[xs[1]!, xs[0]!])
          expected sides[2]! (mkApp (mkConst ``Option.none [0]) (mkConst ``Bool))
          pure ("<", "Err(NraEvalError::MalformedEnv)")
      arms := arms.push (String.intercalate "\n" [
        "        (plan.wf()",
        "            && trace.wf_spec()",
        "            && anchor < trace.ts_spec().len()",
        "            && trace.base_idx_spec() + trace.ts_spec().len() <= usize::MAX",
        "            && env_rat_wf(env@)",
        "            && (env@.len() as nat) " ++ comparison ++ " lra_query_min_env_spec(plan.body_spec()))",
        "            ==> res == " ++ result ++ ","])
    unless arms.size == 2 && arms[0]! != arms[1]! do throwError "incomplete environment split"
    LeanVerus.emit "compiler" "" "try_eval_plan" "exec" src.toString
      (String.intercalate "\n" (["pub fn try_eval_plan(", "    plan: &CTRAPlan,",
        "    trace: &IndexedTrace,", "    anchor: usize,", "    env: &[ExactRat],",
        ") -> (res: Result<bool, NraEvalError>)", "    ensures"] ++ arms.toList))

private def compileSuccess : MetaM Unit := do
  let src := ``compiledPlan_semantics
  forallTelescope (← getConstInfo src).type fun xs body => do
    unless xs.size == 8 do throwError "unexpected compileLRA theorem binders"
    let success ← appArgs (← inferType xs[4]!) ``Eq 3
    expected success[1]! (← mkAppM ``CRV.compileLRA #[xs[2]!])
    let output ← appArgs success[2]! ``Except.ok 3
    expected output[2]! xs[3]!
    let iffArgs ← appArgs body ``Iff 2
    let lhs ← appArgs iffArgs[0]! ``Eq 3
    expected lhs[1]! (← mkAppM ``CRV.evalPlan #[xs[3]!, xs[5]!, xs[6]!, xs[7]!])
    expected lhs[2]! (mkConst ``Bool.true)
    let rhs ← appArgs iffArgs[1]! ``CRV.CoreFormula.sat 6
    expected rhs[5]! xs[2]!
    LeanVerus.emit "compiler" "" "compile_lra" "exec" src.toString
      (String.intercalate "\n" [
        "pub fn compile_lra(f: &CoreFormula) -> (res: Result<CTRAPlan, CompileError>)",
        "    ensures",
        "        match res {",
        "            Ok(plan) => plan.wf()",
        "                && lra_query_min_env_spec(plan.body_spec()) == core_formula_min_env_spec(*f)",
        "                && (forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|",
        "                    t.wf_spec()",
        "                        && i < t.ts_spec().len()",
        "                        && env_rat_wf(env)",
        "                        && (env.len() as nat) >= core_formula_min_env_spec(*f)",
        "                    ==> #[trigger] eval_plan_spec(plan, t, i, env) == eval_lra_spec(*f, t, i, env)),",
        "            Err(_) => true,",
        "        },"])

run_meta do
  for source in [``compiledPlan_semantics, ``checkedResult_cases, ``rebaseIndex, ``rebasePrev, ``rebaseNext, ``CRV.CoreFormula.sat] do
    for usedAxiom in ← collectAxioms source do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains usedAxiom do
        throwError "unexpected axiom {usedAxiom} in {source}"
  compileSemantic
  compileAuxiliary
  compilePlan
  compileFallible
  compileSuccess
  LeanVerus.emit "compiler" "" "lemma_lra_tree_rebase" "proof" (``rebaseIndex).toString
    "pub(crate) proof fn lemma_lra_tree_rebase(
    f: LraEvalTree, t: IndexedTrace, w: IndexedTrace, i: int, lo: int, hi: int, env: Seq<real>,
)
    requires
        t.wf_spec(),
        w.wf_spec(),
        0 <= lo <= i < hi <= t.ts_spec().len(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        lra_eval_tree(f, t, i, env, lo, hi)
            == lra_eval_tree(f, w, i - lo, env, 0, hi - lo),
    decreases f,"

end LeanVerus.RealEval
