import Emit
import NumericModel
import RealEnv
import CrvBlock6.RqcNRA

open Lean Meta

namespace LeanVerus.NraPlan

open CRV

def qfFormula {σ : RV.Vocabulary} {V : Type} : QFPolyFormula V → CoreFormula σ V
  | .atom a => .atom a
  | .neg p => .neg (qfFormula p)
  | .conj p q => .conj (qfFormula p) (qfFormula q)
  | .disj p q => .disj (qfFormula p) (qfFormula q)

def queryFormula {σ : RV.Vocabulary} : {V : Type} → NraProgram σ V → CoreFormula σ V
  | _, .pureQF q => qfFormula q
  | _, .rel r xs => .rel r xs
  | _, .tp v => .tp v
  | _, .neg p => .neg (queryFormula p)
  | _, .conj p q => .conj (queryFormula p) (queryFormula q)
  | _, .disj p q => .disj (queryFormula p) (queryFormula q)
  | _, .exAdom p => .exAdom (queryFormula p)
  | _, .exR p => .exR (queryFormula p)
  | _, .prev I p => .prev I (queryFormula p)
  | _, .once I p => .once I (queryFormula p)
  | _, .since I p q => .since I (queryFormula p) (queryFormula q)
  | _, .next I p => .next I (queryFormula p)
  | _, .eventually I p => .eventually I (queryFormula p)
  | _, .until I p q => .until I (queryFormula p) (queryFormula q)

/-- The runtime dispatch test must see every real binder, including under
    negation, active-domain binders and both temporal directions. -/
def projectionFree {σ : RV.Vocabulary} : {V : Type} → NraProgram σ V → Bool
  | _, .pureQF _ | _, .rel _ _ | _, .tp _ => true
  | _, .exR _ => false
  | _, .neg p | _, .exAdom p | _, .prev _ p | _, .once _ p
  | _, .next _ p | _, .eventually _ p => projectionFree p
  | _, .conj p q | _, .disj p q | _, .since _ p q | _, .until _ p q =>
      projectionFree p && projectionFree q

theorem projectionFree_eq {σ : RV.Vocabulary} {V : Type} (q : NraProgram σ V) :
    projectionFree q = (queryFormula q).NoExR := by
  induction q with
  | pureQF f =>
    simp only [projectionFree, queryFormula]
    induction f <;> simp_all [qfFormula, CoreFormula.NoExR]
  | _ => simp [projectionFree, queryFormula, CoreFormula.NoExR, *]

theorem qfFormula_sat {σ : RV.Vocabulary} {V : Type} (q : QFPolyFormula V)
    (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) :
    (qfFormula q).sat τ i ν ↔ q.sat ν := by
  induction q <;> simp [qfFormula, QFPolyFormula.sat, CoreFormula.sat, *]

theorem queryFormula_sat {σ : RV.Vocabulary} (τ : IndexedTrace σ)
    {V : Type} (q : NraProgram σ V) (i : Fin τ.len) (ν : V → ℝ) :
    (queryFormula q).sat τ i ν ↔ q.sat τ i ν := by
  induction q generalizing i with
  | pureQF q => exact qfFormula_sat q τ i ν
  | _ => simp [queryFormula, NraProgram.sat, CoreFormula.sat, *]

theorem evalNraPlan_slice {σ : RV.Vocabulary} {V : Type} (plan : NraCTRAPlan σ V)
    (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) :
    evalNraPlan plan τ i ν = true ↔
      (queryFormula plan.body).sat
        (sliceTrace τ i plan.past plan.future plan.pastNonnegative plan.futureNonnegative)
        (sliceIndex τ i plan.past plan.future plan.pastNonnegative plan.futureNonnegative) ν := by
  rw [evalNraPlan, QFPolyFormula.evalBool_iff, instantiateNraProgram_sat, queryFormula_sat]

def queryWf {σ : RV.Vocabulary} {V : Type} (q : NraProgram σ V) : Bool :=
  wellFormedQ (queryFormula q)

theorem queryWf_iff {σ : RV.Vocabulary} {V : Type} (q : NraProgram σ V) :
    queryWf q = true ↔ (queryFormula q).AllWellFormed :=
  wellFormedQ_iff _

/-- Environment demand is computed from the same structural formula projection.
The machine depth and capacity policy lives in the shared CoreFormula model. -/
def queryDemand {σ : RV.Vocabulary} {V : Type}
    (demand : CoreFormula σ V → Nat) (q : NraProgram σ V) : Nat :=
  demand (queryFormula q)

private def application (term : Expr) (name : Name) (arity : Nat) : MetaM (Array Expr) := do
  let e := term.consumeMData
  unless e.isAppOfArity name arity do throwError "expected {name}, found {e}"
  return e.getAppArgs

private def same (a b : Expr) : MetaM Unit := do
  unless ← isDefEq a b do throwError "unexpected NRA projection {a}, expected {b}"

private structure Mapping where
  src : Name
  rust : String
  children : Nat
  interval : Bool := false

private def qfCases : List Mapping :=
  [⟨``QFPolyFormula.atom, "Atom", 0, false⟩,
   ⟨``QFPolyFormula.neg, "Neg", 1, false⟩,
   ⟨``QFPolyFormula.conj, "Conj", 2, false⟩,
   ⟨``QFPolyFormula.disj, "Disj", 2, false⟩]

private def queryCases : List Mapping :=
  [⟨``NraProgram.pureQF, "PureQF", 0, false⟩,
   ⟨``NraProgram.rel, "Rel", 0, false⟩, ⟨``NraProgram.tp, "Tp", 0, false⟩,
   ⟨``NraProgram.neg, "Neg", 1, false⟩,
   ⟨``NraProgram.conj, "Conj", 2, false⟩, ⟨``NraProgram.disj, "Disj", 2, false⟩,
   ⟨``NraProgram.exAdom, "ExAdom", 1, false⟩, ⟨``NraProgram.exR, "ExR", 1, false⟩,
   ⟨``NraProgram.prev, "Prev", 1, true⟩, ⟨``NraProgram.once, "Once", 1, true⟩,
   ⟨``NraProgram.since, "Since", 2, true⟩, ⟨``NraProgram.next, "Next", 1, true⟩,
   ⟨``NraProgram.eventually, "Eventually", 1, true⟩, ⟨``NraProgram.until, "Until", 2, true⟩]

private def emitArm (isQf : Bool) (eqn : Name) : MetaM (Name × String) := do
  let source := if isQf then ``qfFormula else ``queryFormula
  let rustType := if isQf then "QFPolyFormula" else "NraExecutableQuery"
  let rustName := if isQf then "nra_qf_formula_spec" else "nra_query_formula_spec"
  let info ← getConstInfo eqn
  forallTelescope info.type fun _ goal => do
    let eq ← application goal ``Eq 3
    let lhs ← application eq[1]! source 3
    let input := lhs[2]!
    let body := eq[2]!
    let some ctor := input.getAppFn.constName? | throwError "expected constructor {input}"
    let some case := (if isQf then qfCases else queryCases).find? (·.src == ctor)
      | throwError "unsupported NRA input constructor {ctor}"
    let patternHead := "        " ++ rustType ++ "::" ++ case.rust
    if ctor == ``NraProgram.pureQF then
      let inArgs ← application input ctor 3
      let out ← application body ``qfFormula 3
      same out[2]! inArgs[2]!
      return (ctor, patternHead ++ "(p) => nra_qf_formula_spec(p),")
    let outCtor := ``CoreFormula ++ Name.mkSimple ctor.getString!
    let implicitCount := if isQf then 1 else 2
    let inArgs := input.getAppArgs
    let inFields := inArgs.extract implicitCount inArgs.size
    let outArgs ← application body outCtor (inFields.size + 2)
    if case.children == 0 then
      for inputField in inFields, outputField in outArgs.extract 2 outArgs.size do
        same outputField inputField
      if ctor == ``NraProgram.rel then
        return (ctor, patternHead ++ " { rel, args } => CoreFormula::Rel { rel, args },")
      let name := if ctor == ``NraProgram.tp then "v" else "a"
      return (ctor, s!"{patternHead}({name}) => CoreFormula::{case.rust}({name}),")
    unless inFields.size == case.children + (if case.interval then 1 else 0) do
      throwError "unexpected fields for {ctor}"
    if case.interval then same outArgs[2]! inFields[0]!
    let base := if case.interval then 1 else 0
    for offset in [:case.children] do
      let ith := offset + base
      let sub ← application outArgs[ith + 2]! source 3
      same sub[2]! inFields[ith]!
    let leading := if case.interval then "iv, " else ""
    if case.children == 1 then
      return (ctor, s!"{patternHead}({leading}p) => CoreFormula::{case.rust}({leading}Box::new({rustName}(*p))),")
    let lines := [s!"{patternHead}({leading}p, q) => CoreFormula::{case.rust}(",
      s!"            {leading}Box::new({rustName}(*p)), Box::new({rustName}(*q)),", "        ),"]
    return (ctor, String.intercalate "\n" lines)

private def emitProjection (isQf : Bool) : MetaM Unit := do
  let source := if isQf then ``qfFormula else ``queryFormula
  let rustType := if isQf then "QFPolyFormula" else "NraExecutableQuery"
  let rustName := if isQf then "nra_qf_formula_spec" else "nra_query_formula_spec"
  let param := if isQf then "f" else "q"
  let some eqns ← getEqnsFor? source | throwError "missing equations for {source}"
  let rows ← eqns.toList.mapM (emitArm isQf)
  let .inductInfo decl ← getConstInfo (if isQf then ``QFPolyFormula else ``NraProgram)
    | throwError "expected NRA inductive domain"
  let names := rows.map Prod.fst
  unless names.length == decl.ctors.length && names.Nodup && decl.ctors.all names.contains do
    throwError "incomplete NRA projection mapping"
  let code := String.intercalate "\n"
    ([s!"pub open spec fn {rustName}({param}: {rustType}) -> CoreFormula",
      s!"    decreases {param},", "{", "    match " ++ param ++ " {"] ++
      rows.map Prod.snd ++ ["    }", "}"])
  LeanVerus.emit "nra_compiler" "" rustName "spec" source.toString code

private def projectionFreeArm (eqn : Name) : MetaM (Name × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    let eq ← application goal ``Eq 3
    let args ← application eq[1]! ``projectionFree 3
    let input := args[2]!
    let some ctor := input.getAppFn.constName? | throwError "expected query constructor"
    let some m := queryCases.find? (·.src == ctor) | throwError "unsupported query {ctor}"
    let head := "        NraExecutableQuery::" ++ m.rust
    if m.children == 0 || ctor == ``NraProgram.exR then
      let noBinder := ctor != ``NraProgram.exR
      same eq[2]! (toExpr noBinder)
      let fields := if ctor == ``NraProgram.rel then " { .. }" else "(_)"
      return (ctor, head ++ fields ++ " => " ++ toString noBinder ++ ",")
    let recArgs ← if m.children == 2 then application eq[2]! ``Bool.and 2 else pure #[eq[2]!]
    let base := if m.interval then 3 else 2
    for sub in recArgs, k in [:m.children] do
      let actual ← application sub ``projectionFree 3
      same actual[2]! input.getAppArgs[base + k]!
    let first := head ++ (if m.interval then "(_, " else "(")
    return (ctor, first ++ if m.children == 1 then "p) => nra_no_real_projection(*p),"
      else "p, q) => nra_no_real_projection(*p) && nra_no_real_projection(*q),")

private def emitProjectionFree : MetaM Unit := do
  let some eqns ← getEqnsFor? ``projectionFree | throwError "missing projectionFree equations"
  let rows ← eqns.toList.mapM projectionFreeArm
  let names := rows.map Prod.fst
  unless names.length == queryCases.length && names.Nodup && queryCases.all (fun c => names.contains c.src) do
    throwError "incomplete projection dispatch"
  LeanVerus.emit "nra_compiler" "" "nra_no_real_projection" "spec" (``projectionFree).toString
    (String.intercalate "\n" (["pub(crate) open spec fn nra_no_real_projection(q: NraExecutableQuery) -> bool",
      "    decreases q,", "{", "    match q {"] ++ rows.map Prod.snd ++ ["    }", "}"]))

private def emitAdapters : MetaM Unit := do
  let some wf := (← getConstInfo ``queryWf).value? | throwError "missing NRA well-formedness"
  lambdaTelescope wf fun xs body => do
    unless xs.size == 3 do throwError "unexpected representation inputs"
    let check ← application body ``wellFormedQ 3
    same check[2]! (mkAppN (mkConst ``queryFormula) xs)
  let some demand := (← getConstInfo ``queryDemand).value? | throwError "missing NRA environment projection"
  lambdaTelescope demand fun xs body => do
    unless xs.size == 4 && body.getAppFn == xs[2]! && body.getAppNumArgs == 1 do
      throwError "unexpected NRA environment projection {body}"
    same body.getAppArgs[0]! (mkApp3 (mkConst ``queryFormula) xs[0]! xs[1]! xs[3]!)
  LeanVerus.emit "nra_compiler" "" "nra_query_wf_spec" "spec" (``queryWf_iff).toString
    "pub open spec fn nra_query_wf_spec(q: NraExecutableQuery) -> bool {\n    core_formula_all_wf_spec(nra_query_formula_spec(q))\n}"
  LeanVerus.emit "nra_compiler" "" "nra_query_is_wf" "exec" (``queryWf_iff).toString
    "pub fn nra_query_is_wf(q: &NraExecutableQuery) -> (b: bool)
    ensures
        b == nra_query_wf_spec(*q),"
  LeanVerus.emit "nra_compiler" "" "nra_query_min_env_spec" "spec" (``queryDemand).toString
    "pub open spec fn nra_query_min_env_spec(q: NraExecutableQuery) -> nat {\n    core_formula_min_env_spec(nra_query_formula_spec(q))\n}"

private def emitEvaluation : MetaM Unit := do
  forallTelescope (← getConstInfo ``evalNraPlan_slice).type fun xs goal => do
    unless xs.size == 6 do throwError "unexpected NRA evaluation theorem inputs"
    let iffArgs ← application goal ``Iff 2
    let eq ← application iffArgs[0]! ``Eq 3
    let eval ← application eq[1]! ``evalNraPlan 6
    unless eval == xs do throwError "unexpected NRA evaluation arguments"
    same eq[2]! (mkConst ``Bool.true)
    let sat ← application iffArgs[1]! ``CoreFormula.sat 6
    let slice ← application sat[2]! ``sliceTrace 7
    let anchor ← application sat[3]! ``sliceIndex 7
    same slice[1]! xs[3]!
    same anchor[1]! xs[3]!
    same slice[2]! xs[4]!
    same anchor[2]! xs[4]!
    let past := mkApp3 (mkConst ``NraCTRAPlan.past) xs[0]! xs[1]! xs[2]!
    let future := mkApp3 (mkConst ``NraCTRAPlan.future) xs[0]! xs[1]! xs[2]!
    same slice[3]! past
    same slice[4]! future
    same anchor[3]! past
    same anchor[4]! future
    same sat[4]! xs[5]!
    let projected ← application sat[5]! ``queryFormula 3
    let planBody ← application projected[2]! ``NraCTRAPlan.body 3
    same planBody[2]! xs[2]!
  let sig (name ty : String) := [
    "pub open spec fn " ++ name ++ "(", "    " ++ ty ++ ",", "    trace: IndexedTrace,",
    "    i: usize,", "    env: Seq<ExactRat>,", ") -> bool {"]
  let formula := sig "eval_nra_spec" "f: CoreFormula" ++ ["    eval_lra_spec(f, trace, i, env)", "}"]
  let plan := sig "eval_nra_plan_spec" "plan: NraCTRAPlan" ++ [
    "    exists|lo: int, hi: int|",
    "        #[trigger] window_bounds(trace.ts_spec(), i as int, plan.past_spec(), plan.future_spec(), lo, hi)",
    "        && eval_lra_formula_bounds(",
    "            lra_formula_view(nra_query_formula_spec(plan.body_spec())),",
    "            trace, i as int, core_lra_real_env(env), lo, hi,", "        )", "}"]
  LeanVerus.emit "nra_compiler" "" "eval_nra_spec" "spec" (``CoreFormula.sat).toString
    (String.intercalate "\n" formula)
  LeanVerus.emit "nra_compiler" "" "eval_nra_plan_spec" "spec" (``evalNraPlan_slice).toString
    (String.intercalate "\n" plan)

/-- Rust success adds a plan representation check and requires equality of
saturated environment demand. This interface does not assert that a Rust
compiler result is produced by Lean's compiler. -/
def compileObservation (shape : Prop) (sourceDemand planDemand : Nat)
    (semantics : Prop) : Prop :=
  shape ∧ planDemand = sourceDemand ∧ semantics

/-- Rust currently makes no claim about which rejected formulas reach a
particular compiler error. Only successful compilation exposes its witness. -/
def compileResultObservation {Plan : Type} (shape : Plan → Prop)
    (sourceDemand : Nat) (planDemand : Plan → Nat) (semantics : Plan → Prop) :
    Except Unit Plan → Prop
  | .ok plan => compileObservation (shape plan) sourceDemand (planDemand plan) (semantics plan)
  | .error _ => True

/-- Finite environments, representation validity, and error mapping are
properties of the Rust checked interface rather than of Lean's total
real-valued valuation. In particular this records the required dispatch,
without proving the Rust evaluator or its stack machine correct. -/
def checkedObservation (planValid traceValid envValid : Prop)
    (anchor traceLen available demand : Nat) (result : Except Unit Bool) (expected : Bool) : Prop :=
  (planValid ∧ traceValid ∧ anchor < traceLen ∧ envValid ∧ available ≥ demand →
    result = .ok expected) ∧
  (planValid ∧ traceValid ∧ anchor < traceLen ∧ envValid ∧ available < demand →
    result = .error ())

private def checkCompiledSemantics : MetaM Unit := do
  forallTelescope (← getConstInfo ``compileNRA_sound).type fun xs goal => do
    unless xs.size == 8 do throwError "unexpected NRA compiler theorem inputs"
    let success ← application (← inferType xs[4]!) ``Eq 3
    let compiled ← application success[1]! ``compileNRA 3
    for actual in compiled, expected in xs.extract 0 3 do
      same actual expected
    let ok ← application success[2]! ``Except.ok 3
    same ok[2]! xs[3]!
    let iffArgs ← application goal ``Iff 2
    let truth ← application iffArgs[0]! ``Eq 3
    same truth[2]! (mkConst ``Bool.true)
    let eval ← application truth[1]! ``evalNraPlan 6
    let sat ← application iffArgs[1]! ``CoreFormula.sat 6
    for actual in eval, expected in #[xs[0]!, xs[1]!, xs[3]!, xs[5]!, xs[6]!, xs[7]!] do
      same actual expected
    for actual in sat, expected in #[xs[0]!, xs[1]!, xs[5]!, xs[6]!, xs[7]!, xs[2]!] do
      same actual expected

private def emitCompile : MetaM Unit := do
  checkCompiledSemantics
  let .defnInfo info ← getConstInfo ``compileObservation | throwError "missing compile observation"
  lambdaTelescope info.value fun xs goal => do
    unless xs.size == 4 do throwError "unexpected compile observation parameters"
    let lhs ← application goal ``And 2
    let rhs ← application lhs[1]! ``And 2
    same lhs[0]! xs[0]!
    same rhs[0]! (← mkEq xs[2]! xs[1]!)
    same rhs[1]! xs[3]!
  let planTy := mkConst ``Nat
  withLocalDeclD `shape (.forallE `_ planTy (mkSort .zero) .default) fun shape =>
    withLocalDeclD `sourceDemand planTy fun sourceDemand =>
    withLocalDeclD `planDemand (.forallE `_ planTy planTy .default) fun planDemand =>
    withLocalDeclD `semantics (.forallE `_ planTy (mkSort .zero) .default) fun semantics =>
    withLocalDeclD `plan planTy fun plan =>
    withLocalDeclD `failure (mkConst ``Unit) fun failure => do
      let inputs := #[planTy, shape, sourceDemand, planDemand, semantics]
      let ok ← mkAppOptM ``Except.ok #[some (mkConst ``Unit), some planTy, some plan]
      let error ← mkAppOptM ``Except.error #[some (mkConst ``Unit), some planTy, some failure]
      let observe (x : Expr) := mkAppN (mkConst ``compileResultObservation) (inputs.push x)
      same (observe ok) (mkAppN (mkConst ``compileObservation)
        #[mkApp shape plan, sourceDemand, mkApp planDemand plan, mkApp semantics plan])
      same (observe error) (mkConst ``True)
  LeanVerus.emit "nra_compiler" "" "compile_nra" "exec" (``compileNRA_sound).toString
    (String.intercalate "\n" [
      "pub fn compile_nra(f: &CoreFormula) -> (res: Result<NraCTRAPlan, CompileError>)",
      "    ensures",
      "        match res {",
      "            Ok(plan) => plan.wf()",
      "                && nra_query_min_env_spec(plan.body_spec()) == core_formula_min_env_spec(*f)",
      "                && (forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|",
      "                    t.wf_spec()",
      "                        && i < t.ts_spec().len()",
      "                        && env_rat_wf(env)",
      "                        && (env.len() as nat) >= core_formula_min_env_spec(*f)",
      "                    ==> #[trigger] eval_nra_plan_spec(plan, t, i, env) == eval_nra_spec(*f, t, i, env)),",
      "            Err(_) => true,",
      "        },"])

private def externalEval : MetaM Unit := do
  let .defnInfo info ← getConstInfo ``checkedObservation | throwError "missing checked evaluation observation"
  lambdaTelescope info.value fun xs goal => do
    unless xs.size == 9 do throwError "unexpected checked observation parameters"
    let sides ← application goal ``And 2
    let short := ← mkLT xs[5]! xs[6]!
    let enough := ← mkLE xs[6]! xs[5]!
    let inTrace := ← mkLT xs[3]! xs[4]!
    let check (branch relation outcome : Expr) := do
      let .forallE _ pre post _ := branch | throwError "expected guarded evaluation result"
      let antecedents ← application pre ``And 2
      let remainder ← application antecedents[1]! ``And 2
      let bounds ← application remainder[1]! ``And 2
      let env ← application bounds[1]! ``And 2
      same antecedents[0]! xs[0]!
      same remainder[0]! xs[1]!
      same bounds[0]! inTrace
      same env[0]! xs[2]!
      same env[1]! relation
      same post (← mkEq xs[7]! outcome)
    let ok ← mkAppOptM ``Except.ok #[some (mkConst ``Unit), some (mkConst ``Bool), some xs[8]!]
    check sides[0]! enough ok
    let error ← mkAppOptM ``Except.error #[some (mkConst ``Unit), some (mkConst ``Bool), some (mkConst ``Unit.unit)]
    check sides[1]! short error
  -- Validation and window selection have already run in the checked caller.
  -- The residual algorithm has the full-window query semantics.
  LeanVerus.emit "nra_compiler" "" "eval_nra_real_projection" "exec" (``queryFormula_sat).toString
    (String.intercalate "\n" [
      "pub(crate) fn eval_nra_real_projection(",
      "    plan: &NraCTRAPlan,",
      "    window: &IndexedTrace,",
      "    adom: &[ExactRat],",
      "    local: usize,",
      "    env: &[ExactRat],",
      "    Ghost(source): Ghost<IndexedTrace>,",
      "    Ghost(source_anchor): Ghost<usize>,",
      ") -> (out: Result<bool, NraEvalError>)",
      "    requires",
      "        plan.wf(), window.wf_spec(), local < window.ts_spec().len(),",
      "        source.wf_spec(), source_anchor < source.ts_spec().len(),",
      "        eval_nra_spec(nra_query_formula_spec(plan.body_spec()), *window, local, env@)",
      "            == eval_nra_plan_spec(*plan, source, source_anchor, env@),",
      "        env_rat_wf(env@), env@.len() >= nra_query_min_env_spec(plan.body_spec()),",
      "        env_rat_wf(adom@),",
      "        forall|k:int| 0<=k<adom@.len() ==>",
      "            crate::trace::trace_active_domain_contains(*window,(#[trigger] adom@[k]).view_rat()),",
      "        forall|r:(int,int)| crate::num::rat_wf(r) && #[trigger] crate::trace::trace_active_domain_contains(*window,r) ==>",
      "            exists|k:int| 0<=k<adom@.len() && crate::num::rat_eq((#[trigger] adom@[k]).view_rat(),r),",
      "        !nra_no_real_projection(plan.body_spec()),",
      "    ensures out == Ok(eval_nra_spec(nra_query_formula_spec(plan.body_spec()), *window, local, env@)),"])
  LeanVerus.emit "nra_compiler" "" "eval_nra_plan" "exec" (``evalNraPlan_slice).toString
    (String.intercalate "\n" [
      "pub fn eval_nra_plan(",
      "    plan: &NraCTRAPlan,",
      "    trace: &IndexedTrace,",
      "    anchor: usize,",
      "    env: &[ExactRat],",
      ") -> (res: Result<bool, NraEvalError>)",
      "    ensures",
      "        (plan.wf()",
      "            && trace.wf_spec()",
      "            && anchor < trace.ts_spec().len()",
      "            && env_rat_wf(env@)",
      "            && (env@.len() as nat) >= nra_query_min_env_spec(plan.body_spec()))",
      "            ==> res == Ok(eval_nra_plan_spec(*plan, *trace, anchor, env@)),",
      "        (plan.wf()",
      "            && trace.wf_spec()",
      "            && anchor < trace.ts_spec().len()",
      "            && env_rat_wf(env@)",
      "            && (env@.len() as nat) < nra_query_min_env_spec(plan.body_spec()))",
      "            ==> res == Err(NraEvalError::MalformedEnv),"])

/-- The arithmetic atom demand is the maximum of the demands of its operands. -/
def atomDemand (cap depth : Nat) (lhs rhs : LeanVerus.RealEnv.Polynomial) : Nat :=
  max (lhs.need cap depth) (rhs.need cap depth)

/-- Quantifier-free NRA queries use the same formula demand representation. -/
def qfDemand {σ : RV.Vocabulary} {V : Type}
    (demand : CoreFormula σ V → Nat) (q : QFPolyFormula V) : Nat :=
  demand (qfFormula q)

private def emitRuntimeDemand : MetaM Unit := do
  let .defnInfo atom ← getConstInfo ``atomDemand | throwError "missing NRA arithmetic demand"
  lambdaTelescope atom.value fun xs rhs => do
    unless xs.size == 4 do throwError "unexpected arithmetic demand parameters"
    let need (p : Expr) := mkApp3 (mkConst ``LeanVerus.RealEnv.Polynomial.need) xs[0]! xs[1]! p
    same rhs (← mkAppM ``Max.max #[need xs[2]!, need xs[3]!])
  let .defnInfo qf ← getConstInfo ``qfDemand | throwError "missing NRA QF demand"
  lambdaTelescope qf.value fun xs rhs => do
    unless xs.size == 4 && rhs.getAppFn == xs[2]! && rhs.getAppNumArgs == 1 do
      throwError "unexpected QF demand projection"
    same rhs.getAppArgs[0]! (mkApp3 (mkConst ``qfFormula) xs[0]! xs[1]! xs[3]!)
  LeanVerus.emit "formula" "" "var_req_at_depth" "exec" (``LeanVerus.RealEnv.varNeed).toString
    (String.intercalate "\n" [
      "pub(crate) fn var_req_at_depth(v: VarId, depth: u128) -> (req: usize)",
      "    ensures",
      "        req == lra_var_need(v as int, depth as nat, usize::MAX as nat),"])
  LeanVerus.emit "formula" "Poly" "min_env_len_at_u128" "exec" (``LeanVerus.RealEnv.Polynomial.need).toString
    (String.intercalate "\n" [
      "pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> (need: usize)",
      "    ensures",
      "        need == lra_poly_need(lra_poly_view(*self), depth as nat, usize::MAX as nat),"])
  LeanVerus.emit "formula" "ArithAtom" "min_env_len_at_u128" "exec" (``atomDemand).toString
    (String.intercalate "\n" [
      "pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> (need: usize)",
      "    ensures",
      "        need == lra_need_max(",
      "            lra_poly_need(lra_poly_view(self.lhs), depth as nat, usize::MAX as nat),",
      "            lra_poly_need(lra_poly_view(self.rhs), depth as nat, usize::MAX as nat),",
      "        ),"])
  LeanVerus.emit "nra_compiler" "QFPolyFormula" "min_env_len_at_u128" "exec" (``qfDemand).toString
    (String.intercalate "\n" [
      "pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> (need: usize)",
      "    ensures",
      "        need == lra_eval_tree_need(",
      "            lra_formula_eval_tree(lra_formula_view(nra_qf_formula_spec(*self))),",
      "            depth as nat, usize::MAX as nat,",
      "        ),"])
  LeanVerus.emit "nra_compiler" "NraExecutableQuery" "min_env_len" "exec" (``queryDemand).toString
    (String.intercalate "\n" [
      "pub fn min_env_len(&self) -> (need: usize)",
      "    ensures",
      "        need == nra_query_min_env_spec(*self),"])

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``projectionFree_eq, ``qfFormula_sat, ``queryFormula_sat, ``queryWf_iff, ``evalNraPlan_slice, ``compileNRA_sound, ``CRV.horizon_locality] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitProjection true
  emitProjection false
  emitProjectionFree
  emitAdapters
  emitEvaluation
  emitCompile
  externalEval
  emitRuntimeDemand
  LeanVerus.emit "nra_compiler" "" "clone_poly" "exec" (``RV.Poly).toString
    "pub(crate) fn clone_poly(p: &Poly) -> (out: Poly)
    ensures out == *p,"
  LeanVerus.emit "locality" "" "lemma_core_formula_window_local" "proof"
    (``CRV.horizon_locality).toString
    "pub(crate) proof fn lemma_core_formula_window_local(
    f: CoreFormula, t: IndexedTrace, i: usize, env: Seq<ExactRat>,
    past: ExactRat, future: ExactRat, lo: int, hi: int,
)
    requires
        core_formula_all_wf_spec(f),
        crate::lra_rqc_philly::core_formula_guarded_adom_spec(f),
        t.wf_spec(), i < t.ts_spec().len(), past.wf(), future.wf(),
        lra_formula_horizon(lra_formula_view(f)) ==
            (Some(lra_rat_value(past.view_rat())), Some(lra_rat_value(future.view_rat()))),
        window_bounds(t.ts_spec(), i as int, past, future, lo, hi),
    ensures
        eval_lra_formula_bounds(lra_formula_view(f), t, i as int, core_lra_real_env(env), lo, hi)
            == eval_lra_spec(f, t, i, env),"
  LeanVerus.emit "locality" "" "lemma_core_horizon" "proof" (``CRV.horizon).toString
    "pub(crate) proof fn lemma_core_horizon(f: CoreFormula, dm: ExactRat, dp: ExactRat)
    requires
        core_formula_all_wf_spec(f), dm.wf(), dp.wf(),
        lra_formula_horizon(lra_formula_view(f)) ==
            (Some(lra_rat_value(dm.view_rat())), Some(lra_rat_value(dp.view_rat()))),
    ensures rat_le(rat_zero(),dm.view_rat()), rat_le(rat_zero(),dp.view_rat()),"


private theorem rational_order_model {a b : LeanVerus.Numeric.Pair}
    (ha : LeanVerus.Numeric.rat_wf a) (hb : LeanVerus.Numeric.rat_wf b) :
    (LeanVerus.Numeric.rat_le a b ↔ (LeanVerus.Numeric.value a : ℝ) ≤ LeanVerus.Numeric.value b) ∧
    (LeanVerus.Numeric.rat_lt a b ↔ (LeanVerus.Numeric.value a : ℝ) < LeanVerus.Numeric.value b) ∧
    (LeanVerus.Numeric.rat_eq a b ↔ (LeanVerus.Numeric.value a : ℝ) = LeanVerus.Numeric.value b) := by
  constructor
  · rw [LeanVerus.Numeric.rat_le_iff ha hb]
    exact Rat.cast_le.symm
  constructor
  · rw [LeanVerus.Numeric.rat_lt_iff ha hb]
    exact Rat.cast_lt.symm
  · rw [LeanVerus.Numeric.rat_eq_iff ha hb]
    exact Rat.cast_inj.symm

private theorem rational_shift_model {a b : LeanVerus.Numeric.Pair}
    (ha : LeanVerus.Numeric.rat_wf a) (hb : LeanVerus.Numeric.rat_wf b) :
    (LeanVerus.Numeric.value (LeanVerus.Numeric.rat_add a b) : ℝ) =
      LeanVerus.Numeric.value a + LeanVerus.Numeric.value b ∧
    (LeanVerus.Numeric.value (LeanVerus.Numeric.rat_sub a b) : ℝ) =
      LeanVerus.Numeric.value a - LeanVerus.Numeric.value b := by
  rw [LeanVerus.Numeric.value_add ha hb, LeanVerus.Numeric.value_sub ha hb]
  push_cast
  exact ⟨rfl, rfl⟩

private theorem rational_product_model {a b : LeanVerus.Numeric.Pair}
    (ha : LeanVerus.Numeric.rat_wf a) (hb : LeanVerus.Numeric.rat_wf b) :
    (LeanVerus.Numeric.value (LeanVerus.Numeric.rat_mul a b) : ℝ) =
      LeanVerus.Numeric.value a * LeanVerus.Numeric.value b ∧
    (LeanVerus.Numeric.value (LeanVerus.Numeric.rat_add a b) : ℝ) =
      LeanVerus.Numeric.value a + LeanVerus.Numeric.value b := by
  rw [LeanVerus.Numeric.value_mul, LeanVerus.Numeric.value_add ha hb]
  push_cast
  exact ⟨rfl, rfl⟩

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``CRV.polyEvalQ_cast, ``CRV.arithAtomEvalQ_iff, ``rational_order_model,
      ``rational_shift_model, ``rational_product_model] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  LeanVerus.emit "formula" "" "poly_eval_model" "spec" (``CRV.polyEvalQ_cast).toString
    "pub(crate) open spec fn poly_eval_model(p: Poly, env: Seq<ExactRat>) -> Option<real> {
    crate::compiler::lra_real_poly_eval(lra_poly_view(p), crate::compiler::core_lra_real_env(env))
}"
  LeanVerus.emit "formula" "Poly" "eval_rat_wf" "exec" (``CRV.polyEvalQ_cast).toString
    "pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> (out: Option<ExactRat>)
        requires lra_poly_wf(lra_poly_view(*self)), crate::compiler::env_rat_wf(env@),
        ensures
            match out {
                Some(q) => q.wf() && poly_eval_model(*self, env@) == Some(lra_rat_value(q.view_rat())),
                None => poly_eval_model(*self, env@).is_none(),
            },"
  LeanVerus.emit "formula" "ArithAtom" "eval_rat_wf" "exec" (``CRV.arithAtomEvalQ_iff).toString
    "pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> (out: Option<bool>)
        requires
            lra_poly_wf(lra_poly_view(self.lhs)), lra_poly_wf(lra_poly_view(self.rhs)),
            crate::compiler::env_rat_wf(env@),
        ensures out == match (poly_eval_model(self.lhs, env@), poly_eval_model(self.rhs, env@)) {
            (Some(l), Some(r)) => Some(crate::compiler::lra_real_cmp(self.op, l, r)),
            _ => None,
        },"
  LeanVerus.emit "locality" "" "lemma_real_fraction_order" "proof" (``rational_order_model).toString
    "pub(crate) proof fn lemma_real_fraction_order(a: (int, int), b: (int, int))
    requires a.1 > 0, b.1 > 0,
    ensures
        rat_le(a,b) == (lra_rat_value(a) <= lra_rat_value(b)),
        rat_lt(a,b) == (lra_rat_value(a) < lra_rat_value(b)),
        rat_eq(a,b) == (lra_rat_value(a) == lra_rat_value(b)),"
  LeanVerus.emit "locality" "" "lemma_time_shift" "proof" (``rational_shift_model).toString
    "pub(crate) proof fn lemma_time_shift(a: (int,int), d: (int,int))
    requires a.1 > 0, d.1 > 0,
    ensures
        rat_add(a,d).1 > 0, rat_sub(a,d).1 > 0,
        lra_rat_value(rat_add(a,d)) == lra_rat_value(a) + lra_rat_value(d),
        lra_rat_value(rat_sub(a,d)) == lra_rat_value(a) - lra_rat_value(d),"
  LeanVerus.emit "nra_interval_filter" "" "lemma_fraction_arith" "proof" (``rational_product_model).toString
    "pub(crate) proof fn lemma_fraction_arith(a: (int,int), b: (int,int))
    requires a.1 > 0, b.1 > 0,
    ensures
        rat_mul(a,b).1 > 0, rat_add(a,b).1 > 0,
        lra_rat_value(rat_mul(a,b)) == lra_rat_value(a) * lra_rat_value(b),
        lra_rat_value(rat_add(a,b)) == lra_rat_value(a) + lra_rat_value(b),"

run_meta do
  let src := ``CRV.QFPolyFormula.evalQ_iff
  for ax in ← Lean.collectAxioms src do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in {src}"
  LeanVerus.emit "nra_compiler" "" "nra_qf_eval_model" "spec" src.toString
    "pub(crate) open spec fn nra_qf_eval_model(f: QFPolyFormula, env: Seq<ExactRat>) -> Option<bool>
    decreases f,
{
    match f {
        QFPolyFormula::Atom(a) => match (crate::formula::poly_eval_model(a.lhs, env), crate::formula::poly_eval_model(a.rhs, env)) {
            (Some(l), Some(r)) => Some(crate::compiler::lra_real_cmp(a.op, l, r)),
            _ => None,
        },
        QFPolyFormula::Neg(p) => match nra_qf_eval_model(*p, env) {
            Some(b) => Some(!b), None => None,
        },
        QFPolyFormula::Conj(p, q) => match nra_qf_eval_model(*p, env) {
            Some(true) => nra_qf_eval_model(*q, env), val => val,
        },
        QFPolyFormula::Disj(p, q) => match nra_qf_eval_model(*p, env) {
            Some(false) => nra_qf_eval_model(*q, env), val => val,
        },
    }
}"
  LeanVerus.emit "nra_compiler" "QFPolyFormula" "eval_rat_wf" "exec" src.toString
    "pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> (out: Option<bool>)
        requires
            crate::lra_rqc_philly::lra_formula_wf(lra_formula_view(nra_qf_formula_spec(*self))),
            env_rat_wf(env@),
        ensures out == nra_qf_eval_model(*self, env@),"

run_meta do
  let src := ``CRV.evalParam_ofPolyOption
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms src do
    unless allowed.contains ax do
      throwError "unexpected axiom {ax} in {src}"
  forallTelescope (← getConstInfo src).type fun args body => do
    unless args.size == 4 && body.isAppOfArity ``Eq 3 do
      throwError "univariate interpretation shape changed in {src}"
    let pieces := body.getAppArgs
    let expectedLeft ← mkAppM ``CRV.evalParam #[args[1]!, args[2]!, ← mkAppM ``CRV.ofPolyOption #[args[3]!]]
    let expectedEnv ← mkAppM ``RV.extend #[args[1]!, args[2]!]
    let expectedRight ← mkAppM ``RV.Poly.eval #[expectedEnv, args[3]!]
    unless (← isDefEq pieces[1]! expectedLeft) && (← isDefEq pieces[2]! expectedRight) do
      throwError "univariate interpretation changed in {src}"
  LeanVerus.emit "nra_rqc" "" "checked_univariate" "exec" src.toString
    "pub(crate) fn checked_univariate(p: &crate::formula::Poly) -> (out: Option<UniPolyRat>)
    requires crate::lra_rqc_philly::lra_poly_wf(crate::lra_rqc_philly::lra_poly_view(*p)),
    ensures
        out.is_some() ==> crate::compiler::env_rat_wf(out.unwrap().coeffs@),
        out.is_some() ==> forall|z: real| #[trigger]
            crate::compiler::lra_real_poly_eval(crate::lra_rqc_philly::lra_poly_view(*p), Seq::empty().push(z))
                == Some(nra_eval_poly_spec(out.unwrap().coeffs@, z)),"

end LeanVerus.NraPlan
