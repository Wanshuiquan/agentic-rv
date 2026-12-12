import Emit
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

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``qfFormula_sat, ``queryFormula_sat, ``queryWf_iff, ``evalNraPlan_slice] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitProjection true
  emitProjection false
  emitAdapters
  emitEvaluation

end LeanVerus.NraPlan
