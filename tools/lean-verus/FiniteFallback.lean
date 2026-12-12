import Emit
import CrvBlock6.CertifiedIntervalFilter

open Lean Meta

namespace LeanVerus.FiniteFallback

open CRV

/-!
The verified Rust interface consumes sound filter verdicts and reports invalid
batch lengths as an error. The Lean filter computes its verdicts internally.
The adapters below expose the consumed verdicts. The bridge theorems identify
the result on verdicts produced by the Lean filter.
-/

def verdictSound (φ : BoolNRA) : FilterVerdict → Prop
  | .definiteTrue => nraDecide1 φ = true
  | .definiteFalse => nraDecide1 φ = false
  | .unknown => True

def resolve (φ : BoolNRA) : FilterVerdict → Bool
  | .definiteTrue => true
  | .definiteFalse => false
  | .unknown => nraDecide1 φ

def resolveBatch (phis : List BoolNRA) (vs : List FilterVerdict) : Option (List Bool) :=
  if phis.length = vs.length then
    some ((phis.zip vs).map (fun (φ, v) => resolve φ v))
  else
    none

theorem resolve_matches_filter (ops : OutwardIntervalOps) (grid : List RatInterval) (φ : BoolNRA) :
    resolve φ (filterBoolNRA ops grid φ) = filterThenDecide ops grid φ := by
  cases h : filterBoolNRA ops grid φ <;> simp [resolve, filterThenDecide, h]

theorem filter_is_sound (ops : OutwardIntervalOps) (grid : List RatInterval) (φ : BoolNRA) :
    verdictSound φ (filterBoolNRA ops grid φ) := by
  cases h : filterBoolNRA ops grid φ
  · exact (nraDecide1_sound φ).2 (filter_definiteTrue_sound ops grid φ h)
  · have hn := filter_definiteFalse_sound ops grid φ h
    cases e : nraDecide1 φ with
    | false => exact e
    | true => exact (hn ((nraDecide1_sound φ).1 e)).elim
  · trivial

theorem resolve_sound (φ : BoolNRA) (verdict : FilterVerdict)
    (h : verdictSound φ verdict) : resolve φ verdict = nraDecide1 φ := by
  cases verdict <;> simp_all [verdictSound, resolve]

def pairedSound (phis : List BoolNRA) (vs : List FilterVerdict) : Prop :=
  ∀ i (hp : i < phis.length) (hv : i < vs.length), verdictSound phis[i] vs[i]

private theorem zip_map_eq_if_sound (phis : List BoolNRA) (vs : List FilterVerdict)
    (hLen : phis.length = vs.length) (hs : pairedSound phis vs) :
    (phis.zip vs).map (fun (φ, v) => resolve φ v) = phis.map nraDecide1 := by
  induction phis generalizing vs with
  | nil => cases vs <;> simp_all [pairedSound]
  | cons p ps ih =>
    cases vs with
    | nil => simp at hLen
    | cons v vs =>
      simp only [List.zip_cons_cons, List.map_cons]
      have head : verdictSound p v := hs 0 (by simp) (by simp)
      rw [resolve_sound _ _ head]
      simp only [List.cons.injEq, true_and]
      apply ih vs (by simpa using hLen)
      intro i hp hv
      exact hs (i + 1) (by simpa using hp) (by simpa using hv)

theorem resolveBatch_sound (phis : List BoolNRA) (verdicts : List FilterVerdict)
    (h : phis.length = verdicts.length → pairedSound phis verdicts) :
    resolveBatch phis verdicts =
      if phis.length = verdicts.length then some (phis.map nraDecide1) else none := by
  by_cases he : phis.length = verdicts.length
  · simp [resolveBatch, he, zip_map_eq_if_sound phis verdicts he (h he)]
  · simp [resolveBatch, he]

theorem resolveBatch_matches_filter (ops : OutwardIntervalOps) (grid : List RatInterval)
    (phis : List BoolNRA) :
    resolveBatch phis (phis.map (filterBoolNRA ops grid)) =
      some (filterBatchThenFallback ops grid phis) := by
  rw [resolveBatch_sound, filterBatchThenFallback_eq_map_nraDecide1]
  · simp
  · intro _ i hp hv
    simpa using filter_is_sound ops grid phis[i]

private def variants : List (Name × String) :=
  [(``FilterVerdict.definiteTrue, "DefiniteTrue"),
   (``FilterVerdict.definiteFalse, "DefiniteFalse"),
   (``FilterVerdict.unknown, "Unknown")]

private def checkVariants : MetaM Unit := do
  let .inductInfo info ← getConstInfo ``FilterVerdict
    | throwError "expected FilterVerdict inductive type"
  let names := variants.map Prod.fst
  unless names.length == info.ctors.length && names.Nodup && info.ctors.all names.contains &&
      (variants.map Prod.snd).Nodup do
    throwError "incomplete filter verdict mapping"
  for ctor in info.ctors do
    let .ctorInfo info ← getConstInfo ctor
      | throwError "expected FilterVerdict constructor"
    unless info.numFields == 0 do
      throwError "expected nullary FilterVerdict constructors"

private def nraDecision (phi : Expr) (expression : Expr) : MetaM String := do
  unless expression == mkApp (mkConst ``nraDecide1) phi do
    throwError "expected original Lean NRA decision, found {expression}"
  return "nra_decide_1_spec(phi)"

private def resolveExpression (phi : Expr) (expression : Expr) : MetaM String := do
  if expression.isConstOf ``Bool.true then
    return "true"
  if expression.isConstOf ``Bool.false then
    return "false"
  nraDecision phi expression

private def soundExpression (phi : Expr) (expression : Expr) : MetaM String := do
  if expression.isConstOf ``True then
    return "true"
  if expression.isAppOfArity ``Eq 3 then
    let args := expression.getAppArgs
    let decision ← nraDecision phi args[1]!
    if args[2]!.isConstOf ``Bool.true then
      return decision
    if args[2]!.isConstOf ``Bool.false then
      return "!" ++ decision
  throwError "unsupported filter soundness condition {expression}"

private def caseTable (phi : Expr) (src : Name) (translate : Expr → MetaM String)
    (indent : String) : MetaM String := do
  let cases ← variants.mapM fun (ctor, rustName) => do
    let value ← unfoldDefinition (mkApp2 (mkConst src) phi (mkConst ctor))
    let body ← withTransparency .reducible (whnf value)
    let lowered ← translate body
    return indent ++ "    NraFilterVerdict::" ++ rustName ++ " => " ++ lowered ++ ","
  return "match v {\n" ++ String.intercalate "\n" cases ++ "\n" ++ indent ++ "}"

/-- OutwardIntervalOps is the abstract Lean backend. The checked Rust body
    constructs its own enclosure and must establish the same soundness
    relation for every well-formed representable grid. -/
private def emitFilter : MetaM Unit := do
  let source := ``filter_is_sound
  forallTelescope (← getConstInfo source).type fun xs body => do
    unless xs.size == 3 do throwError "expected filter backend, grid and formula"
    let output := mkApp3 (mkConst ``filterBoolNRA) xs[0]! xs[1]! xs[2]!
    unless body == mkApp2 (mkConst ``verdictSound) xs[2]! output do
      throwError "unexpected interval filter soundness theorem {body}"
    LeanVerus.emit "nra_interval_filter" "" "filter_bool_nra_software" "exec" source.toString
      (String.intercalate "\n" [
        "pub fn filter_bool_nra_software(",
        "    phi: &BoolNRA,",
        "    grid: &[(ExactRat, ExactRat)],",
        ") -> (res: Result<NraFilterVerdict, NraEvalError>)",
        "    ensures",
        "        (bool_nra_wf_spec(*phi) && grid_intervals_wf_spec(grid@)) ==> match res {",
        "            Ok(v) => filter_verdict_sound_spec(*phi, v),",
        "            Err(_) => false,",
        "        },"])

private def emitSingle : MetaM Unit := do
  checkVariants
  let source := ``resolve_sound
  forallTelescope (← getConstInfo source).type fun xs body => do
    unless xs.size == 3 && body.isAppOfArity ``Eq 3 do
      throwError "unsupported single verdict refinement theorem"
    let phi := xs[0]!
    let verdict := xs[1]!
    let hasProof ← inferType xs[2]!
    unless hasProof == mkApp2 (mkConst ``verdictSound) phi verdict do
      throwError "unsupported verdict precondition {hasProof}"
    let args := body.getAppArgs
    unless args[1]! == mkApp2 (mkConst ``resolve) phi verdict do
      throwError "unbound verdict result {body}"
    let result ← nraDecision phi args[2]!
    let ensures ← caseTable phi ``resolve (resolveExpression phi) "        "
    let valid ← caseTable phi ``verdictSound (soundExpression phi) "    "
    let proof := "pub proof fn lemma_filter_sound_fallback_eq_decide(phi: BoolNRA, v: NraFilterVerdict)\n" ++
      "    requires\n        filter_verdict_sound_spec(phi, v),\n" ++
      "    ensures\n        (" ++ ensures ++ ") == " ++ result ++ ","
    let spec := "pub open spec fn filter_verdict_sound_spec(phi: BoolNRA, v: NraFilterVerdict) -> bool {\n    " ++
      valid ++ "\n}"
    let exec := "pub fn resolve_nra_filter_with_fallback(\n" ++
      "    phi: &BoolNRA,\n    verdict: NraFilterVerdict,\n) -> (res: Result<bool, NraEvalError>)\n" ++
      "    requires\n        bool_nra_wf_spec(*phi),\n        filter_verdict_sound_spec(*phi, verdict),\n" ++
      "    ensures\n        res == Ok(" ++ result.replace "(phi)" "(*phi)" ++ "),"
    LeanVerus.emit "nra_interval_filter" "" "filter_verdict_sound_spec" "spec" (``verdictSound).toString spec
    LeanVerus.emit "nra_interval_filter" "" "lemma_filter_sound_fallback_eq_decide" "proof" source.toString proof
    LeanVerus.emit "nra_interval_filter" "" "resolve_nra_filter_with_fallback" "exec" source.toString exec

/-- The expected Lean return model fixes the shape of the Rust lowering.
`none` is represented by `InvalidPlan`, and `some` is represented by a vector
of length equal to the input with a pointwise equality contract. -/
private def batchResult (phis : List BoolNRA) (vs : List FilterVerdict) : Option (List Bool) :=
  if phis.length = vs.length then some (phis.map nraDecide1) else none

private def batchPrecondition (phis : List BoolNRA) (vs : List FilterVerdict) : Prop :=
  phis.length = vs.length → pairedSound phis vs

private def emitBatch : MetaM Unit := do
  let source := ``resolveBatch_sound
  forallTelescope (← getConstInfo source).type fun xs body => do
    unless xs.size == 3 && body.isAppOfArity ``Eq 3 do
      throwError "unsupported batch verdict refinement theorem"
    let args := body.getAppArgs
    let phis := xs[0]!
    let verdicts := xs[1]!
    let expectedPre := mkApp2 (mkConst ``batchPrecondition) phis verdicts
    let expectedResult := mkApp2 (mkConst ``batchResult) phis verdicts
    unless args[1]! == mkApp2 (mkConst ``resolveBatch) phis verdicts do
      throwError "unbound batch result {body}"
    unless (← isDefEq (← inferType xs[2]!) expectedPre) &&
        (← isDefEq args[2]! expectedResult) do
      throwError "unsupported batch verdict precondition or result"
    let code := "pub fn resolve_nra_batch_with_fallback(\n" ++
      "    phis: &[BoolNRA],\n    verdicts: &[NraFilterVerdict],\n) -> (res: Result<Vec<bool>, NraEvalError>)\n" ++
      "    requires\n" ++
      "        phis@.len() == verdicts@.len() ==> forall|i: int| 0 <= i < phis@.len() ==> {\n" ++
      "            let phi = #[trigger] phis@[i];\n" ++
      "            bool_nra_wf_spec(phi) && filter_verdict_sound_spec(phi, verdicts@[i])\n        },\n" ++
      "    ensures\n" ++
      "        phis@.len() != verdicts@.len() ==> res == Err(NraEvalError::InvalidPlan),\n" ++
      "        phis@.len() == verdicts@.len() ==> match res {\n" ++
      "            Ok(out) => out@.len() == phis@.len()\n" ++
      "                && forall|i: int| 0 <= i < phis@.len() ==>\n" ++
      "                    (#[trigger] out@[i]) == nra_decide_1_spec(phis@[i]),\n" ++
      "            Err(_) => false,\n        },\n" ++
      "    no_unwind when phis@.len() != verdicts@.len()"
    LeanVerus.emit "nra_interval_filter" "" "resolve_nra_batch_with_fallback" "exec" source.toString code

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``resolve_matches_filter, ``resolveBatch_matches_filter, ``filter_is_sound,
      ``resolve_sound, ``resolveBatch_sound] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "unexpected axioms in {decl}: {unexpected}"
  emitSingle
  emitFilter
  emitBatch

end LeanVerus.FiniteFallback
