import Emit
import LraViews

open Lean Meta

namespace LeanVerus.LraCollapseIndices

open CRV LeanVerus.LraViews

private def liftIndex {V : Type} (ix : V → Int) : Option V → Int
  | none => 0
  | some v => ix v + 1

/-- The arithmetic used by a candidate is the same exact or after substitution
as in the two template maps of `CRV.lraCandidatesCore`. -/
def candidate {σ : RV.Vocabulary} {V : Type} (f : CoreFormula σ (Option V))
    (t : LraTemplate V) (after : Bool) : CoreFormula σ V :=
  let point := if after then LraVirtualPt.after t.poly else LraVirtualPt.exact t.poly
  lraBindActiveSlots t.slots (substLraVirtualPt (initialLraSlotErasure t.slots V) point f)

def templateFits {σ : RV.Vocabulary} {V : Type}
    (max : Int) (ix : V → Int) (f : CoreFormula σ (Option V)) (t : LraTemplate V) : Prop :=
  (t.slots : Int) ≤ max ∧
  formulaIndicesFit max ix (candidate f t false) ∧
  formulaIndicesFit max ix (candidate f t true)

/-- The machine range conditions of one elimination stage. Checking the
separated input, template counts and candidate results reflects Rust's
representation policy. Lean has no fixed-width integer restriction. -/
def stageFits {σ : RV.Vocabulary} {V : Type}
    (max : Int) (ix : V → Int) (f : CoreFormula σ (Option V)) : Prop :=
  formulaIndicesFit max (liftIndex ix) f ∧
  formulaIndicesFit max ix (substLraVirtualPt (LraErasure.opt V) .negInf f) ∧
  ∀ t ∈ collectLraTemplates (LraErasure.opt V) f, templateFits max ix f t

theorem stageFits_candidates {σ : RV.Vocabulary} {V : Type}
    (max : Int) (ix : V → Int) (f : CoreFormula σ (Option V))
    (h : stageFits max ix f) :
    ∀ c ∈ lraCandidatesCore f, formulaIndicesFit max ix c := by
  intro c hc
  simp only [lraCandidatesCore, List.mem_append, List.mem_cons, List.mem_map] at hc
  rcases hc with (rfl | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · exact h.2.1
  · exact (h.2.2 t ht).2.1
  · exact (h.2.2 t ht).2.2

private theorem disjoinFits {σ : RV.Vocabulary} {V : Type} (max : Int) (ix : V → Int)
    (xs : List (CoreFormula σ V)) (hs : ∀ c ∈ xs, formulaIndicesFit max ix c) :
    formulaIndicesFit max ix (lraDisjoinCore xs) := by
  induction xs with
  | nil =>
    change (true = true) ∧ (true = true)
    exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    change formulaIndicesFit max ix p ∧ formulaIndicesFit max ix (lraDisjoinCore ps)
    exact ⟨hs p (by simp), ih (fun c hc => hs c (by simp [hc]))⟩

/-- Check each recursive collapse below the input formula, then the
intermediate elimination stage that a real binder introduces. Free indices
are supplied by an encoding, and the mathematical upper limit is explicit. -/
def collapseIndicesFit (max : Int) (sepTp : Bool) {σ : RV.Vocabulary} :
    {V : Type} → (V → Int) → CoreFormula σ V → Prop
  | _, ix, .exR p =>
    collapseIndicesFit max sepTp (liftIndex ix) p ∧
    stageFits max ix (separateLraDBWith sepTp LraTargeting.here (rqcCollapseLraPhilly sepTp p))
  | _, ix, .exAdom p => collapseIndicesFit max sepTp (liftIndex ix) p
  | _, ix, .neg p | _, ix, .prev _ p | _, ix, .once _ p
  | _, ix, .next _ p | _, ix, .eventually _ p => collapseIndicesFit max sepTp ix p
  | _, ix, .conj p q | _, ix, .disj p q | _, ix, .since _ p q | _, ix, .until _ p q =>
    collapseIndicesFit max sepTp ix p ∧ collapseIndicesFit max sepTp ix q
  | _, ix, f@(.atom _) => formulaIndicesFit max ix f
  | _, ix, f@(.rel _ _) => formulaIndicesFit max ix f
  | _, ix, f@(.tp _) => formulaIndicesFit max ix f

theorem collapseIndicesFit_sound {σ : RV.Vocabulary} {V : Type} (max : Int) (sepTp : Bool)
    (f : CoreFormula σ V) (ix : V → Int) :
    collapseIndicesFit max sepTp ix f → formulaIndicesFit max ix (rqcCollapseLraPhilly sepTp f) := by
  induction f with
  | exR p ih =>
    intro h
    change formulaIndicesFit max ix
      (lraDisjoinCore (lraCandidatesCore (separateLraDBWith sepTp LraTargeting.here (rqcCollapseLraPhilly sepTp p))))
    exact disjoinFits _ _ _ (stageFits_candidates _ _ _ h.2)
  | _ =>
    simp only [collapseIndicesFit, rqcCollapseLraPhilly, formulaIndicesFit] at *
    aesop

private def application (e : Expr) (f : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless e.isAppOfArity f arity do throwError "expected {f} with {arity} arguments, found {e}"
  return e.getAppArgs

private def requireSame (x y : Expr) : MetaM Unit := do
  unless ← isDefEq x y do throwError "expected {x} to agree with {y}"

private partial def conjuncts (expr : Expr) : List Expr :=
  if expr.isAppOfArity ``And 2 then
    conjuncts expr.getAppArgs[0]! ++ conjuncts expr.getAppArgs[1]!
  else [expr]

private def lifted (typ enc : Expr) : Expr :=
  mkApp2 (mkConst ``liftIndex) typ enc

private def checkFormula (e max enc : Expr) : MetaM Expr := do
  let args ← application e ``formulaIndicesFit 5
  requireSame args[1]! max
  requireSame args[3]! enc
  return args[4]!

private def lowerTemplateTerm (max enc f t : Expr) (e : Expr) : MetaM String := do
  if e.isAppOfArity ``LE.le 4 then
    let args := e.getAppArgs
    requireSame args[0]! (mkConst ``Int)
    requireSame args[3]! max
    let cast ← application args[2]! ``Nat.cast 3
    let count ← application cast[2]! ``LraTemplate.slots 2
    requireSame count[1]! t
    let compare ← mkAppM ``LE.le #[args[2]!, max]
    requireSame e compare
    return "template.slots <= usize::MAX"
  let formula ← checkFormula e max enc
  let chosen ← application formula ``candidate 5
  requireSame chosen[2]! f
  requireSame chosen[3]! t
  let after := chosen[4]!
  unless after.isConstOf ``Bool.true || after.isConstOf ``Bool.false do
    throwError "expected exact or after candidate, found {after}"
  return s!"lra_formula_indices_fit(lra_template_candidate(separated, template, {after.isConstOf ``Bool.true}))"

private def lowerTemplates : MetaM (List String) := do
  let some model := (← getConstInfo ``templateFits).value? | throwError "missing template checks"
  lambdaTelescope model fun xs body => do
    unless xs.size == 6 do throwError "unexpected template-check interface"
    (conjuncts body).mapM (lowerTemplateTerm xs[2]! xs[3]! xs[4]! xs[5]!)

private def lowerStageTerm (clauses : List String) (typ max enc f : Expr) (e : Expr) : MetaM String := do
  if e.isAppOfArity ``formulaIndicesFit 5 then
    let args := e.getAppArgs
    requireSame args[1]! max
    if ← isDefEq args[4]! f then
      requireSame args[3]! (lifted typ enc)
      return "lra_formula_indices_fit(separated)"
    requireSame args[3]! enc
    let sub ← application args[4]! ``substLraVirtualPt 6
    requireSame sub[3]! (mkApp (mkConst ``LraErasure.opt) typ)
    requireSame sub[4]! (mkApp (mkConst ``LraVirtualPt.negInf) typ)
    requireSame sub[5]! f
    return "lra_formula_indices_fit(lra_subst_virtual_point(separated, LraVirtualPoint::NegInf, 0, 0))"
  forallTelescope e fun xs body => do
    unless xs.size == 2 do throwError "expected template membership implication {e}"
    let m ← application (← inferType xs[1]!) ``Membership.mem 5
    requireSame m[4]! xs[0]!
    let collect ← application m[3]! ``collectLraTemplates 5
    requireSame collect[3]! (mkApp (mkConst ``LraErasure.opt) typ)
    requireSame collect[4]! f
    let checks ← application body ``templateFits 6
    requireSame checks[2]! max
    requireSame checks[3]! enc
    requireSame checks[4]! f
    requireSame checks[5]! xs[0]!
    let header := ["forall|i: int| 0 <= i < templates.len() ==> {",
      "                let template = #[trigger] templates[i];"]
    let block := header ++ clauses.map ("                &&& " ++ ·) ++ ["            }"]
    return String.intercalate "\n" block

private def lowerStage : MetaM (List String) := do
  let clauses ← lowerTemplates
  let some model := (← getConstInfo ``stageFits).value? | throwError "missing stage specification"
  lambdaTelescope model fun xs body => do
    unless xs.size == 5 do throwError "unexpected stage-check interface"
    (conjuncts body).mapM (lowerStageTerm clauses xs[1]! xs[2]! xs[3]! xs[4]!)

private structure Case where
  ctor : Name
  pattern : String
  children : Nat
  binder : Bool := false

private def cases : List Case :=
  [⟨``CoreFormula.atom, "LraFormula::Atom(_, _, _)", 0, false⟩,
   ⟨``CoreFormula.rel, "LraFormula::Rel(_, _)", 0, false⟩,
   ⟨``CoreFormula.tp, "LraFormula::Tp(_)", 0, false⟩,
   ⟨``CoreFormula.neg, "LraFormula::Unary(LraUnary::Neg, p)", 1, false⟩,
   ⟨``CoreFormula.prev, "LraFormula::Unary(LraUnary::Prev(_), p)", 1, false⟩,
   ⟨``CoreFormula.once, "LraFormula::Unary(LraUnary::Once(_), p)", 1, false⟩,
   ⟨``CoreFormula.next, "LraFormula::Unary(LraUnary::Next(_), p)", 1, false⟩,
   ⟨``CoreFormula.eventually, "LraFormula::Unary(LraUnary::Eventually(_), p)", 1, false⟩,
   ⟨``CoreFormula.conj, "LraFormula::Binary(LraBinary::Conj, p, q)", 2, false⟩,
   ⟨``CoreFormula.disj, "LraFormula::Binary(LraBinary::Disj, p, q)", 2, false⟩,
   ⟨``CoreFormula.since, "LraFormula::Binary(LraBinary::Since(_), p, q)", 2, false⟩,
   ⟨``CoreFormula.until, "LraFormula::Binary(LraBinary::Until(_), p, q)", 2, false⟩,
   ⟨``CoreFormula.exAdom, "LraFormula::Unary(LraUnary::ExAdom, p)", 1, true⟩,
   ⟨``CoreFormula.exR, "LraFormula::Unary(LraUnary::ExR, p)", 1, true⟩]

private def collapseName := "lra_collapse_indices_fit"

private def lowerRecursive (max sep enc child : Expr) (e : Expr) (name : String) : MetaM String := do
  let args ← application e ``collapseIndicesFit 6
  requireSame args[0]! max
  requireSame args[1]! sep
  requireSame args[4]! enc
  requireSame args[5]! child
  return s!"{collapseName}(sep_tp, *{name})"

private def lowerStageCall (clauses : List String) (max sep typ enc child : Expr) (e : Expr)
    (recursive : String) : MetaM String := do
  let args ← application e ``stageFits 5
  requireSame args[2]! max
  requireSame args[3]! enc
  let separate ← application args[4]! ``separateLraDBWith 5
  requireSame separate[1]! sep
  requireSame separate[3]! (mkApp (mkConst ``LraTargeting.here) typ)
  let original ← application separate[4]! ``rqcCollapseLraPhilly 4
  requireSame original[0]! sep
  requireSame original[3]! child
  let header := ["{",
    "            let separated = lra_separate_db(lra_collapse_formula(sep_tp, *p), 0, sep_tp);",
    "            let templates = lra_collect_templates(separated, 0);"]
  return String.intercalate "\n" (header ++ (recursive :: clauses).map ("            &&& " ++ ·) ++ ["        }"])

private def lowerEquation (stage : List String) (eqn : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    let eq ← application goal ``Eq 3
    let args ← application eq[1]! ``collapseIndicesFit 6
    let input := args[5]!
    let some ctor := input.getAppFn.constName? | throwError "expected constructor in {input}"
    let some description := cases.find? (·.ctor == ctor) | throwError "unknown formula constructor {ctor}"
    let fields := input.getAppArgs
    let children := fields.extract (fields.size - description.children) fields.size
    let max := args[0]!
    let sep := args[1]!
    let typ := args[3]!
    let enc := args[4]!
    let childEnc := if description.binder then lifted typ enc else enc
    let rhs := eq[2]!
    let code ← if description.children == 0 then do
      let f ← checkFormula rhs max enc
      requireSame f input
      pure "lra_formula_indices_fit(f)"
    else if ctor == ``CoreFormula.exR then do
      let both ← application rhs ``And 2
      let first ← lowerRecursive max sep childEnc children[0]! both[0]! "p"
      lowerStageCall stage max sep typ enc children[0]! both[1]! first
    else if description.children == 1 then
      lowerRecursive max sep childEnc children[0]! rhs "p"
    else do
      let both ← application rhs ``And 2
      let left ← lowerRecursive max sep childEnc children[0]! both[0]! "p"
      let right ← lowerRecursive max sep childEnc children[1]! both[1]! "q"
      pure (left ++ " && " ++ right)
    return (ctor, description.pattern, code)

private def emitCollapseIndices : MetaM Unit := do
  let source := ``collapseIndicesFit
  let some eqns ← getEqnsFor? source | throwError "missing collapse-check equations"
  let stage ← lowerStage
  let rows ← eqns.toList.mapM (lowerEquation stage)
  let names := rows.map fun (name, _, _) => name
  let .inductInfo formula ← getConstInfo ``CoreFormula | throwError "expected formula inductive"
  unless names.length == formula.ctors.length && names.Nodup && formula.ctors.all names.contains do
    throwError "incomplete collapse-check constructor mapping"
  let results := (rows.map fun (_, _, res) => res).eraseDups
  let arms := results.map fun result =>
    let patterns := rows.filterMap fun (_, pattern, res) => if res == result then some pattern else none
    "        " ++ String.intercalate "\n            | " patterns ++ " => " ++ result ++ ","
  let head := [s!"pub open spec fn {collapseName}(sep_tp: bool, f: LraFormula) -> bool",
    "    decreases f,", "{", "    match f {"]
  let code := String.intercalate "\n" (head ++ arms ++ ["    }", "}"])
  LeanVerus.emit "lra_rqc_philly" "" collapseName "spec" source.toString code

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``stageFits_candidates, ``collapseIndicesFit_sound] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitCollapseIndices

end LeanVerus.LraCollapseIndices
