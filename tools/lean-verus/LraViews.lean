import Emit
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.LraViews

/-! The CoreFormula wrappers compose the existing Rust view with a Lean-derived
structural specification. The compiler does not interpret `lra_formula_view`. -/

def boundedHorizon {σ : RV.Vocabulary} {V : Type} (f : CRV.CoreFormula σ V) : Bool :=
  let (past, future) := CRV.horizon f
  past.isSome && future.isSome

private def expectBody (source : Name) (check : Array Expr → Expr → MetaM Unit) : MetaM Unit := do
  let some e := (← getConstInfo source).value? | throwError "expected Lean definition {source}"
  lambdaTelescope e check

private def emitProjection (rustName : String) (source : Name) (signature body : String) : IO Unit := do
  let code := s!"pub open spec fn {rustName}{signature} " ++ "{\n    " ++ body ++ "\n}"
  LeanVerus.emit "lra_rqc_philly" "" rustName "spec" source.toString code

private def emitIsNoEx : MetaM Unit := do
  let source := ``CRV.lraNoExR
  -- Check that the mapped definition takes exactly a formula at the interface.
  forallTelescope (← getConstInfo source).type fun xs resultType => do
    unless xs.size == 3 && resultType.isConstOf ``Bool &&
        (← inferType xs[2]!).isAppOfArity ``CRV.CoreFormula 2 do
      throwError "unsupported no-ExR projection interface"
  emitProjection "is_no_ex_r_spec" source "(f: CoreFormula) -> bool"
    "lra_formula_no_ex_r(lra_formula_view(f))"

private def emitHasNoTp : MetaM Unit := do
  let source := ``CRV.noBoundRealLraTp
  expectBody source fun xs body => do
    unless xs.size == 3 && body.isAppOfArity ``CRV.noBoundRealLraTpAux 4 do
      throwError "unexpected no-bound-real-Tp wrapper {body}"
    let args := body.getAppArgs
    unless args[3]! == xs[2]! && args[2]!.isAppOfArity ``CRV.LraTargeting.none 1 do
      throwError "unsupported no-bound-real-Tp targeting {body}"
    withLocalDeclD `v xs[1]! fun v => do
      let test := mkApp3 (mkConst ``CRV.LraTargeting.test) xs[1]! args[2]! v
      unless ← withTransparency .all (isDefEq test (mkConst ``Bool.false)) do
        throwError "expected initial targeting to designate no variableType"
  emitProjection "has_no_bound_real_lra_tp_spec" source "(f: CoreFormula) -> bool"
    "lra_no_bound_real_tp(lra_formula_view(f), |v: int| false)"
  LeanVerus.emit "lra_rqc_philly" "" "has_no_bound_real_lra_tp" "exec" source.toString
    "pub fn has_no_bound_real_lra_tp(f: &CoreFormula) -> (result: bool)\n    ensures\n        result == has_no_bound_real_lra_tp_spec(*f),"

private def emitBoundedHorizon : MetaM Unit := do
  let source := ``boundedHorizon
  expectBody source fun xs body => do
    unless xs.size == 3 do throwError "unexpected bounded horizon interface"
    -- Compare with the concretely modelled observation of both horizon
    -- components. No assumption is made about the Rust formula projection.
    let f := xs[2]!
    let h := mkApp3 (mkConst ``CRV.horizon) xs[0]! xs[1]! f
    let x := Expr.proj ``Prod 0 h
    let y := Expr.proj ``Prod 1 h
    let test (e : Expr) := mkApp2 (mkConst ``Option.isSome [0]) (mkConst ``Rat) e
    let expected := mkApp2 (mkConst ``Bool.and) (test x) (test y)
    unless ← isDefEq body expected do throwError "unexpected bounded horizon model {body}"
  emitProjection "core_formula_bounded_horizon_spec" source "(f: CoreFormula) -> bool"
    "let (past, future) = lra_formula_horizon(lra_formula_view(f));\n    past.is_some() && future.is_some()"

private def emitCollapse : MetaM Unit := do
  let source := ``CRV.rqcCollapseLraPhilly
  forallTelescope (← getConstInfo source).type fun xs resultType => do
    unless xs.size == 4 && (← inferType xs[0]!).isConstOf ``Bool &&
        (← inferType xs[3]!).isAppOfArity ``CRV.CoreFormula 2 &&
        (← isDefEq (← inferType xs[3]!) resultType) do
      throwError "unsupported collapse projection interface"
  emitProjection "rqc_collapse_lra_philly_spec" source
    "(sep_tp: bool, f: CoreFormula) -> LraFormula" "lra_collapse_formula(sep_tp, lra_formula_view(f))"

/-! The representation extends Lean with a malformed literal, and maps Lean's
unbounded indices to bounded machine indices. The extra literal is represented
by a distinguished variable only when interpreting the Lean validation pass. -/

def malformedTarget : CRV.LraTargeting (Sum Int Unit) :=
  ⟨fun w => match w with | .inl _ => false | .inr _ => true⟩

def polyWf (p : RV.Poly (Sum Int Unit)) : Bool := CRV.lraPolyNoTarget malformedTarget p

def indexFits (max v : Int) : Bool := decide (0 ≤ v ∧ v ≤ max)

def rangeTarget (max : Int) : CRV.LraTargeting (Sum Int Unit) :=
  ⟨fun w => match w with | .inl v => !indexFits max v | .inr _ => false⟩

def polyIndicesFit (max : Int) (p : RV.Poly (Sum Int Unit)) : Bool :=
  CRV.lraPolyNoTarget (rangeTarget max) p

theorem rangeTarget_variable (max v : Int) :
    polyIndicesFit max (.var (.inl v)) = indexFits max v := by
  simp [polyIndicesFit, CRV.lraPolyNoTarget, rangeTarget]

theorem polyWf_ofLean (p : RV.Poly Int) : polyWf (p.rename Sum.inl) = true := by
  unfold polyWf
  induction p <;> simp [RV.Poly.rename, CRV.lraPolyNoTarget, *]
  rfl

private def polyName : Bool → String
  | false => "lra_poly_wf"
  | true => "lra_poly_indices_fit"

private def boolResult (e : Expr) : MetaM String := do
  let r ← withTransparency .all (whnf e)
  if r.isConstOf ``Bool.true then return "true"
  if r.isConstOf ``Bool.false then return "false"
  throwError "expected reducible Boolean, found {r}"

private def polyOperation (checkIndex : Bool) : MetaM Unit := do
  let source := if checkIndex then ``polyIndicesFit else ``polyWf
  let user := polyName checkIndex
  let n := mkConst ``Int
  let unitType := mkConst ``Unit
  let variableType := mkApp2 (mkConst ``Sum [0,0]) n unitType
  let malformed := mkApp3 (mkConst ``Sum.inr [0,0]) n unitType (mkConst ``Unit.unit)
  let var x := mkApp2 (mkConst ``RV.Poly.var) variableType x
  let const q := mkApp2 (mkConst ``RV.Poly.const) variableType q
  let arity := if checkIndex then 2 else 1
  let emitOne (max : Expr) (x : Expr) :=
    mkAppN (mkConst source) (if arity == 2 then #[max, x] else #[x])
  let rows ← withLocalDeclD `max n fun max => withLocalDeclD `v n fun v =>
    withLocalDeclD `q (mkConst ``Rat) fun q => do
      let actual := mkApp3 (mkConst ``Sum.inl [0,0]) n unitType v
      let computed ← if checkIndex then do
          let e ← withTransparency .reducible (whnf (← unfoldDefinition (emitOne max (var actual))))
          let pred := mkApp2 (mkConst ``indexFits) max v
          let twice := mkApp (mkConst ``Bool.not) (mkApp (mkConst ``Bool.not) pred)
          unless ← isDefEq e twice do
            throwError "unexpected variable range predicate {e}"
          pure "0 <= v <= usize::MAX"
        else boolResult (emitOne max (var actual))
      let invalid ← boolResult (emitOne max (var malformed))
      let finite ← boolResult (emitOne max (const q))
      return [s!"        LraPoly::Var({if checkIndex then "v" else "_"}) => {computed},",
        s!"        LraPoly::MalformedConst => {invalid},",
        s!"        LraPoly::Const(_) => {finite},"]
  let binaryCases ← withLocalDeclD `max n fun max => do
    let ty := mkApp (mkConst ``RV.Poly) variableType
    withLocalDeclD `l ty fun l => withLocalDeclD `r ty fun r => do
      let names := [(``RV.Poly.add, "Add"), (``RV.Poly.sub, "Sub"), (``RV.Poly.mul, "Mul")]
      names.mapM fun (ctor, rust) => do
        let actual := emitOne max (mkApp3 (mkConst ctor) variableType l r)
        let expected := mkApp2 (mkConst ``Bool.and) (emitOne max l) (emitOne max r)
        unless ← withTransparency .all (isDefEq actual expected) do
          throwError "unsupported polynomial recursion {ctor}"
        return s!"        LraPoly::{rust}(l, r) => {user}(*l) && {user}(*r),"
  LeanVerus.emit "lra_rqc_philly" "" user "spec" source.toString <|
    s!"pub open spec fn {user}(p: LraPoly) -> bool\n" ++
    "    decreases p,\n{\n    match p {\n" ++ String.intercalate "\n" (rows ++ binaryCases) ++ "\n    }\n}"

/-! ## Structural formula checks -/

def atomPartsWf (l r : RV.Poly (Sum Int Unit)) : Bool :=
  polyWf l && polyWf r

def atomPolyWf (a : RV.ArithAtom Int) : Bool :=
  let (_, l, r) := CRV.arithAtomParts a
  atomPartsWf (l.rename Sum.inl) (r.rename Sum.inl)

theorem atomPolyWf_ofLean (a : RV.ArithAtom Int) : atomPolyWf a = true := by
  cases a <;> simp [atomPolyWf, atomPartsWf, CRV.arithAtomParts, polyWf_ofLean]

private def liftIndex {V : Type} (ix : V → Int) : Option V → Int
  | none => 0
  | some v => ix v + 1

private def atomIndicesFit {V : Type} (max : Int) (ix : V → Int) (a : RV.ArithAtom V) : Prop :=
  let (_, l, r) := CRV.arithAtomParts a
  polyIndicesFit max (l.rename (Sum.inl ∘ ix)) = true ∧
  polyIndicesFit max (r.rename (Sum.inl ∘ ix)) = true

private def relIndicesFit {V : Type} {n : Nat} (max : Int) (ix : V → Int) (args : Fin n → V) : Prop :=
  ∀ i, indexFits max (ix (args i)) = true

/-- Finite machine-index check for a choice of de Bruijn encoding. The upper
bound is a parameter in Lean and `usize::MAX` in the Rust interface. -/
def formulaIndicesFit {σ : RV.Vocabulary} (max : Int) :
    {V : Type} → (V → Int) → CRV.CoreFormula σ V → Prop
  | _, ix, .atom a => atomIndicesFit max ix a
  | _, ix, .rel _ args => relIndicesFit max ix args
  | _, ix, .tp v => indexFits max (ix v) = true
  | _, ix, .neg p | _, ix, .prev _ p | _, ix, .once _ p
  | _, ix, .next _ p | _, ix, .eventually _ p => formulaIndicesFit max ix p
  | _, ix, .conj p q | _, ix, .disj p q | _, ix, .since _ p q | _, ix, .until _ p q =>
      formulaIndicesFit max ix p ∧ formulaIndicesFit max ix q
  | _, ix, .exAdom p | _, ix, .exR p => formulaIndicesFit max (liftIndex ix) p

private structure Constructor where
  name : Name
  pattern : String
  fields : List String

private def formulaConstructors (indices : Bool) : List Constructor :=
  [⟨``CRV.CoreFormula.atom, "LraFormula::Atom(_, l, r)", ["atom"]⟩,
   ⟨``CRV.CoreFormula.rel, if indices then "LraFormula::Rel(_, args)" else "LraFormula::Rel(_, _)", ["_", "args"]⟩,
   ⟨``CRV.CoreFormula.tp, if indices then "LraFormula::Tp(v)" else "LraFormula::Tp(_)", ["v"]⟩,
   ⟨``CRV.CoreFormula.neg, "LraFormula::Unary(LraUnary::Neg, p)", ["p"]⟩,
   ⟨``CRV.CoreFormula.exAdom, "LraFormula::Unary(LraUnary::ExAdom, p)", ["p"]⟩,
   ⟨``CRV.CoreFormula.exR, "LraFormula::Unary(LraUnary::ExR, p)", ["p"]⟩,
   ⟨``CRV.CoreFormula.prev, "LraFormula::Unary(LraUnary::Prev(" ++ (if indices then "_" else "i") ++ "), p)", ["i", "p"]⟩,
   ⟨``CRV.CoreFormula.once, "LraFormula::Unary(LraUnary::Once(" ++ (if indices then "_" else "i") ++ "), p)", ["i", "p"]⟩,
   ⟨``CRV.CoreFormula.next, "LraFormula::Unary(LraUnary::Next(" ++ (if indices then "_" else "i") ++ "), p)", ["i", "p"]⟩,
   ⟨``CRV.CoreFormula.eventually, "LraFormula::Unary(LraUnary::Eventually(" ++ (if indices then "_" else "i") ++ "), p)", ["i", "p"]⟩,
   ⟨``CRV.CoreFormula.conj, "LraFormula::Binary(LraBinary::Conj, p, q)", ["p", "q"]⟩,
   ⟨``CRV.CoreFormula.disj, "LraFormula::Binary(LraBinary::Disj, p, q)", ["p", "q"]⟩,
   ⟨``CRV.CoreFormula.since, "LraFormula::Binary(LraBinary::Since(" ++ (if indices then "_" else "i") ++ "), p, q)", ["i", "p", "q"]⟩,
   ⟨``CRV.CoreFormula.until, "LraFormula::Binary(LraBinary::Until(" ++ (if indices then "_" else "i") ++ "), p, q)", ["i", "p", "q"]⟩]

private abbrev Fields := List (FVarId × String)

private def formulaSource (indices : Bool) : Name :=
  if indices then ``formulaIndicesFit else ``CRV.wellFormedQ

private def formulaName (indices : Bool) : String :=
  if indices then "lra_formula_indices_fit" else "lra_formula_wf"

private def field (fields : Fields) (e : Expr) : MetaM String := do
  let .fvar id := e.consumeMData | throwError "expected formula field, found {e}"
  let some name := fields.lookup id | throwError "unbound formula field {e}"
  return name

private partial def formulaCheckTerm (indices : Bool) (fields : Fields)
    (max : Option Expr) (encode : Option Expr) (binder : Bool) (rhs : Expr) :
    MetaM String := do
  let e := rhs.consumeMData
  let args := e.getAppArgs
  let render := formulaCheckTerm indices fields max encode binder
  if e.isConstOf ``Bool.true then return "true"
  if e.isAppOfArity ``Bool.and 2 || e.isAppOfArity ``And 2 then
    return s!"{← render args[0]!} && {← render args[1]!}"
  if e.isAppOfArity ``CRV.intervalWellFormedQ 1 && !indices then
    return s!"{← field fields args[0]!}.well_formed_spec()"
  if e.isAppOfArity (formulaSource indices) (if indices then 5 else 3) then
    let child ← field fields args.back!
    unless child == "p" || child == "q" do throwError "non-structural formula recursion {e}"
    if indices then
      unless max == some args[0]! || max == some args[1]! do
        throwError "recursive machine limit changed {e}"
      let enc := args[3]!
      if binder then
        unless enc.isAppOfArity ``liftIndex 2 && encode == some enc.getAppArgs[1]! do
          throwError "unsupported binder encoding {enc}"
      else unless encode == some enc do throwError "recursive encoding changed {e}"
    return s!"{formulaName indices}(*{child})"
  if indices && e.isAppOfArity ``atomIndicesFit 4 then
    unless max == some args[1]! && encode == some args[2]! &&
        (← field fields args[3]!) == "atom" do
      throwError "unsupported atom index predicate {e}"
    return "lra_poly_indices_fit(l) && lra_poly_indices_fit(r)"
  if indices && e.isAppOfArity ``relIndicesFit 5 then
    unless max == some args[2]! && encode == some args[3]! &&
        (← field fields args[4]!) == "args" do
      throwError "unsupported relation index predicate {e}"
    return "lra_rel_indices_fit(args)"
  if indices && e.isAppOfArity ``Eq 3 && args[2]!.isConstOf ``Bool.true &&
      args[1]!.isAppOfArity ``indexFits 2 then
    let range := args[1]!.getAppArgs
    let v := range[1]!
    unless max == some range[0]! && v.getAppNumArgs == 1 && encode == some v.getAppFn &&
        (← field fields v.getAppArgs[0]!) == "v" do
      throwError "unsupported timepoint index predicate {e}"
    return "0 <= v <= usize::MAX"
  throwError "unsupported structural formula check {e}"

private def formulaEquation (indices : Bool) (eqn : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo eqn).type fun _ goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "expected formula equation {goal}"
    let lhs := goal.getAppArgs[1]!
    unless lhs.isAppOfArity (formulaSource indices) (if indices then 5 else 3) do
      throwError "unexpected formula equation {goal}"
    let args := lhs.getAppArgs
    let input := args.back!
    let some ctor := input.getAppFn.constName? | throwError "expected formula pattern {input}"
    let some rep := (formulaConstructors indices).find? (·.name == ctor)
      | throwError "unsupported formula constructor {input}"
    let fields := input.getAppArgs
    unless fields.size == rep.fields.length + 2 do throwError "unexpected formula constructor arity"
    let mut scope : Fields := []
    for arg in fields.extract 2 fields.size, name in rep.fields do
      let .fvar id := arg | throwError "non-variable formula field {arg}"
      scope := (id, name) :: scope
    let max := if indices then some args[1]! else none
    let encode := if indices then some args[3]! else none
    let binder := ctor == ``CRV.CoreFormula.exAdom || ctor == ``CRV.CoreFormula.exR
    let rendered ← formulaCheckTerm indices scope max encode binder goal.getAppArgs[2]!
    -- wellFormedQ admits every arithmetic atom, because a Lean rational has
    -- no malformed representation. Check both raw views at the Rust boundary.
    let result := if !indices && ctor == ``CRV.CoreFormula.atom && rendered == "true" then
        "lra_poly_wf(l) && lra_poly_wf(r)" else rendered
    return (ctor, rep.pattern, result)

private def emitFormulaCheck (indices : Bool) : MetaM Unit := do
  let source := formulaSource indices
  let user := formulaName indices
  let some eqns ← getEqnsFor? source | throwError "missing structural formula equations"
  let rows ← eqns.toList.mapM (formulaEquation indices)
  let .inductInfo formula ← getConstInfo ``CRV.CoreFormula | throwError "expected formula inductive"
  let names := rows.map fun (name, _, _) => name
  unless names.length == formula.ctors.length && names.Nodup && formula.ctors.all names.contains do
    throwError "incomplete structural formula equations"
  let results := (rows.map fun (_, _, res) => res).eraseDups
  let arms := results.map fun result =>
    let patterns := rows.filterMap fun (_, pattern, res) => if res == result then some pattern else none
    "        " ++ String.intercalate "\n            | " patterns ++ " => " ++ result ++ ","
  LeanVerus.emit "lra_rqc_philly" "" user "spec" source.toString <|
    s!"pub open spec fn {user}(f: LraFormula) -> bool\n" ++
    "    decreases f,\n{\n    match f {\n" ++ String.intercalate "\n" arms ++ "\n    }\n}"

private def emitRuntimePolyWf : MetaM Unit := do
  expectBody ``atomPartsWf fun xs body => do
    unless xs.size == 2 do throwError "unexpected arithmetic atom representation"
    let check (p : Expr) := mkApp (mkConst ``polyWf) p
    let expected := mkApp2 (mkConst ``Bool.and) (check xs[0]!) (check xs[1]!)
    unless ← isDefEq body expected do throwError "unexpected arithmetic atom validity model {body}"
  LeanVerus.emit "formula" "Poly" "all_rats_wf" "exec" (``polyWf).toString
    "pub fn all_rats_wf(&self) -> (b: bool)
    ensures
        b == lra_poly_wf(lra_poly_view(*self)),"
  LeanVerus.emit "formula" "ArithAtom" "all_rats_wf" "exec" (``atomPartsWf).toString
    "pub fn all_rats_wf(&self) -> (b: bool)
    ensures
        b == (lra_poly_wf(lra_poly_view(self.lhs)) && lra_poly_wf(lra_poly_view(self.rhs))),"

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``boundedHorizon, ``polyWf_ofLean, ``polyIndicesFit, ``rangeTarget_variable,
      ``atomPolyWf_ofLean, ``CRV.wellFormedQ_iff, ``formulaIndicesFit] do
    let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitIsNoEx
  emitHasNoTp
  emitBoundedHorizon
  emitCollapse
  polyOperation false
  emitRuntimePolyWf
  polyOperation true
  emitFormulaCheck false
  LeanVerus.emit "lra_rqc_philly" "" "lra_rel_indices_fit" "spec" (``formulaIndicesFit).toString
    "pub open spec fn lra_rel_indices_fit(args: Seq<int>) -> bool {
    forall|i: int| 0 <= i < args.len() ==> 0 <= (#[trigger] args[i]) <= usize::MAX
}"
  emitFormulaCheck true
  emitProjection "core_formula_all_wf_spec" ``CRV.wellFormedQ "(f: CoreFormula) -> bool"
    "lra_formula_wf(lra_formula_view(f))"
  LeanVerus.emit "compiler" "" "lra_source_is_wf" "exec" (``CRV.wellFormedQ).toString
    "pub(crate) fn lra_source_is_wf(formula: &CoreFormula) -> (ok: bool)
    ensures
        ok == core_formula_all_wf_spec(*formula),"

end LeanVerus.LraViews
