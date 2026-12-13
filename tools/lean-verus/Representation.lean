import Emit
import NumericModel
import CrvBlock1.HorizonLocality
import CrvBlock6.CertifiedIntervalFilter

namespace LeanVerus.CoreRepresentation

open Lean Meta
open LeanVerus.Numeric (Pair rat_wf rat_le ofRat wf_ofRat value_ofRat rat_le_iff)

inductive ExactRat (Big : Type) where
  | small (num den : Int)
  | big (v : Big)

def ExactRat.viewRat (bigView : Big → Pair) : ExactRat Big → Pair
  | .small num den => (num, den)
  | .big v => bigView v

def ExactRat.wf (bigView : Big → Pair) : ExactRat Big → Prop
  | .small _ den => 0 < den
  | .big v => rat_wf (bigView v)

theorem ExactRat.wf_iff (bigView : Big → Pair) (x : ExactRat Big) :
    x.wf bigView ↔ rat_wf (x.viewRat bigView) := by
  cases x <;> rfl

inductive ExactInt (Big : Type) where
  | small (v : Int)
  | big (v : Big)

def ExactInt.viewInt (bigView : Big → Int) : ExactInt Big → Int
  | .small v => v
  | .big v => bigView v

structure HorizonPair where
  past : Option Pair
  future : Option Pair

def optionWf : Option Pair → Prop
  | .some v => rat_wf v
  | .none => True

def HorizonPair.wf (p : HorizonPair) : Prop :=
  optionWf p.past ∧ optionWf p.future

def HorizonPair.isFinite (p : HorizonPair) : Bool :=
  p.past.isSome && p.future.isSome

def HorizonPair.ofLean (past future : CRV.Horizon) : HorizonPair :=
  ⟨past.map ofRat, future.map ofRat⟩

theorem HorizonPair.wf_ofLean (past future : CRV.Horizon) : (HorizonPair.ofLean past future).wf := by
  have good (x : CRV.Horizon) : optionWf (x.map ofRat) := by
    cases x with
    | none => trivial
    | some q => exact wf_ofRat q
  exact ⟨good past, good future⟩

theorem HorizonPair.isFinite_ofLean (past future : CRV.Horizon) :
    (HorizonPair.ofLean past future).isFinite = (past.isSome && future.isSome) := by
  cases past <;> cases future <;> rfl

private structure Record where
  moduleName : String
  owner : String
  name : String
  source : Name
  code : String

private def Record.print (d : Record) : IO Unit :=
  LeanVerus.emit d.moduleName d.owner d.name "spec" d.source.toString d.code

private def requireType (actual expected : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual expected) do
    throwError "expected {expected}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def valOf (name : Name) : MetaM Expr := do
  let .defnInfo decl ← getConstInfo name | throwError "expected definition {name}"
  return decl.value

private abbrev Scope := List (FVarId × String)
private def intType : Expr := mkConst ``Int
private def pairType : Expr := mkConst ``Pair

private partial def numericTerm (scope : Scope) (raw : Expr) : MetaM String := do
  let e := raw.headBeta.consumeMData
  if e.isFVar then
    let some text := scope.lookup e.fvarId! | throwError "unbound numeric expression {e}"
    return text
  if e.getAppFn.isFVar then
    let args := e.getAppArgs
    unless args.size == 1 do throwError "opaque number view expected one argument"
    return (← numericTerm scope e.getAppFn) ++ "(" ++ (← numericTerm scope args[0]!) ++ ")"
  if e.isAppOfArity ``Prod.mk 4 then
    let args := e.getAppArgs
    requireType args[0]! intType
    requireType args[1]! intType
    return "(" ++ (← numericTerm scope args[2]!) ++ ", " ++ (← numericTerm scope args[3]!) ++ ")"
  if e.isAppOfArity ``LT.lt 4 then
    let args := e.getAppArgs
    requireType args[0]! intType
    requireType args[1]! (mkConst ``Int.instLTInt)
    requireType args[2]! (toExpr (0 : Int))
    return (← numericTerm scope args[3]!) ++ " > 0"
  if e.isAppOfArity ``rat_wf 1 then
    return (← numericTerm scope e.getAppArgs[0]!) ++ ".1 > 0"
  throwError "unsupported numeric representation {e}"

private def atConstructor (body ctor expectedDiscriminant : Expr) : MetaM Expr := do
  let some matcher ← matchMatcherApp? body | throwError "expected a representation matcher"
  unless matcher.discrs.size == 1 && matcher.remaining.isEmpty do
    throwError "unexpected representation matcher shape"
  requireType matcher.discrs[0]! expectedDiscriminant
  requireType (← inferType expectedDiscriminant) (← inferType ctor)
  let .reduced rhs ← reduceMatcher? { matcher with discrs := #[ctor] }.toExpr
    | throwError "constructor branch did not reduce at {ctor}"
  return rhs

private def checkCtors (typeName : Name) (constructors : List Name) : MetaM Unit := do
  let info ← getConstInfoInduct typeName
  unless info.ctors.length == constructors.length && info.ctors.all constructors.contains do
    throwError "unexpected representation variants for {typeName}"

private def compileNumeric (source : Name) (isRat isWf : Bool) : MetaM Record := do
  lambdaTelescope (← valOf source) fun formals body => do
    unless formals.size == 3 do throwError "numeric model must declare an opaque view argument"
    let big := formals[0]!
    let opaqueView := formals[1]!
    let destination := if isRat then pairType else intType
    forallTelescope (← inferType opaqueView) fun arguments ret => do
      unless arguments.size == 1 do throwError "invalid opaque view argument type"
      requireType (← inferType arguments[0]!) big
      requireType ret destination
    let ty := if isRat then ``ExactRat else ``ExactInt
    let smallCtor := if isRat then ``ExactRat.small else ``ExactInt.small
    let bigCtor := if isRat then ``ExactRat.big else ``ExactInt.big
    requireType (← inferType formals[2]!) (mkApp (mkConst ty) big)
    requireType (← inferType body) (if isWf then mkSort .zero else destination)
    checkCtors ty [smallCtor, bigCtor]
    let (smallPattern, smallCode) ←
      if isRat then
        withLocalDeclD `num intType fun num => withLocalDeclD `den intType fun den => do
          let small := mkApp3 (mkConst smallCtor) big num den
          let rhs ← atConstructor body small formals[2]!
          let mapping := if isWf then
            [(den.fvarId!, "den")]
          else [(num.fvarId!, "num as int"), (den.fvarId!, "den as int")]
          let pattern := if isWf then "{ num: _, den }" else "{ num, den }"
          return (pattern, ← numericTerm mapping rhs)
      else
        withLocalDeclD `v intType fun v => do
          let small := mkApp2 (mkConst smallCtor) big v
          return ("(v)", ← numericTerm [(v.fvarId!, "v as int")] (← atConstructor body small formals[2]!))
    let bigViewName := if isRat then "big_rat_view" else "big_int_view"
    let bigCode ← withLocalDeclD `b big fun b => do
      let value := mkApp2 (mkConst bigCtor) big b
      numericTerm [(b.fvarId!, "b"), (opaqueView.fvarId!, bigViewName)] (← atConstructor body value formals[2]!)
    let owner := if isRat then "ExactRat" else "ExactInt"
    let target := if isWf then "wf" else if isRat then "view_rat" else "view_int"
    let ret := if isWf then "bool" else if isRat then "(int, int)" else "int"
    let smallArm := "        " ++ owner ++ "::Small" ++ (if isRat then " " else "") ++ smallPattern ++ " => " ++ smallCode ++ ",\n"
    let rendered := "pub open spec fn " ++ target ++ "(&self) -> " ++ ret ++ " {\n    match *self {\n" ++
      smallArm ++ "        " ++ owner ++ "::Big(b) => " ++ bigCode ++ ",\n    }\n}"
    return ⟨if isRat then "num" else "int_num", owner, target, source, rendered⟩

def envRatWf (env : List Pair) : Prop :=
  ∀ i : Fin env.length, rat_wf (env.get i)

theorem envRatWf_ofLean (env : List Rat) : envRatWf (env.map ofRat) := by
  intro i
  simp only [List.get_eq_getElem, List.getElem_map]
  apply wf_ofRat

def gridWf (grid : List (Pair × Pair)) : Prop :=
  ∀ i : Fin grid.length,
    let p := grid.get i
    rat_wf p.1 ∧ rat_wf p.2 ∧ rat_le p.1 p.2

def gridCellOfLean (iv : CRV.RatInterval) : Pair × Pair := (ofRat iv.lo, ofRat iv.hi)

theorem gridWf_ofLean (grid : List CRV.RatInterval) : gridWf (grid.map gridCellOfLean) := by
  intro i
  simp only [List.get_eq_getElem, List.getElem_map, gridCellOfLean]
  refine ⟨wf_ofRat _, wf_ofRat _, ?_⟩
  rw [rat_le_iff (wf_ofRat _) (wf_ofRat _), value_ofRat, value_ofRat]
  exact grid[i.val].valid

def tailSign (phi : CRV.BoolNRA) (positive : Bool) : Bool :=
  if positive then CRV.evalTailSignPos phi else CRV.evalTailSignNeg phi

theorem tailSign_implies_decide (phi : CRV.BoolNRA) (positive : Bool) :
    tailSign phi positive = true → CRV.nraDecide1 phi = true := by
  intro h
  apply (CRV.nraDecide1_sound phi).mpr
  cases positive with
  | false =>
    exact ⟨-(CRV.cauchyBoundQ phi : ℝ), (CRV.tail_sign_neg_sound phi le_rfl).mp h⟩
  | true =>
    exact ⟨(CRV.cauchyBoundQ phi : ℝ), (CRV.tail_sign_pos_sound phi le_rfl).mp h⟩

theorem eitherTail_implies_decide (phi : CRV.BoolNRA) :
    (tailSign phi true || tailSign phi false) = true → CRV.nraDecide1 phi = true := by
  intro h
  rcases Bool.or_eq_true_iff.mp h with hp | hn
  · exact tailSign_implies_decide phi true hp
  · exact tailSign_implies_decide phi false hn

private def fieldOption (e self : Expr) : MetaM (String × String) := do
  let some head := e.getAppFn.constName? | throwError "expected a horizon field"
  let args ← appArgs e head 1
  requireType args[0]! self
  if head == ``HorizonPair.past then return ("past", "p")
  if head == ``HorizonPair.future then return ("future", "f")
  throwError "unsupported horizon field {e}"

private def lowerHorizonSide (self e : Expr) (isFinite : Bool) : MetaM String := do
  if isFinite then
    let args ← appArgs e ``Option.isSome 2
    requireType args[0]! pairType
    let (field, _) ← fieldOption args[1]! self
    return "self." ++ field ++ ".is_some()"
  let args ← appArgs e ``optionWf 1
  let (field, payloadName) ← fieldOption args[0]! self
  let body ← unfoldDefinition e
  checkCtors ``Option [``Option.none, ``Option.some]
  let none := mkApp (mkConst ``Option.none [.zero]) pairType
  let noneCase ← atConstructor body none args[0]!
  requireType noneCase (mkConst ``True)
  withLocalDeclD (Name.mkSimple payloadName) pairType fun x => do
    let someValue := mkApp2 (mkConst ``Option.some [.zero]) pairType x
    let someCase ← atConstructor body someValue args[0]!
    let args ← appArgs someCase ``rat_wf 1
    requireType args[0]! x
    return "(match self." ++ field ++ " {\n        Some(" ++ payloadName ++ ") => " ++ payloadName ++
      ".wf(),\n        None => true,\n    })"

private def compileHorizon (source : Name) (isFinite : Bool) : MetaM Record := do
  lambdaTelescope (← valOf source) fun formals body => do
    unless formals.size == 1 do throwError "horizon model expects one pair"
    requireType (← inferType formals[0]!) (mkConst ``HorizonPair)
    let args ← appArgs body (if isFinite then ``Bool.and else ``And) 2
    let left ← lowerHorizonSide formals[0]! args[0]! isFinite
    let right ← lowerHorizonSide formals[0]! args[1]! isFinite
    let target := if isFinite then "is_finite_spec" else "wf"
    return ⟨"formula", "HorizonPair", target, source,
      "pub open spec fn " ++ target ++ "(&self) -> bool {\n    " ++ left ++ " && " ++ right ++ "\n}"⟩

private def readIndexed (read : Expr) (item list idx : Expr) : MetaM Unit := do
  let args ← appArgs read ``List.get 3
  requireType args[0]! item
  requireType args[1]! list
  requireType args[2]! idx
  let len := mkApp2 (mkConst ``List.length [.zero]) item list
  requireType (← inferType idx) (mkApp (mkConst ``Fin) len)

private def compileEnv : MetaM Record := do
  lambdaTelescope (← valOf ``envRatWf) fun formals body => do
    unless formals.size == 1 do throwError "environment model expects one list"
    forallTelescope body fun indices pred => do
      unless indices.size == 1 do throwError "environment model expects one index"
      let args ← appArgs pred ``rat_wf 1
      readIndexed args[0]! pairType formals[0]! indices[0]!
      return ⟨"compiler", "", "env_rat_wf", ``envRatWf,
        "pub open spec fn env_rat_wf(env: Seq<ExactRat>) -> bool {\n" ++
        "    forall|k: int| 0 <= k < env.len() ==> (#[trigger] env[k]).wf()\n}"⟩

private def tupleField (e pair : Expr) : MetaM String := do
  let head := e.getAppFn.constName!
  unless head == ``Prod.fst || head == ``Prod.snd do
    throwError "expected a grid endpoint projection"
  let args ← appArgs e head 3
  requireType args[0]! pairType
  requireType args[1]! pairType
  requireType args[2]! pair
  return if head == ``Prod.fst then "lo" else "hi"

private partial def lowerGridCell (cell e : Expr) : MetaM String := do
  if e.isAppOfArity ``And 2 then
    let args := e.getAppArgs
    return (← lowerGridCell cell args[0]!) ++ " && " ++ (← lowerGridCell cell args[1]!)
  if e.isAppOfArity ``rat_wf 1 then
    return (← tupleField e.getAppArgs[0]! cell) ++ ".wf()"
  let args ← appArgs e ``rat_le 2
  let a ← tupleField args[0]! cell
  let b ← tupleField args[1]! cell
  return "rat_le(" ++ a ++ ".view_rat(), " ++ b ++ ".view_rat())"

private def compileGrid : MetaM Record := do
  lambdaTelescope (← valOf ``gridWf) fun formals body => do
    unless formals.size == 1 do throwError "grid model expects one list"
    let .forallE name idxTy formula _ := body | throwError "grid model expects one index"
    withLocalDeclD name idxTy fun index => do
      let .letE name cellTy read pred _ := formula.instantiate1 index
        | throwError "grid model must bind the indexed cell"
      let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) pairType pairType
      requireType cellTy pair
      readIndexed read pair formals[0]! index
      withLocalDeclD name cellTy fun cell => do
        let sample ← lowerGridCell cell (pred.instantiate1 cell)
        return ⟨"nra_interval_filter", "", "grid_intervals_wf_spec", ``gridWf,
          "pub open spec fn grid_intervals_wf_spec(grid: Seq<(ExactRat, ExactRat)>) -> bool {\n" ++
          "    forall|i: int| 0 <= i < grid.len() ==> {\n        let (lo, hi) = #[trigger] grid[i];\n" ++
          "        " ++ sample ++ "\n    }\n}"⟩

private def eqTrue (e : Expr) : MetaM Expr := do
  let args ← appArgs e ``Eq 3
  requireType args[0]! (mkConst ``Bool)
  requireType args[2]! (mkConst ``Bool.true)
  return args[1]!

private def compileTail : MetaM Record := do
  let source := ``tailSign_implies_decide
  let .thmInfo info ← getConstInfo source | throwError "tail implication needs a Lean theorem"
  forallTelescope info.type fun args goal => do
    unless args.size == 3 do throwError "expected tail formula, direction, and hypothesis"
    let hypothesis ← eqTrue (← inferType args[2]!)
    requireType hypothesis (mkApp2 (mkConst ``tailSign) args[0]! args[1]!)
    requireType (← eqTrue goal) (mkApp (mkConst ``CRV.nraDecide1) args[0]!)
    return ⟨"nra_interval_filter", "", "tail_sign_implies_exists_spec", source,
      "pub open spec fn tail_sign_implies_exists_spec(phi: BoolNRA, positive_inf: bool) -> bool {\n" ++
      "    tail_sign_spec(phi, positive_inf) ==> nra_decide_1_spec(phi)\n}"⟩

private def checkAxioms (name : Name) : MetaM Unit := do
  for usedAxiom in ← collectAxioms name do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains usedAxiom do
      throwError "unexpected axiom {usedAxiom} in {name}"


run_meta do
  let specs ← [(``ExactRat.viewRat, true, false), (``ExactRat.wf, true, true),
    (``ExactInt.viewInt, false, false)].mapM (fun (n, r, w) => compileNumeric n r w)
  let rest ← [compileHorizon ``HorizonPair.wf false, compileHorizon ``HorizonPair.isFinite true,
    compileEnv, compileGrid, compileTail].mapM id
  for model in [``ExactRat.wf_iff, ``HorizonPair.wf_ofLean, ``HorizonPair.isFinite_ofLean,
      ``envRatWf_ofLean, ``gridWf_ofLean] ++ (specs ++ rest).map (·.source) do
    checkAxioms model
  for spec in specs ++ rest do spec.print
  -- compileTail has checked the direction flag, the true hypothesis and the
  -- conclusion against the same formula. The Rust result also carries the
  -- exact Boolean value, including on the false branch.
  LeanVerus.emit "nra_interval_filter" "" "tail_sign_at_inf" "exec"
    (``tailSign_implies_decide).toString (String.intercalate "\n" [
      "pub fn tail_sign_at_inf(phi: &BoolNRA, positive_inf: bool) -> (res: Result<bool, NraEvalError>)",
      "    ensures",
      "        bool_nra_wf_spec(*phi) ==> match res {",
      "            Ok(b) => b == tail_sign_spec(*phi, positive_inf)",
      "                && tail_sign_implies_exists_spec(*phi, positive_inf),",
      "            Err(_) => false,",
      "        },"])

  let src := ``eitherTail_implies_decide
  checkAxioms src
  forallTelescope (← getConstInfo src).type fun xs goal => do
    unless xs.size == 2 do throwError "expected a formula and a disjunction of tail signs"
    let sides ← appArgs (← eqTrue (← inferType xs[1]!)) ``Bool.or 2
    for side in sides, dir in [true, false] do
      requireType side (mkApp2 (mkConst ``tailSign) xs[0]! (toExpr dir))
    requireType (← eqTrue goal) (mkApp (mkConst ``CRV.nraDecide1) xs[0]!)
  LeanVerus.emit "nra_interval_filter" "" "has_tail_witness" "exec" src.toString
    (String.intercalate "\n" [
      "pub(crate) fn has_tail_witness(phi: &BoolNRA) -> (found: bool)",
      "    requires bool_nra_wf_spec(*phi),",
      "    ensures",
      "        found == (tail_sign_spec(*phi, true) || tail_sign_spec(*phi, false)),",
      "        found ==> nra_decide_1_spec(*phi),"])

end LeanVerus.CoreRepresentation
