import Emit
import CrvBlock5.RqcLIA
import NumericLower

/-! Emit recursive LIA structure tests by compiling the elaborated Lean
constructor equations. The Rust ghost enums merge several source constructors.
The compiler checks all merged equations agree after erasing unused fields. -/

namespace LeanVerus.LiaStructure

open Lean Meta
open LeanVerus.Numeric

def maskLookup (mask : List Bool) (i : Nat) : Bool := (mask[i]?).getD false

theorem maskLookup_index (mask : List Bool) (i : Nat) :
    maskLookup mask i = if h : i < mask.length then mask[i] else false := by
  by_cases h : i < mask.length
  · simp [maskLookup, h]
  · simp [maskLookup, h]

theorem maskLookup_lift {W : Type} (ix : W → Nat) (mask : List Bool) (mark : Bool)
    (v : Option W) :
    maskLookup (mark :: mask) (v.elim 0 fun w => ix w + 1) =
      v.elim mark (fun w => maskLookup mask (ix w)) := by
  cases v <;> simp [maskLookup]

theorem maskLookup_empty (i : Nat) : maskLookup [] i = false := by
  simp [maskLookup]

/-- Erasing bound integer payloads preserves constant detection when later
control flow depends only on the presence of that payload. -/
theorem option_presence_bind {α β : Type} (opt : Option α) (next : α → Option β) (present : Bool)
    (h : ∀ x, (next x).isSome = present) :
    (opt.bind next).isSome = (opt.isSome && present) := by
  cases opt <;> simp [h]

private structure Variant where
  name : String
  fields : List (Nat × String)

private def formulaLayout (ctor : Name) : List Variant :=
  let v := fun name fields => [{name, fields : Variant}]
  match ctor.getString! with
  | "rel" => v "Rel" []
  | "tp" => v "Tp" [(0, "v")]
  | "neg" => v "Unary" [(0, "*p")]
  | "prev" | "once" | "next" | "eventually" => v "Unary" [(1, "*p")]
  | "conj" | "disj" => v "Binary" [(0, "*p"), (1, "*q")]
  | "since" | "until" => v "Binary" [(1, "*p"), (2, "*q")]
  | "exAdom" => v "ExAdom" [(0, "*p")]
  | "exZ" => v "ExZ" [(0, "*p")]
  | _ => []

private def atomLayout (ctor : Name) : List Variant :=
  match ctor.getString! with
  | "cmp" => [⟨"Cmp", [(1, "a"), (2, "b")]⟩]
  | "congr" => [⟨"Congr", [(0, "p")]⟩]
  | _ => []

private def polyLayout (ctor : Name) : List Variant :=
  match ctor.getString! with
  | "const" => [⟨"Const", []⟩]
  | "var" => [⟨"Var", [(0, "v")]⟩]
  | "add" | "sub" => [⟨"AddOrSub", [(0, "*a"), (1, "*b")]⟩]
  | "mul" => [⟨"Mul", [(0, "*a"), (1, "*b")]⟩]
  | _ => []

private def queryLayout (ctor : Name) : List Variant :=
  let v := fun name fields => [{name, fields : Variant}]
  match ctor.getString! with
  | "atom" | "rel" | "tp" => v "Leaf" []
  | "neg" | "adom" => v "Unary" [(0, "*p")]
  | "prev" | "once" | "next" | "eventually" => v "Unary" [(1, "*p")]
  | "conj" | "disj" => v "Binary" [(0, "*p"), (1, "*q")]
  | "since" | "until" => v "Binary" [(1, "*p"), (2, "*q")]
  | "project" => v "Project" []
  | _ => []

private def specs : List (Name × (String × Bool)) := [
  (``CRV.IntFormula.NoExZ, ("no_ex_z_view", false)),
  (``CRV.IntPoly.NoVarIn, ("int_poly_no_var_in", true)),
  (``CRV.IntPoly.LinearIn, ("int_poly_linear_in", true)),
  (``CRV.IntFormula.LinearInExZAux, ("linear_in_ex_z_view", true)),
  (``CRV.IntFormula.NoBoundExZTpAux, ("no_bound_ex_z_tp_view", true)),
  (``CRV.LiaQueryPlan.NoProject, ("lia_query_project_free", false))]

private def renderMask (parent : Expr) (e : Expr) : MetaM String := do
  if e == parent then return "mask"
  return ← lambdaTelescope e fun xs body => do
    unless xs.size == 1 do throwError "expected one binder for lifted target predicate: {e}"
    let v := xs[0]!
    let ty ← inferType v
    unless ty.isAppOfArity ``Option 1 do throwError "expected Option binder in target predicate: {ty}"
    let inner := ty.getAppArgs[0]!
    withLocalDeclD `w inner fun w => do
      let noVar ← mkAppOptM ``Option.none #[some inner]
      let oldVar ← mkAppM ``Option.some #[w]
      unless ← isDefEq (body.replaceFVar v oldVar) (mkApp parent w) do
        throwError "some branch of binder lift changes existing targets: {e}"
      let missing ← whnf (body.replaceFVar v noVar)
      if missing.isConstOf ``Bool.true then return "seq![true] + mask"
      else if missing.isConstOf ``Bool.false then return "seq![false] + mask"
      else throwError "none branch of binder lift is not a Boolean constant: {missing}"

private partial def render (scope : Scope) (predicate : Option Expr) (e : Expr) : MetaM Numeric.Term := do
  let e := e.consumeMData
  if e.isFVar then
    let some text := scope.lookup e.fvarId! | throwError "unbound structural term {e}"
    return ⟨text, 100⟩
  let args := e.getAppArgs
  if let some test := predicate then
    if e.getAppFn == test && args.size == 1 then
      return ⟨"is_ex_z_index(mask, " ++ (← render scope predicate args[0]!).code ++ ")", 100⟩
  let some f := e.getAppFn.constName? | throwError "unsupported structural term {e}"
  let emit := render scope predicate
  if e.isConstOf ``Bool.true then return ⟨"true", 100⟩
  if e.isConstOf ``Bool.false then return ⟨"false", 100⟩
  if args.size == 2 && [``Bool.and,``Bool.or].contains f then
    let conj := f == ``Bool.and
    let x ← emit args[0]!
    let y ← emit args[1]!
    return Numeric.Term.binary (if conj then "&&" else "||") (if conj then 30 else 20) x y
  if e.isAppOfArity ``Bool.not 1 then
    return ⟨"!" ++ (← emit args[0]!).atPrec 81, 80⟩
  if e.isAppOfArity ``Option.isSome 2 then
    let contents := args[1]!
    unless contents.isAppOfArity ``CRV.intPolyConstant 2 do throwError "unsupported option projection: {e}"
    return ⟨"int_poly_is_constant(" ++ (← emit contents.getAppArgs[1]!).code ++ ")", 100⟩
  if let some (name, needsMask) := specs.lookup f then
    let poly := f == ``CRV.IntPoly.LinearIn || f == ``CRV.IntPoly.NoVarIn
    unless args.size == (if poly then 3 else if needsMask then 4 else 3) do
      throwError "unsupported recursive application: {e}"
    let value ← emit args.back!
    let mask ← if needsMask then do
      let some test := predicate | throwError "missing outer target predicate: {e}"
      pure (", " ++ (← renderMask test args[args.size - 2]!))
    else pure ""
    return ⟨name ++ "(" ++ value.code ++ mask ++ ")", 100⟩
  throwError "unsupported structural term {e}"

private partial def renderPresence (scope : Scope) (e : Expr) : MetaM Numeric.Term := do
  let args := e.getAppArgs
  if e.isAppOfArity ``Option.some 2 then return ⟨"true", 100⟩
  if e.isAppOfArity ``Option.none 1 then return ⟨"false", 100⟩
  if e.isAppOfArity ``Pure.pure 4 then
    let someValue ← mkAppM ``Option.some #[args[3]!]
    unless ← isDefEq e someValue do throwError "nonstandard pure in constant detection: {e}"
    return ⟨"true", 100⟩
  if e.isAppOfArity ``CRV.intPolyConstant 2 then
    return ⟨"int_poly_is_constant(" ++ (← render scope none args[1]!).code ++ ")", 100⟩
  if e.isAppOfArity ``Bind.bind 6 then
    let canonical ← mkAppM ``Option.bind (args.extract 4 6)
    unless ← isDefEq e canonical do throwError "non-Option bind in constant detection: {e}"
    let lt ← renderPresence scope args[4]!
    let rt ← lambdaTelescope args[5]! fun xs body => do
      unless xs.size == 1 do throwError "expected one Option payload: {e}"
      -- Payloads do not get a runtime binding. If a Lean branch starts
      -- inspecting one to choose presence, the compiler fails closed.
      renderPresence scope body
    if rt.code == "true" then return lt
    return Numeric.Term.binary "&&" 30 lt rt
  throwError "unsupported integer-constant option: {e}"

private structure Equation where
  ctor : Name
  fields : Array Expr
  parent : Option Expr
  value : Expr

private def equations (decl type : Name) (hasPredicate : Bool)
    (compile : Equation → MetaM (List (String × String))) : MetaM (List (String × String)) := do
  let .inductInfo ty ← getConstInfo type | failure
  let some eqs ← getEqnsFor? decl | throwError "missing constructor equations for {decl}"
  let mut seen := #[]
  let mut output := []
  for eq in eqs do
    let (ctor, arms) ← forallTelescope (← getConstInfo eq).type fun xs body => do
      unless body.isAppOfArity ``Eq 3 do throwError "unsupported constructor equation for {decl}: {body}"
      let lhs := body.getAppArgs[1]!
      unless lhs.getAppFn.isConstOf decl do throwError "foreign constructor equation for {decl}: {body}"
      let inputs := lhs.getAppArgs
      let pat := inputs.back!
      let some ctor := pat.getAppFn.constName? | throwError "expected explicit source constructor: {pat}"
      let .ctorInfo info ← getConstInfo ctor | throwError "expected source constructor: {pat}"
      unless info.induct == type do throwError "unrelated constructor in {decl}: {pat}"
      let fields ← forallTelescope info.type fun params _ => do
        let actual := pat.getAppArgs
        unless params.size == actual.size && actual.size == info.numParams + info.numFields do
          throwError "incorrect constructor application: {pat}"
        let mut fields := #[]
        for i in [info.numParams:params.size] do
          let binderInfo := (← params[i]!.fvarId!.getDecl).binderInfo
          if binderInfo.isExplicit then fields := fields.push actual[i]!.consumeMData
        return fields
      unless fields.all xs.contains do
        throwError "nested or incomplete source constructor in {decl}: {pat}"
      let parent := if hasPredicate then some inputs[inputs.size-2]! else none
      if let some p := parent then
        unless p.isFVar && xs.contains p do throwError "expected a local target predicate: {p}"
      let rows ← compile ⟨ctor, fields, parent, body.getAppArgs[2]!⟩
      return (ctor, rows)
    if seen.contains ctor then throwError "duplicate source constructor in {decl}: {ctor}"
    seen := seen.push ctor
    output := output ++ arms
  unless ty.ctors.all seen.contains do throwError "missing source constructors in {decl}"
  return output

private def oneArm (projection : Variant) (row : Equation) (enumName : String)
    (presence := false) : MetaM (String × String) := do
  let mut scope : Scope := []
  let mut patArgs := #[]
  for (field, name) in projection.fields do
    let some x := row.fields[field]? | throwError "invalid Rust projection for constructor {row.ctor}"
    scope := scope ++ [(x.fvarId!, name)]
    patArgs := patArgs.push (name.dropWhile (· == '*')).toString
  let term ← if presence then renderPresence scope row.value else render scope row.parent row.value
  let args := if patArgs.isEmpty then "" else "(" ++ String.intercalate ", " patArgs.toList ++ ")"
  return (enumName ++ "::" ++ projection.name ++ args, term.code)

private def emitRecursive (decl type : Name) (name rustArg enumeration : String)
    (withMask : Bool) (layout : Name → List Variant) (presence := false) : MetaM Unit := do
  let rows ← equations decl type withMask fun row => do
    if row.ctor == ``CRV.IntFormula.atom then
      if row.value.isAppOfArity ``CRV.IntArithAtom.LinearIn 3
          && row.value.getAppArgs.back! == row.fields[0]! then
        unless some row.value.getAppArgs[1]! == row.parent do throwError "atom uses a different target mask"
        equations ``CRV.IntArithAtom.LinearIn ``CRV.IntArithAtom true fun ar => do
          (atomLayout ar.ctor).mapM fun variant => oneArm variant ar enumeration
      else
        let term ← render [] row.parent row.value
        return [(enumeration ++ "::Cmp(_, _)", term.code), (enumeration ++ "::Congr(_)", term.code)]
    else
      let variants := layout row.ctor
      unless !variants.isEmpty do throwError "no Rust projection for source constructor {row.ctor}"
      variants.mapM fun variant => do
        let arm ← oneArm variant row enumeration presence
        -- These payloads are absent from this predicate's source equation.
        -- Use wildcard patterns for the corresponding emitted arms.
        let pat := if name == "no_ex_z_view" && (variant.name == "Tp" || variant.name == "ExZ") then
            enumeration ++ "::" ++ variant.name ++ "(_)"
          else if name == "linear_in_ex_z_view" && variant.name == "Tp" then enumeration ++ "::Tp(_)"
          else if name == "int_poly_is_constant" && variant.name == "Var" then enumeration ++ "::Var(_)"
          else arm.1
        return (pat, arm.2)
  let mut combined : List (String × String) := []
  for (pat, rhs) in rows do
    if let some other := combined.lookup pat then
      unless rhs == other do throwError "different Lean equations merge into Rust pattern {pat}"
    else
      combined := combined ++ [(pat, rhs)]
  let args := if name == "int_poly_no_var_in" then
      "\n    " ++ rustArg ++ ": " ++ enumeration ++ ",\n    mask: Seq<bool>,\n"
    else
      rustArg ++ ": " ++ enumeration ++ if withMask then ", mask: Seq<bool>" else ""
  let arms := String.join (combined.map fun (pat, rhs) =>
    let rhs := if rhs.length > 100 then rhs.replace " || " "\n            || " else rhs
    "        " ++ pat ++ " => " ++ rhs ++ ",\n")
  let code := "pub open spec fn " ++ name ++ "(" ++ args ++ ") -> bool\n    decreases " ++ rustArg ++ ",\n{\n" ++
    "    match " ++ rustArg ++ " {\n" ++ arms ++ "    }\n}"
  LeanVerus.emit "lia_rqc_philly" "" name "spec" decl.toString code

private def emitMask : MetaM Unit := do
  let decl := ``maskLookup
  withBody decl ["mask", "v"] fun scope body => do
    unless body.isAppOfArity ``Option.getD 3 && body.getAppArgs[2]!.isConstOf ``Bool.false do
      throwError "expected lookup with a false out-of-range value"
    let get := body.getAppArgs[1]!
    unless get.isAppOfArity ``GetElem?.getElem? 7 do throwError "expected a bounded sequence lookup: {get}"
    let xs := get.getAppArgs
    let canonical ← mkAppM ``GetElem?.getElem? (xs.extract 5 7)
    unless ← isDefEq get canonical do throwError "nonstandard binder mask lookup: {get}"
    unless scope.lookup xs[5]!.fvarId! == some "mask" && scope.lookup xs[6]!.fvarId! == some "v" do
      throwError "mask lookup operands changed: {get}"
    LeanVerus.emit "lia_rqc_philly" "" "is_ex_z_index" "spec" decl.toString
      "pub open spec fn is_ex_z_index(mask: Seq<bool>, v: usize) -> bool {\n    (v as int) < mask.len() && mask[v as int]\n}"

private def wrapper (src : Name) (name core : String) (mask : Bool) : MetaM Unit := do
  if mask then
    let some body := (← getConstInfo src).value? | failure
    lambdaTelescope body fun xs call => do
      unless xs.size == 3 && call.getAppArgs.back! == xs[2]! do
        throwError "unexpected Lean LIA scope wrapper: {call}"
      let params := call.getAppArgs
      let expected := if core == "linear_in_ex_z_view" then ``CRV.IntFormula.LinearInExZAux else ``CRV.IntFormula.NoBoundExZTpAux
      unless call.isAppOfArity expected 4 do throwError "unexpected Lean LIA scope predicate: {call}"
      lambdaTelescope params[2]! fun _ result => do
        unless result.isConstOf ``Bool.false do throwError "non-empty initial target predicate: {call}"
  LeanVerus.emit "lia_rqc_philly" "" name "spec" src.toString
    ("pub open spec fn " ++ name ++ "(f: IntFormula) -> bool {\n    " ++
      core ++ "(int_formula_binder_view(f)" ++ (if mask then ", Seq::empty()" else "") ++ ")\n}")

def affineNoProject {σ : RV.Vocabulary} {V : Type} (q : Option (CRV.LiaQueryPlan σ V)) : Bool :=
  match q with
  | some body => body.NoProject
  | none => false

private def emitProjectWrapper : MetaM Unit := do
  let decl := ``affineNoProject
  let rows ← equations decl ``Option false fun row => do
    if row.ctor == ``Option.none then
      return [("None", (← render [] none row.value).code)]
    else
      let rhs ← render [(row.fields[0]!.fvarId!, "body")] none row.value
      return [("Some(body)", rhs.code)]
  let arms := String.join (rows.reverse.map fun (pat, rhs) => "        " ++ pat ++ " => " ++ rhs ++ ",\n")
  LeanVerus.emit "lia_rqc_philly" "" "lia_query_no_project_spec" "spec" decl.toString
    ("pub open spec fn lia_query_no_project_spec(q: LiaExecutableQuery) -> bool {\n" ++
      "    match lia_affine_query_view(q) {\n" ++ arms ++ "    }\n}")

-- A projected branch may not merge a preserving constructor with a rejecting
-- constructor, even when both equations type-check independently.
run_meta do
  let conflicting := fun ctor => if ctor == ``CRV.IntFormula.exZ then [⟨"Rel", []⟩] else formulaLayout ctor
  let rejected ← try
    emitRecursive ``CRV.IntFormula.NoExZ ``CRV.IntFormula "no_ex_z_view" "f"
      "IntFormulaBinderView" false conflicting
    pure false
  catch err =>
    unless (← err.toMessageData.toString).startsWith "different Lean equations merge" do throw err
    pure true
  unless rejected do throwError "expected conflicting LIA constructor projection to be rejected"

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``maskLookup_index, ``maskLookup_lift, ``maskLookup_empty, ``option_presence_bind] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitRecursive ``CRV.IntFormula.NoExZ ``CRV.IntFormula "no_ex_z_view" "f" "IntFormulaBinderView" false formulaLayout
  wrapper ``CRV.IntFormula.NoExZ "is_no_ex_z_spec" "no_ex_z_view" false
  LeanVerus.emit "lia_rqc_philly" "" "is_no_ex_z" "exec" (``CRV.IntFormula.NoExZ).toString
    "pub fn is_no_ex_z(f: &IntFormula) -> (res: bool)\n    ensures\n        res == is_no_ex_z_spec(*f),"
  emitMask
  emitRecursive ``CRV.IntPoly.NoVarIn ``CRV.IntPoly "int_poly_no_var_in" "p" "IntPolyLinearityView" true polyLayout
  emitRecursive ``CRV.intPolyConstant ``CRV.IntPoly "int_poly_is_constant" "p" "IntPolyLinearityView" false polyLayout true
  emitRecursive ``CRV.IntPoly.LinearIn ``CRV.IntPoly "int_poly_linear_in" "p" "IntPolyLinearityView" true polyLayout
  emitRecursive ``CRV.IntFormula.LinearInExZAux ``CRV.IntFormula "linear_in_ex_z_view" "f" "IntFormulaBinderView" true formulaLayout
  wrapper ``CRV.IntFormula.LinearInExZ "is_linear_in_ex_z_spec" "linear_in_ex_z_view" true
  emitRecursive ``CRV.IntFormula.NoBoundExZTpAux ``CRV.IntFormula "no_bound_ex_z_tp_view" "f" "IntFormulaBinderView" true formulaLayout
  wrapper ``CRV.IntFormula.NoBoundExZTp "has_no_bound_ex_z_tp_spec" "no_bound_ex_z_tp_view" true
  LeanVerus.emit "lia_rqc_philly" "" "has_no_bound_ex_z_tp" "exec" (``CRV.IntFormula.NoBoundExZTp).toString
    "pub fn has_no_bound_ex_z_tp(f: &IntFormula) -> (res: bool)\n    ensures\n        res == has_no_bound_ex_z_tp_spec(*f),"
  emitRecursive ``CRV.LiaQueryPlan.NoProject ``CRV.LiaQueryPlan "lia_query_project_free" "q" "LiaQueryProjectView" false queryLayout
  emitProjectWrapper

end LeanVerus.LiaStructure
