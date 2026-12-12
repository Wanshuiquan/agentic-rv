import Emit
import CrvBlock3.CompilerSoundness
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.RealAst

private inductive Shape where
  | atom | relation | tp
  | unary (op : String) (timed : Bool)
  | binary (op : String) (timed : Bool)

private structure Constructor where
  coreName : Name
  queryName : Name
  execName : String
  queryTarget : String
  shape : Shape

private def constructors : List Constructor := [
  ⟨``CRV.CoreFormula.atom, ``CRV.QueryPlan.atom, "Atom", "Atom", .atom⟩,
  ⟨``CRV.CoreFormula.rel, ``CRV.QueryPlan.rel, "Rel", "Rel", .relation⟩,
  ⟨``CRV.CoreFormula.tp, ``CRV.QueryPlan.tp, "Tp", "Tp", .tp⟩,
  ⟨``CRV.CoreFormula.neg, ``CRV.QueryPlan.neg, "Neg", "Neg", .unary "Neg" false⟩,
  ⟨``CRV.CoreFormula.conj, ``CRV.QueryPlan.conj, "Conj", "Conj", .binary "Conj" false⟩,
  ⟨``CRV.CoreFormula.disj, ``CRV.QueryPlan.disj, "Disj", "Disj", .binary "Disj" false⟩,
  ⟨``CRV.CoreFormula.prev, ``CRV.QueryPlan.prev, "Prev", "Prev", .unary "Prev" true⟩,
  ⟨``CRV.CoreFormula.once, ``CRV.QueryPlan.once, "Once", "Once", .unary "Once" true⟩,
  ⟨``CRV.CoreFormula.since, ``CRV.QueryPlan.since, "Since", "Since", .binary "Since" true⟩,
  ⟨``CRV.CoreFormula.next, ``CRV.QueryPlan.next, "Next", "Next", .unary "Next" true⟩,
  ⟨``CRV.CoreFormula.eventually, ``CRV.QueryPlan.eventually, "Eventually", "Eventually", .unary "Eventually" true⟩,
  ⟨``CRV.CoreFormula.until, ``CRV.QueryPlan.until, "Until", "Until", .binary "Until" true⟩,
  ⟨``CRV.CoreFormula.exAdom, ``CRV.QueryPlan.adom, "ExAdom", "Adom", .unary "ExAdom" false⟩,
  ⟨``CRV.CoreFormula.exR, ``CRV.QueryPlan.project, "ExR", "Project", .unary "ExR" false⟩
]

private def Shape.fields : Shape → Nat
  | .atom | .tp => 1
  | .relation => 2
  | .unary _ timed => if timed then 2 else 1
  | .binary _ timed => if timed then 3 else 2

private def checkCtors (model : Name) (mapping : List (Name × Nat)) : MetaM Unit := do
  let info ← getConstInfoInduct model
  let seen := mapping.map Prod.fst
  unless seen.Nodup && seen.length == info.ctors.length && info.ctors.all seen.contains do
    throwError "incomplete constructor mapping for {model}"
  for (n, fields) in mapping do
    let sig ← getConstInfoCtor n
    unless sig.induct == model && sig.numFields == fields + (if model == ``RV.Poly || model == ``CRV.ConstAffineExpr then 0 else 1) do
      throwError "unsupported layout for {n} ({sig.numFields} source fields)"

private def pattern (ty name : String) (shape : Shape) : String :=
  ty ++ "::" ++ name ++ match shape with
  | .atom => "(a)"
  | .relation => " { rel, args }"
  | .tp => "(v)"
  | .unary _ false => "(p)"
  | .unary _ true => "(iv, p)"
  | .binary _ false => "(p, q)"
  | .binary _ true => "(iv, p, q)"

private def unaryTag (op : String) (timed : Bool) : String :=
  "LraUnary::" ++ op ++ if timed then "(iv)" else ""

private def binaryTag (op : String) (timed : Bool) : String :=
  "LraBinary::" ++ op ++ if timed then "(iv)" else ""

private def emitSpec (mod name : String) (source : Name) (code : String) : IO Unit :=
  LeanVerus.emit mod "" name "spec" source.toString ("pub open spec fn " ++ name ++ code)

private def genProjection (query optional : Bool) : MetaM Unit := do
  let (model, rustIn, rustOut, name) :=
    if query then
      if optional then (``CRV.QueryPlan, "QueryPlan", "LraFormula", "lra_query_formula_view")
      else (``CRV.QueryPlan, "QueryPlan", "LraEvalTree", "lra_affine_eval_tree")
    else (``CRV.CoreFormula, "CoreFormula", "LraFormula", "lra_formula_view")
  let moduleName := if rustOut == "LraEvalTree" then "compiler" else "lra_rqc_philly"
  let key (c : Constructor) := if query then c.queryName else c.coreName
  checkCtors model (constructors.map fun c => (key c, c.shape.fields))
  let arg := if query then "q" else "f"
  let poly := if query then "lra_affine_poly_view" else "lra_poly_view"
  let opt (s : String) := if optional then "Some(" ++ s ++ ")" else s
  let recur (s : String) := name ++ "(*" ++ s ++ ")"
  let arms := constructors.map fun c =>
    let pat := pattern rustIn (if query then c.queryTarget else c.execName) c.shape
    let rhs := match c.shape with
      | .atom => opt (s!"{rustOut}::Atom(a.op, {poly}(a.lhs), {poly}(a.rhs))")
      | .relation =>
        if optional then
          "if forall|k: int| 0 <= k < args@.len() ==> #[trigger] lra_affine_var(args@[k]).is_some() {
" ++
          "            Some(LraFormula::Rel(rel@, Seq::new(args@.len(), |k: int| lra_affine_var(args@[k]).unwrap())))
" ++
          "        } else {
            None
        }"
        else
          let value := if query then poly ++ "(args@[k])" else "args@[k] as int"
          s!"{rustOut}::Rel(rel@, Seq::new(args@.len(), |k: int| {value}))"
      | .tp => opt (s!"{rustOut}::Tp(v as int)")
      | .unary op timed =>
        let tag := unaryTag op timed
        if optional then s!"lra_affine_unary({tag}, {recur "p"})"
        else s!"{rustOut}::Unary({tag}, Box::new({recur "p"}))"
      | .binary op timed =>
        let tag := binaryTag op timed
        if optional then s!"lra_affine_binary({tag}, {recur "p"}, {recur "q"})"
        else s!"{rustOut}::Binary({tag}, Box::new({recur "p"}), Box::new({recur "q"}))"
    "        " ++ pat ++ " => " ++ rhs ++ ",
"
  let outTy := if optional then "Option<LraFormula>" else rustOut
  let code := s!"({arg}: {rustIn}) -> {outTy}
    decreases {arg},
" ++ "{
    match " ++ arg ++ " {
" ++
    String.join arms ++ "    }
}"
  emitSpec moduleName name model code

private def queryConstructors : List (Name × String × Shape) := [
  (``CRV.ExecutableQuery.neg, "Neg", .unary "Neg" false),
  (``CRV.ExecutableQuery.adom, "Adom", .unary "ExAdom" false),
  (``CRV.ExecutableQuery.prev, "Prev", .unary "Prev" true),
  (``CRV.ExecutableQuery.next, "Next", .unary "Next" true),
  (``CRV.ExecutableQuery.once, "Once", .unary "Once" true),
  (``CRV.ExecutableQuery.eventually, "Eventually", .unary "Eventually" true),
  (``CRV.ExecutableQuery.conj, "Conj", .binary "Conj" false),
  (``CRV.ExecutableQuery.disj, "Disj", .binary "Disj" false),
  (``CRV.ExecutableQuery.since, "Since", .binary "Since" true),
  (``CRV.ExecutableQuery.until, "Until", .binary "Until" true)
]

private def genExecProjection (optional : Bool) : MetaM Unit := do
  let model := ``CRV.ExecutableQuery
  checkCtors model ([ (``CRV.ExecutableQuery.affine, 1), (``CRV.ExecutableQuery.parametric, 1)] ++
    queryConstructors.map (fun (n, _, s) => (n, s.fields)))
  if optional then
    emitSpec "lra_rqc_philly" "lra_affine_query_view" model
      "(body: ExecutableQuery) -> Option<LraFormula> {
    match body {
        ExecutableQuery::Affine(q) => lra_query_formula_view(q),
        _ => None,
    }
}"
  else
    let branches := queryConstructors.map fun (_, ctor, s) =>
      let rhs := match s with
        | .unary op timed => s!"LraEvalTree::Unary({unaryTag op timed}, Box::new(lra_query_eval_tree(*p)))"
        | .binary op timed => s!"LraEvalTree::Binary({binaryTag op timed}, Box::new(lra_query_eval_tree(*p)), Box::new(lra_query_eval_tree(*q)))"
        | _ => ""
      "        " ++ pattern "ExecutableQuery" ctor s ++ " => " ++ rhs ++ ",
"
    if branches.any (fun s => s.endsWith "=> ,
") then throwError "unsupported executable constructor"
    emitSpec "compiler" "lra_query_eval_tree" model
      ("(q: ExecutableQuery) -> LraEvalTree
    decreases q,
{
    match q {
" ++
      "        ExecutableQuery::Affine(p) => lra_affine_eval_tree(p),
" ++
      "        ExecutableQuery::Parametric(m) => LraEvalTree::Matrix(m),
" ++
      String.join branches ++ "    }
}")

private abbrev Scope := List (FVarId × String)

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def var (scope : Scope) (e : Expr) : MetaM String := do
  let .fvar id := e.consumeMData | throwError "expected a constructor field: {e}"
  let some name := scope.lookup id | throwError "unknown formula field {e}"
  return name

private partial def pastTerm (scope : Scope) (e : Expr) : MetaM String := do
  if e.isConstOf ``Bool.true then return "true"
  if e.isConstOf ``Bool.false then return "false"
  if e.isAppOfArity ``Bool.and 2 then
    let args := e.getAppArgs
    return (← pastTerm scope args[0]!) ++ " && " ++ (← pastTerm scope args[1]!)
  let recCall ← appArgs e ``CRV.CoreFormula.PastOnly 3
  return "lra_past_only(*" ++ (← var scope recCall[2]!) ++ ")"

private def genPastOnly : MetaM Unit := do
  let source := ``CRV.CoreFormula.PastOnly
  let some equations ← getEqnsFor? source | throwError "missing PastOnly source equations"
  let branches ← equations.toList.mapM fun equation => do
    forallTelescope (← getConstInfo equation).type fun _ goal => do
      let eq ← appArgs goal ``Eq 3
      let arg := (← appArgs eq[1]! source 3)[2]!
      let ctor := arg.getAppFn.constName!
      let some c := constructors.find? (·.coreName == ctor) | throwError "unknown formula case {ctor}"
      let args ← appArgs arg ctor (c.shape.fields + 2)
      let bind (e : Expr) (name : String) := (e.fvarId!, name)
      let scope := match c.shape with
        | .unary .. => [bind args.back! "p"]
        | .binary .. => [bind args[args.size - 2]! "p", bind args.back! "q"]
        | _ => []
      let rhs ← pastTerm scope eq[2]!
      let uses (name : String) := (rhs.splitOn ("*" ++ name)).length > 1
      let p := if uses "p" then "p" else "_"
      let q := if uses "q" then "q" else "_"
      let pattern := match c.shape with
        | .atom => "LraFormula::Atom(_, _, _)"
        | .relation => "LraFormula::Rel(_, _)"
        | .tp => "LraFormula::Tp(_)"
        | .unary op timed => "LraFormula::Unary(" ++
            ("LraUnary::" ++ op ++ if timed then "(_)" else "") ++ ", " ++ p ++ ")"
        | .binary op timed => "LraFormula::Binary(" ++
            ("LraBinary::" ++ op ++ if timed then "(_)" else "") ++ ", " ++ p ++ ", " ++ q ++ ")"
      return (ctor, pattern, rhs)
  checkCtors ``CRV.CoreFormula (branches.map (fun (n,_,_) => (n,
    ((constructors.find? (·.coreName == n)).map (·.shape.fields)).getD 0)))
  let bodies := (branches.map (fun (_, _, b) => b)).eraseDups
  let arms := bodies.map fun body =>
    let patterns := branches.filterMap fun (_, p, b) => if b == body then some p else none
    "        " ++ String.intercalate "
            | " patterns ++ " => " ++ body ++ ",
"
  emitSpec "compiler" "lra_past_only" source
    ("(f: LraFormula) -> bool
    decreases f,
{
    match f {
" ++ String.join arms ++ "    }
}")
  emitSpec "compiler" "formula_past_only_spec" source
    "(f: CoreFormula) -> bool {
    lra_past_only(lra_formula_view(f))
}"

private def compileNoExR : MetaM Unit := do
  let source := ``CRV.lraNoExR
  let model ← getConstInfo source
  forallTelescope model.type fun xs target => do
    unless xs.size == 3 && target.isConstOf ``Bool do
      throwError "expected Lean's structural real-binder test"
    let ty ← inferType xs[2]!
    unless ty.isAppOfArity ``CRV.CoreFormula 2 do throwError "expected a source formula"
  LeanVerus.emit "lra_rqc_philly" "" "is_no_ex_r" "exec" source.toString
    "pub fn is_no_ex_r(f: &CoreFormula) -> (result: bool)
    ensures
        result == is_no_ex_r_spec(*f),"


run_meta do
  genProjection false false
  genProjection true true
  genProjection true false
  genExecProjection true
  genExecProjection false
  genPastOnly
  compileNoExR

end LeanVerus.RealAst
