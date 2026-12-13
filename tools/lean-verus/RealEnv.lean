import Emit
import CrvBlock3.CompilerSoundness

open Lean Meta

namespace LeanVerus.RealEnv

/-- Finite environments store free variables below their capacity. A bound
occurrence requires no input entry. The runtime index requirement saturates. -/
def varNeed (cap depth index : Nat) : Nat :=
  if index < depth then 0 else min cap (index - depth + 1)

inductive Polynomial where
  | constant (wf : Bool)
  | var (index : Nat)
  | binary (p q : Polynomial)

def Polynomial.wf : Polynomial → Bool
  | .constant wf => wf
  | .var _ => true
  | .binary l r => l.wf && r.wf

def Polynomial.need (cap depth : Nat) : Polynomial → Nat
  | .constant _ => 0
  | .var v => varNeed cap depth v
  | .binary l r => max (l.need cap depth) (r.need cap depth)

inductive Matrix where
  | atom (slope : Option Polynomial) (bound : Polynomial)
  | neg (p : Matrix)
  | binary (p q : Matrix)

def Matrix.wf : Matrix → Bool
  | .atom a b => b.wf && a.elim true Polynomial.wf
  | .neg p => p.wf
  | .binary p q => p.wf && q.wf

def Matrix.need (cap depth : Nat) : Matrix → Nat
  | .atom a b => max (a.elim 0 (Polynomial.need cap depth)) (b.need cap depth)
  | .neg p => p.need cap depth
  | .binary p q => max (p.need cap depth) (q.need cap depth)

/-- Group temporal constructors by arity. Their interval guards are computed
separately. Bound-variable depth changes only at an actual binder. -/
inductive Tree where
  | atom (l r : Polynomial)
  | rel (args : List Polynomial)
  | tp (v : Nat)
  | matrix (m : Matrix)
  | unary (binder valid : Bool) (p : Tree)
  | binary (valid : Bool) (p q : Tree)

def relArgsWf (args : List Polynomial) : Bool := args.all Polynomial.wf

def Tree.wf : Tree → Bool
  | .atom l r => l.wf && r.wf
  | .rel args => relArgsWf args
  | .tp _ => true
  | .matrix m => m.wf
  | .unary _ valid p => p.wf && valid
  | .binary valid p q => p.wf && q.wf && valid

def Tree.need (cap : Nat) : (depth : Nat) → Tree → Nat
  | d, .atom l r => max (l.need cap d) (r.need cap d)
  | d, .rel args => (args.map (Polynomial.need cap d)).foldr max 0
  | d, .tp v => varNeed cap d v
  | d, .matrix m => m.need cap d
  | d, .unary binder _ p => p.need cap (if binder then d + 1 else d)
  | d, .binary _ p q => max (p.need cap d) (q.need cap d)

def sourceNeed (cap : Nat) (f : Tree) : Nat := f.need cap 0
def queryNeed (cap : Nat) (q : Tree) : Nat := q.need cap 0
def queryWf (q : Tree) : Bool := q.wf

private def expect (actual want : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual want) do
    throwError "expected {want}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def emitSpec (name : String) (source : Name) (code : String) : IO Unit :=
  LeanVerus.emit "compiler" "" name "spec" source.toString ("pub open spec fn " ++ name ++ code)

private def genVarNeed : MetaM Unit := do
  let source := ``varNeed
  let .defnInfo info ← getConstInfo source | throwError "expected a variable requirement definition"
  lambdaTelescope info.value fun xs rhs => do
    unless xs.size == 3 do throwError "unexpected variable requirement parameters"
    let it ← appArgs rhs ``ite 5
    expect it[1]! (← mkAppM ``LT.lt #[xs[2]!, xs[1]!])
    expect it[3]! (toExpr (0 : Nat))
    let clip ← appArgs it[4]! ``Min.min 4
    expect clip[2]! xs[0]!
    let delta ← mkAppM ``HSub.hSub #[xs[2]!, xs[1]!]
    expect clip[3]! (← mkAppM ``HAdd.hAdd #[delta, toExpr (1 : Nat)])
  emitSpec "lra_var_need" source
    ("(v: int, depth: nat, cap: nat) -> nat {
    if v < depth {
        0
" ++
      "    } else if v - (depth as int) + 1 > cap {
        cap
" ++
      "    } else {
        (v - (depth as int) + 1) as nat
    }
}")

private abbrev Scope := List (FVarId × String)

private def var (scope : Scope) (e : Expr) : MetaM String := do
  let .fvar id := e.consumeMData | throwError "expected an environment model variable, found {e}"
  let some name := scope.lookup id | throwError "unbound environment model variable {e}"
  return name

private inductive Worker where
  | polyNeed | matrixNeed | treeNeed | matrixWf | treeWf
  deriving BEq

private def Worker.source : Worker → Name
  | .polyNeed => ``Polynomial.need
  | .matrixNeed => ``Matrix.need
  | .treeNeed => ``Tree.need
  | .matrixWf => ``Matrix.wf
  | .treeWf => ``Tree.wf

private def Worker.rust : Worker → String
  | .polyNeed => "lra_poly_need"
  | .matrixNeed => "lra_matrix_need"
  | .treeNeed => "lra_eval_tree_need"
  | .matrixWf => "lra_matrix_wf"
  | .treeWf => "lra_eval_tree_wf"

private def Worker.needed (w : Worker) : Bool :=
  w == .polyNeed || w == .matrixNeed || w == .treeNeed

private structure Layout where
  kind : Name
  pattern : String
  names : Array String

private def layouts (w : Worker) : List Layout :=
  if w == .polyNeed then [
    ⟨``Polynomial.constant, "LraPoly::Const(_) | LraPoly::MalformedConst", #["_"]⟩,
    ⟨``Polynomial.var, "LraPoly::Var(v)", #["v"]⟩,
    ⟨``Polynomial.binary, "LraPoly::Add(l, r) | LraPoly::Sub(l, r) | LraPoly::Mul(l, r)", #["*l", "*r"]⟩]
  else if w == .matrixNeed || w == .matrixWf then [
    ⟨``Matrix.atom, "ParametricMatrix::Atom(a)", #["a.slope", "a.bound"]⟩,
    ⟨``Matrix.neg, "ParametricMatrix::Neg(p)", #["*p"]⟩,
    ⟨``Matrix.binary, "ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q)", #["*p", "*q"]⟩]
  else [
    ⟨``Tree.atom, "LraEvalTree::Atom(_, l, r)", #["l", "r"]⟩,
    ⟨``Tree.rel, "LraEvalTree::Rel(_, args)", #["args"]⟩,
    ⟨``Tree.tp, if w.needed then "LraEvalTree::Tp(v)" else "LraEvalTree::Tp(_)", #["v"]⟩,
    ⟨``Tree.matrix, "LraEvalTree::Matrix(m)", #["m"]⟩,
    ⟨``Tree.unary, "LraEvalTree::Unary(op, p)", #["binder", "valid", "*p"]⟩,
    ⟨``Tree.binary, if w.needed then "LraEvalTree::Binary(_, p, q)" else "LraEvalTree::Binary(op, p, q)", #["valid", "*p", "*q"]⟩
  ]

private def Worker.targetType (w : Worker) : String :=
  if w == .polyNeed then "LraPoly"
  else if w == .matrixNeed || w == .matrixWf then "ParametricMatrix"
  else "LraEvalTree"

private partial def lower (scope : Scope) (cap : Option Expr) (e : Expr) : MetaM String := do
  let e := e.headBeta.consumeMData
  if e.isFVar then return ← var scope e
  if e.isConstOf ``Bool.true then return "true"
  if ← isDefEq e (toExpr (0 : Nat)) then return "0"
  let args := e.getAppArgs
  let emit := lower scope cap
  if e.isAppOfArity ``Max.max 4 then
    expect e (← mkAppM ``Max.max #[args[2]!, args[3]!])
    return "lra_need_max(" ++ (← emit args[2]!) ++ ", " ++ (← emit args[3]!) ++ ")"
  if e.isAppOfArity ``Bool.and 2 then
    return (← emit args[0]!) ++ " && " ++ (← emit args[1]!)
  if e.isAppOfArity ``varNeed 3 then
    let some cap := cap | throwError "variable requirements need a capacity"
    expect args[0]! cap
    return "lra_var_need(" ++ (← emit args[2]!) ++ ", " ++ (← emit args[1]!) ++ ", cap)"
  if e.isAppOfArity ``Polynomial.need 3 || e.isAppOfArity ``Matrix.need 3 || e.isAppOfArity ``Tree.need 3 then
    let some cap := cap | throwError "requirements need a capacity"
    expect args[0]! cap
    let p ← emit args[2]!
    let dep ← emit args[1]!
    let name :=
      if e.isAppOf ``Polynomial.need then "lra_poly_need"
      else if e.isAppOf ``Matrix.need then "lra_matrix_need"
      else "lra_eval_tree_need"
    let p := if p.startsWith "a." then "lra_poly_view(" ++ p ++ ")" else p
    if dep == "binderDepth" then
      return "match op {
            LraUnary::ExAdom | LraUnary::ExR => " ++ name ++
        "(" ++ p ++ ", depth + 1, cap),
            _ => " ++ name ++ "(" ++ p ++ ", depth, cap),
        }"
    return name ++ "(" ++ p ++ ", " ++ dep ++ ", cap)"
  if e.isAppOfArity ``Polynomial.wf 1 || e.isAppOfArity ``Matrix.wf 1 || e.isAppOfArity ``Tree.wf 1 then
    let name :=
      if e.isAppOf ``Polynomial.wf then "lra_poly_wf"
      else if e.isAppOf ``Matrix.wf then "lra_matrix_wf"
      else "lra_eval_tree_wf"
    let p ← emit args[0]!
    let p := if p.startsWith "a." then "lra_poly_view(" ++ p ++ ")" else p
    return name ++ "(" ++ p ++ ")"
  if e.isAppOfArity ``Option.elim 5 then
    let p ← emit args[2]!
    let noneArm ← emit args[3]!
    let someArm ← withLocalDeclD `p (mkConst ``Polynomial) fun x =>
      lower ((x.fvarId!, "a.p") :: scope) cap (mkApp args[4]! x).headBeta
    return "match " ++ p ++ " { Some(p) => " ++ someArm.replace "a.p" "p" ++ ", None => " ++ noneArm ++ " }"
  if e.isAppOfArity ``ite 5 then
    let check ← appArgs args[1]! ``Eq 3
    expect check[2]! (mkConst ``Bool.true)
    unless (← var scope check[1]!) == "binder" do throwError "expected a binder-depth branch"
    let addition ← appArgs args[3]! ``HAdd.hAdd 6
    expect args[3]! (← mkAppM ``HAdd.hAdd #[args[4]!, toExpr (1 : Nat)])
    unless (← var scope addition[4]!) == "depth" do throwError "expected increment of depth"
    return "binderDepth"
  if e.isAppOfArity ``relArgsWf 1 then
    return "lra_rel_args_wf(" ++ (← var scope args[0]!) ++ ")"
  if e.isAppOfArity ``List.foldr 5 then
    let mapped ← appArgs args[4]! ``List.map 4
    expect args[0]! (mkConst ``Nat)
    expect args[1]! (mkConst ``Nat)
    expect args[3]! (toExpr (0 : Nat))
    withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
      expect (mkApp2 args[2]! x y) (← mkAppM ``Max.max #[x,y])
    expect mapped[0]! (mkConst ``Polynomial)
    expect mapped[1]! (mkConst ``Nat)
    let list ← var scope mapped[3]!
    let body ← withLocalDeclD `p (mkConst ``Polynomial) fun p =>
      lower ((p.fvarId!, list ++ "[k]") :: scope) cap (mkApp mapped[2]! p).headBeta
    return "lra_needs_max(Seq::new(" ++ list ++ ".len(), |k: int| " ++ body ++ "))"
  throwError "unsupported environment model expression {e}"

private def compileWorker (w : Worker) : MetaM Unit := do
  let source := w.source
  let some equations ← getEqnsFor? source | throwError "missing equations for {source}"
  let layouts := layouts w
  let branches ← equations.toList.mapM fun equation => do
    forallTelescope (← getConstInfo equation).type fun _ goal => do
      let eq ← appArgs goal ``Eq 3
      let call ← appArgs eq[1]! source (if w.needed then 3 else 1)
      let ctor := call.back!.getAppFn.constName!
      let some layout := layouts.find? (·.kind == ctor) | throwError "unmapped environment model constructor {ctor}"
      let args ← appArgs call.back! ctor layout.names.size
      let mut scope : Scope := []
      for e in args, n in layout.names do
        unless e.isFVar do throwError "environment model expects constructor variables"
        if n != "_" then scope := (e.fvarId!, n) :: scope
      if w.needed then scope := (call[1]!.fvarId!, "depth") :: scope
      let rhs ← lower scope (if w.needed then some call[0]! else none) eq[2]!
      let rhs :=
        if w == .treeWf && ctor == ``Tree.unary then
          rhs.replace "valid" ("match op {
            LraUnary::Prev(iv) | LraUnary::Once(iv) | LraUnary::Next(iv) | LraUnary::Eventually(iv) =>
" ++
            "                iv.well_formed_spec(),
            _ => true,
        }")
        else if w == .treeWf && ctor == ``Tree.binary then
          rhs.replace "valid" ("match op {
            LraBinary::Since(iv) | LraBinary::Until(iv) => iv.well_formed_spec(),
" ++
            "            _ => true,
        }")
        else rhs
      return (ctor, "        " ++ layout.pattern ++ " => " ++ rhs ++ ",
")
  let seen := branches.map Prod.fst
  unless seen.Nodup && seen.length == layouts.length && layouts.all (fun l => seen.contains l.kind) do
    throwError "incomplete environment model constructor mapping"
  let parameter := if w == .polyNeed then "p" else if w == .matrixNeed || w == .matrixWf then "m" else "f"
  let signature := "(" ++ parameter ++ ": " ++ w.targetType ++
    (if w.needed then ", depth: nat, cap: nat) -> nat" else ") -> bool")
  emitSpec w.rust source (signature ++ "
    decreases " ++ parameter ++ ",
{
    match " ++ parameter ++
    " {
" ++ String.join (branches.map Prod.snd) ++ "    }
}")

private def compileWrapper (source : Name) (target ty argument projection : String) (need : Bool) (exact : Bool := false) : MetaM Unit := do
  let .defnInfo info ← getConstInfo source | throwError "missing wrapper model {source}"
  lambdaTelescope info.value fun xs rhs => do
    if need then
      unless xs.size == 2 do throwError "unexpected requirement wrapper arity"
      let call ← appArgs rhs ``Tree.need 3
      expect call[0]! xs[0]!
      expect call[1]! (toExpr (0 : Nat))
      expect call[2]! xs[1]!
    else
      unless xs.size == 1 do throwError "unexpected validity wrapper arity"
      let call ← appArgs rhs ``Tree.wf 1
      expect call[0]! xs[0]!
  emitSpec target source ("(" ++ argument ++ ": " ++ ty ++ ") -> " ++ (if need then "nat" else "bool") ++
    " {
    " ++ (if need then "lra_eval_tree_need(" else "lra_eval_tree_wf(") ++ projection ++
    (if exact then ", 0, (usize::MAX as nat) + 1" else if need then ", 0, usize::MAX as nat" else "") ++ ")
}")

private def compileRelArgsWf : MetaM Unit := do
  let source := ``relArgsWf
  let .defnInfo info ← getConstInfo source | throwError "expected relation argument validity definition"
  lambdaTelescope info.value fun xs rhs => do
    unless xs.size == 1 do throwError "unexpected relation argument parameters"
    let args ← appArgs rhs ``List.all 3
    expect args[0]! (mkConst ``Polynomial)
    expect args[1]! xs[0]!
    expect args[2]! (mkConst ``Polynomial.wf)
  emitSpec "lra_rel_args_wf" source
    "(args: Seq<LraPoly>) -> bool {
    forall|k: int| 0 <= k < args.len() ==> lra_poly_wf(#[trigger] args[k])
}"

run_meta do
  genVarNeed
  compileRelArgsWf
  for w in [Worker.polyNeed, .matrixNeed, .matrixWf, .treeNeed, .treeWf] do compileWorker w
  compileWrapper ``sourceNeed "core_formula_min_env_spec" "CoreFormula" "f"
    "lra_formula_eval_tree(lra_formula_view(f))" true
  -- Every source variable index is a usize. MAX + 1 bounds the exact
  -- environment requirement, even before subtracting the binder depth.
  compileWrapper ``sourceNeed "core_formula_exact_env_spec" "CoreFormula" "f"
    "lra_formula_eval_tree(lra_formula_view(f))" true true
  compileWrapper ``queryNeed "lra_query_min_env_spec" "ExecutableQuery" "q" "lra_query_eval_tree(q)" true
  compileWrapper ``queryWf "lra_query_wf_spec" "ExecutableQuery" "q" "lra_query_eval_tree(q)" false
  LeanVerus.emit "compiler" "" "lra_query_is_wf" "exec" (``queryWf).toString
    "pub fn lra_query_is_wf(q: &ExecutableQuery) -> (b: bool)
    ensures
        b == lra_query_wf_spec(*q),"
  emitSpec "lra_need_max" ``Nat.max "(a: nat, b: nat) -> nat {
    if a < b { b } else { a }
}"
  emitSpec "lra_needs_max" ``List.foldr
    ("(args: Seq<nat>) -> nat
    decreases args.len(),
{
" ++
      "    if args.len() == 0 { 0 }
    else { lra_need_max(args[0], lra_needs_max(args.drop_first())) }
}")
  LeanVerus.emit "lra_rqc_philly" "" "lra_arity_fits" "exec" (``queryNeed).toString
    "pub(crate) fn lra_arity_fits(q: &ExecutableQuery, limit: usize) -> (fits: bool)
    ensures fits == (lra_query_min_env_spec(*q) <= limit),"

end LeanVerus.RealEnv
