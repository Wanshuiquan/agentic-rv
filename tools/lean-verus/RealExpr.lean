import Emit
import CrvBlock3.CompilerSoundness
import NumericModel

open Lean Meta

namespace LeanVerus.RealExpr

private def expect (actual want : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual want) do
    throwError "expected {want}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def emitSpec (mod name : String) (source : Name) (code : String) : IO Unit :=
  LeanVerus.emit mod "" name "spec" source.toString ("pub open spec fn " ++ name ++ code)

private def checkCtors (model : Name) (seen : List Name) : MetaM Unit := do
  let info ← getConstInfoInduct model
  unless seen.Nodup && seen.length == info.ctors.length && info.ctors.all seen.contains do
    throwError "incomplete constructor mapping for {model}"

private structure PolyCase where
  head : Name
  pattern : String
  sourceVariant : String
  op : String
  view : String
  eval : String := ""

private def polyEquation (source equation : Name) : MetaM PolyCase := do
  let affine := source == ``CRV.ConstAffineExpr.eval
  let ctorPrefix := if affine then "ConstAffineExpr::" else "Poly::"
  forallTelescope (← getConstInfo equation).type fun _ goal => do
    let eq ← appArgs goal ``Eq 3
    let lhs ← appArgs eq[1]! source 3
    let input := lhs[2]!
    let head := input.getAppFn.constName!
    let args := input.getAppArgs
    let recur (p : Expr) := mkApp3 (mkConst source) lhs[0]! lhs[1]! p
    if head == ``RV.Poly.var || head == ``CRV.ConstAffineExpr.var then
      unless args.size == 2 do throwError "unexpected variable constructor"
      expect eq[2]! (mkApp lhs[1]! args[1]!)
      return ⟨head, ctorPrefix ++ "Var(v)", "Var(v)", "", "LraPoly::Var(v as int)",
        "if 0 <= v < env.len() { Some(env[v]) } else { None }"⟩
    if head == ``RV.Poly.const || head == ``CRV.ConstAffineExpr.const then
      unless args.size == 2 do throwError "unexpected constant constructor"
      expect eq[2]! (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some args[1]!])
      return ⟨head, ctorPrefix ++ "Const(q)", "Const(r)", "", "lra_const_view(q)", "Some(r)"⟩
    let some (_, name, symbol, operator) := [
      (``RV.Poly.add, "Add", "+", ``HAdd.hAdd),
      (``RV.Poly.sub, "Sub", "-", ``HSub.hSub),
      (``RV.Poly.mul, "Mul", "*", ``HMul.hMul),
      (``CRV.ConstAffineExpr.add, "Add", "+", ``HAdd.hAdd),
      (``CRV.ConstAffineExpr.sub, "Sub", "-", ``HSub.hSub),
      (``CRV.ConstAffineExpr.smul, "Smul", "*", ``HMul.hMul)
    ].find? (fun (n,_,_,_) => n == head)
      | throwError "unsupported arithmetic constructor {head}"
    unless args.size == 3 do throwError "unexpected binary arithmetic constructor"
    let l ← if name == "Smul" then mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some args[1]!]
      else pure (recur args[1]!)
    expect eq[2]! (← mkAppM operator #[l, recur args[2]!])
    let recurse := if affine then "lra_affine_poly_view" else "lra_poly_view"
    let rustCase := if name == "Smul" then "Mul" else name
    let left := if name == "Smul" then "lra_const_view(l)" else recurse ++ "(*l)"
    return ⟨head, ctorPrefix ++ name ++ "(l, r)", rustCase ++ "(l, r)", symbol,
      "LraPoly::" ++ rustCase ++ "(Box::new(" ++ left ++ "), Box::new(" ++ recurse ++ "(*r)))", ""⟩

private def compilePoly (affine : Bool) : MetaM Unit := do
  let source := if affine then ``CRV.ConstAffineExpr.eval else ``RV.Poly.eval
  let model := if affine then ``CRV.ConstAffineExpr else ``RV.Poly
  let inputTy := if affine then "ConstAffineExpr" else "Poly"
  let target := if affine then "lra_affine_poly_view" else "lra_poly_view"
  let some eqns ← getEqnsFor? source | throwError "missing polynomial evaluation equations"
  let rows ← eqns.toList.mapM (polyEquation source)
  checkCtors model (rows.map (·.head))
  let view := rows.map fun row => "        " ++ row.pattern ++ " => " ++ row.view ++ ",
"
  emitSpec "lra_rqc_philly" target model ("(p: " ++ inputTy ++ ") -> LraPoly
    decreases p,
{
    match p {
" ++
    String.join view ++ "    }
}")
  unless affine do
    let evaluator := rows.map fun row =>
      let rhs := if row.op.isEmpty then row.eval else
          "match (lra_real_poly_eval(*l, env), lra_real_poly_eval(*r, env)) {
" ++
          "            (Some(a), Some(b)) => Some(a " ++ row.op ++ " b),
            _ => None,
        }"
      "        LraPoly::" ++ row.sourceVariant ++ " => " ++ rhs ++ ",
"
    emitSpec "compiler" "lra_real_poly_eval" source
      ("(p: LraPoly, env: Seq<real>) -> Option<real>
    decreases p,
{
    match p {
" ++
        String.join evaluator ++ "        LraPoly::MalformedConst => None,
    }
}")

private def compileCmp : MetaM Unit := do
  let source := ``CRV.CmpOp.eval
  let some eqns ← getEqnsFor? source | throwError "missing comparison equations"
  let rows ← eqns.toList.mapM fun equation => do
    forallTelescope (← getConstInfo equation).type fun _ goal => do
      let eq ← appArgs goal ``Eq 3
      let lhs ← appArgs eq[1]! source 6
      let head := lhs[3]!.constName!
      let some rust := [
        (``CRV.CmpOp.eq,"Eq"), (``CRV.CmpOp.ne,"Ne"), (``CRV.CmpOp.lt,"Lt"),
        (``CRV.CmpOp.le,"Le"), (``CRV.CmpOp.gt,"Gt"), (``CRV.CmpOp.ge,"Ge")
      ].lookup head | throwError "unsupported comparison case"
      let rh := eq[2]!.getAppFn.constName!
      let args := eq[2]!.getAppArgs
      let some symbol := [(``Eq, "=="), (``Ne, "!="), (``LT.lt, "<"), (``LE.le, "<=")].lookup rh
        | throwError "unsupported comparison relation {rh}"
      let a := args[args.size - 2]!
      let b := args.back!
      let var (e : Expr) : MetaM String := do
        if e == lhs[4]! then return "l"
        if e == lhs[5]! then return "r"
        throwError "unexpected comparison operand {e}"
      let arity := if rh == ``Eq || rh == ``Ne then 3 else 4
      let _ ← appArgs eq[2]! rh arity
      if rh == ``LT.lt || rh == ``LE.le then
        expect args[1]! lhs[if rh == ``LT.lt then 1 else 2]!
      return (head, "        CmpOp::" ++ rust ++ " => " ++ (← var a) ++ " " ++ symbol ++ " " ++ (← var b) ++ ",
")
  checkCtors ``CRV.CmpOp (rows.map Prod.fst)
  emitSpec "compiler" "lra_real_cmp" source ("(op: CmpOp, l: real, r: real) -> bool {
    match op {
" ++
    String.join (rows.map Prod.snd) ++ "    }
}")

private theorem intervalShape (i : RV.Interval) (d : ℝ) :
    i.Contains d ↔
      (if i.leftOpen = .open then (i.left : ℝ) < d else (i.left : ℝ) ≤ d) ∧
        match i.right with
        | .infinite => True
        | .finite u => if i.rightOpen = .open then d < (u : ℝ) else d ≤ (u : ℝ) := by
  cases h₁ : i.leftOpen <;> cases h₂ : i.rightOpen <;> cases h₃ : i.right <;>
    simp [RV.Interval.Contains, h₁, h₂, h₃]

private def compileInterval : MetaM Unit := do
  let source := ``intervalShape
  forallTelescope (← getConstInfo source).type fun fs goal => do
    let iff ← appArgs goal ``Iff 2
    let vals ← appArgs iff[0]! ``RV.Interval.Contains 2
    unless vals == fs do throwError "unexpected interval membership arguments"
    let conditions ← appArgs iff[1]! ``And 2
    let cmp ← appArgs conditions[0]! ``ite 5
    let openness (side : Name) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``RV.Openness)
      (mkApp (mkConst side) fs[0]!) (mkConst ``RV.Openness.open)
    expect cmp[1]! (openness ``RV.Interval.leftOpen)
    let left := mkApp (mkConst ``RV.Interval.left) fs[0]!
    let lcast ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some left]
    expect cmp[3]! (← mkAppM ``LT.lt #[lcast, fs[1]!])
    expect cmp[4]! (← mkAppM ``LE.le #[lcast, fs[1]!])
    let some m ← matchMatcherApp? conditions[1]! | throwError "expected upper-bound selection"
    unless m.discrs.size == 1 && m.remaining.isEmpty do throwError "unexpected upper-bound selection"
    expect m.discrs[0]! (mkApp (mkConst ``RV.Interval.right) fs[0]!)
    let unlimited := { m with discrs := #[mkConst ``RV.Upper.infinite] }
    let .reduced b ← reduceMatcher? unlimited.toExpr | throwError "infinite interval branch failed"
    expect b (mkConst ``True)
    withLocalDeclD `u (mkConst ``Rat) fun u => do
      let case := { m with discrs := #[mkApp (mkConst ``RV.Upper.finite) u] }
      let .reduced e ← reduceMatcher? case.toExpr | throwError "finite interval branch failed"
      let cmp ← appArgs e ``ite 5
      expect cmp[1]! (openness ``RV.Interval.rightOpen)
      let rcast ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some u]
      expect cmp[3]! (← mkAppM ``LT.lt #[fs[1]!, rcast])
      expect cmp[4]! (← mkAppM ``LE.le #[fs[1]!, rcast])
  emitSpec "compiler" "lra_real_interval" source
    ("(i: Interval, d: real) -> bool {
    let l = lra_rat_value(i.left.view_rat());
" ++
      "    (if i.left_open { l < d } else { l <= d })
        && match i.right {
" ++
      "            RightBound::Infinite => true,
            RightBound::Finite(q) => {
" ++
      "                let r = lra_rat_value(q.view_rat());
                if i.right_open { d < r } else { d <= r }
" ++
      "            },
        }
}")

private def compileMatrix : MetaM Unit := do
  let source := ``CRV.ParametricMatrix.instantiate
  let some eqns ← getEqnsFor? source | throwError "missing parametric matrix equations"
  let rows ← eqns.toList.mapM fun equation => do
    forallTelescope (← getConstInfo equation).type fun _ goal => do
      let eq ← appArgs goal ``Eq 3
      let lhs ← appArgs eq[1]! source 3
      let sourceCtor := lhs[2]!.getAppFn.constName!
      let some (rhsCtor, branch, names) := [
        (``CRV.ParametricMatrix.atom, ``CRV.BoolLRA.atom, "Atom", #["a"]),
        (``CRV.ParametricMatrix.neg, ``CRV.BoolLRA.neg, "Neg", #["p"]),
        (``CRV.ParametricMatrix.conj, ``CRV.BoolLRA.conj, "Conj", #["p","q"]),
        (``CRV.ParametricMatrix.disj, ``CRV.BoolLRA.disj, "Disj", #["p","q"])
      ].findSome? (fun (n,r,b,args) => if n == sourceCtor then some (r,b,args) else none)
        | throwError "unexpected parametric constructor"
      let fields ← appArgs lhs[2]! sourceCtor (names.size + 1)
      let children ← appArgs eq[2]! rhsCtor (names.size + 2)
      if branch == "Atom" then
        expect children[2]! (mkApp3 (mkConst ``CRV.ParametricAtom.instantiate) lhs[0]! fields[1]! lhs[1]!)
      else
        for input in fields.extract 1 fields.size, output in children.extract 2 children.size do
          expect output (mkApp3 (mkConst source) lhs[0]! lhs[1]! input)
      let body := if branch == "Atom" then
          "{
            let slope = match a.slope {
                Some(p) => lra_real_poly_eval(lra_poly_view(p), env),
" ++
          "                None => Some(0 as real),
            };
" ++
          "            match (slope, lra_real_poly_eval(lra_poly_view(a.bound), env)) {
" ++
          "                (Some(s), Some(b)) => lra_real_cmp(a.op, s * z, b),
                _ => false,
            }
        }"
        else
          let p := "lra_real_matrix(*p, env, z)"
          let q := "lra_real_matrix(*q, env, z)"
          if branch == "Neg" then "!" ++ p else p ++ (if branch == "Conj" then " && " else " || ") ++ q
      return (sourceCtor, "        ParametricMatrix::" ++ branch ++ "(" ++ String.intercalate ", " names.toList ++ ") => " ++ body ++ ",
")
  checkCtors ``CRV.ParametricMatrix (rows.map Prod.fst)
  let cert ← getConstInfo ``CRV.ParametricAtom.instantiate_sound
  unless cert.isTheorem do throwError "missing parametric arithmetic soundness"
  emitSpec "compiler" "lra_real_matrix" source
    ("(m: ParametricMatrix, env: Seq<real>, z: real) -> bool
    decreases m,
{
    match m {
" ++
      String.join (rows.map Prod.snd) ++ "    }
}")

private def compileViewHelpers : MetaM Unit := do
  emitSpec "lra_rqc_philly" "lra_const_view" ``LeanVerus.Numeric.value
    "(q: ExactRat) -> LraPoly {
    if q.wf() { LraPoly::Const(lra_rat_value(q.view_rat())) } else { LraPoly::MalformedConst }
}"
  emitSpec "lra_rqc_philly" "lra_affine_var" ``CRV.ConstAffineExpr.var
    "(expr: ConstAffineExpr) -> Option<int> {
    match expr {
        ConstAffineExpr::Var(v) => Some(v as int),
        _ => None,
    }
}"
  emitSpec "lra_rqc_philly" "lra_affine_unary" ``Option.map
    ("(op: LraUnary, part: Option<LraFormula>) -> Option<LraFormula> {
    match part {
" ++
      "        Some(p) => Some(LraFormula::Unary(op, Box::new(p))),
        None => None,
    }
}")
  emitSpec "lra_rqc_philly" "lra_affine_binary" ``Option.bind
    ("(
    op: LraBinary, a: Option<LraFormula>, b: Option<LraFormula>,
) -> Option<LraFormula> {
    match (a, b) {
" ++
      "        (Some(p), Some(q)) => Some(LraFormula::Binary(op, Box::new(p), Box::new(q))),
        _ => None,
    }
}")

run_meta do
  compilePoly false
  compilePoly true
  compileCmp
  compileInterval
  compileMatrix
  compileViewHelpers

end LeanVerus.RealExpr
