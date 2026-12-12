import Emit
import CrvBlock3.RqcLRA
import NumericLower

/-! Compile the equations for virtual substitution. The expected indices are
a nonnegative de Bruijn encoding with one target removed and fresh slots
inserted just outside the original local binders. -/

namespace LeanVerus.LraVirtual

open Lean Meta
open LeanVerus.Numeric

def projectIndex (slots depth v : Int) : Int :=
  if v < depth then v else v + slots - 1

private def optionIndex {V : Type} (ix : V → Int) : Option V → Int
  | none => 0
  | some v => ix v + 1

private def slotIndex {V : Type} (k : Nat) (ix : V → Int) : Sum (Fin k) V → Int
  | .inl v => v.val
  | .inr v => (k : Int) + ix v

theorem initialProjection {V : Type} (k : Nat) (ix : V → Int) (h : ∀ v, 0 ≤ ix v)
    (w : Option V) (hw : (CRV.initialLraSlotErasure k V).target.test w = false) :
    slotIndex k ix ((CRV.initialLraSlotErasure k V).project w hw) =
      projectIndex k 0 (optionIndex ix w) := by
  cases w with
  | none => contradiction
  | some w =>
    have hn : ¬ ix w + 1 < 0 := by have := h w; omega
    simp [slotIndex, CRV.initialLraSlotErasure, optionIndex, projectIndex, hn]
    omega

theorem optProjection {V : Type} (ix : V → Int) (h : ∀ v, 0 ≤ ix v)
    (w : Option V) (hw : (CRV.LraErasure.opt V).target.test w = false) :
    ix ((CRV.LraErasure.opt V).project w hw) = projectIndex 0 0 (optionIndex ix w) := by
  cases w with
  | none => contradiction
  | some w =>
    have hn : ¬ ix w + 1 < 0 := by have := h w; omega
    simp [CRV.LraErasure.opt, optionIndex, projectIndex, hn]

theorem liftedProjection {W U : Type} (E : CRV.LraErasure W U) (x : W → Int) (y : U → Int)
    (slots depth : Int) (hd : 0 ≤ depth)
    (h : ∀ w hw, y (E.project w hw) = projectIndex slots depth (x w))
    (v : Option W) (hv : E.lift.target.test v = false) :
    optionIndex y (E.lift.project v hv) = projectIndex slots (depth + 1) (optionIndex x v) := by
  cases v with
  | none => simp [CRV.LraErasure.lift, optionIndex, projectIndex, show 0 < depth + 1 by omega]
  | some w =>
    have hw : E.target.test w = false := hv
    change y (E.project w hw) + 1 = projectIndex slots (depth + 1) (x w + 1)
    rw [h w hw]
    by_cases hlt : x w < depth
    · simp [projectIndex, hlt]
    · simp [projectIndex, hlt]
      omega

theorem projectedPoly_rename {W U : Type} (E : CRV.LraErasure W U)
    (x : W → Int) (y : U → Int) (slots depth : Int)
    (h : ∀ w hw, y (E.project w hw) = projectIndex slots depth (x w))
    (p : RV.Poly W) (hp : CRV.lraPolyNoTarget E.target p = true) :
    (E.projectPoly p hp).rename y = p.rename (projectIndex slots depth ∘ x) := by
  induction p with
  | const _ => rfl
  | var w =>
    simp only [CRV.LraErasure.projectPoly, RV.Poly.rename, h, Function.comp_apply]
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    simp only [CRV.LraErasure.projectPoly, RV.Poly.rename, ia, ib]

theorem relationNoTarget_index {W : Type} (n : Nat) (xs : Fin n → W)
    (x : W → Int) (D : CRV.LraTargeting W) (depth : Int)
    (h : ∀ w, D.test w = decide (x w = depth)) :
    (∀ i, D.test (xs i) = false) ↔ ¬depth ∈ List.ofFn (x ∘ xs) := by
  simp [h, List.mem_ofFn, eq_comm]

theorem pointLift_rename {U : Type} (ix : U → Int) (depth : Int) (t : RV.Poly U) :
    (t.rename Option.some).rename (fun v => optionIndex ix v + depth) =
      t.rename (fun v => ix v + (depth + 1)) := by
  induction t with
  | const _ => rfl
  | var v => simp only [RV.Poly.rename, optionIndex, RV.Poly.var.injEq]; omega
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    simp only [RV.Poly.rename, ia, ib]

theorem atomNoTarget_mk {W : Type} (D : CRV.LraTargeting W) (op : CRV.CmpOp) (a b : RV.Poly W) :
    CRV.lraAtomNoTarget D (CRV.mkArithAtom op a b) =
      (CRV.lraPolyNoTarget D a && CRV.lraPolyNoTarget D b) := by
  cases op <;> rfl

theorem projectedAtom_rename {W U : Type} (E : CRV.LraErasure W U)
    (x : W → Int) (y : U → Int) (slots depth : Int)
    (h : ∀ w hw, y (E.project w hw) = projectIndex slots depth (x w))
    (p : RV.ArithAtom W) (hp : CRV.lraAtomNoTarget E.target p = true) :
    (E.projectAtom p hp).rename y = p.rename (projectIndex slots depth ∘ x) := by
  cases p <;> simp only [CRV.LraErasure.projectAtom, RV.ArithAtom.rename, projectedPoly_rename _ _ _ _ _ h]

private def falsum (e : Expr) : MetaM Unit := do
  unless e.isAppOfArity ``CRV.lraCoreFalsum 2 do throwError "expected Lean falsum, got {e}"

private def appOf (head : Name) (arity : Nat) (e : Expr) : MetaM (Array Expr) := do
  unless e.isAppOfArity head arity do throwError "expected {head} with {arity} arguments: {e}"
  return e.getAppArgs

private def guardTarget (e test : Expr) : MetaM Expr := do
  let args ← appOf ``dite 5 e
  lambdaTelescope args[4]! fun xs body => do
    unless xs.size == 1 do throwError "expected false guard proof"
    falsum body
  unless ← isDefEq args[1]! test do throwError "unexpected virtual guard {args[1]!}"
  return args[3]!

private def replaceTerm (source target e : Expr) : Expr :=
  e.replace fun x => if x.consumeMData == source then some target else none

private def forMatcher (e : Expr) : MetaM Expr := do
  let .reduced body ← reduceMatcher? e | throwError "unrecognized virtual substitution matcher: {e}"
  return body

private def falseEq (test : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) test (mkConst ``Bool.false)

private def trueEq (test : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) test (mkConst ``Bool.true)

private def mkOptionNone (t : Expr) := mkApp (mkConst ``Option.none [.zero]) t
private def mkOptionSome (t a : Expr) := mkApp2 (mkConst ``Option.some [.zero]) t a

private def atomArm (inputs : Array Expr) (a body : Expr) : MetaM String := do
  let w := inputs[1]!
  let u := inputs[2]!
  let er := inputs[3]!
  let pt := inputs[4]!
  let target := mkApp3 (mkConst ``CRV.LraErasure.target) w u er
  let poly := mkApp (mkConst ``RV.Poly) w
  let atom := mkApp (mkConst ``RV.ArithAtom) w
  let src := mkApp3 (mkConst ``CRV.extractLinearTargetAtom) w target a
  let ty := mkApp (mkConst ``CRV.LinearTargetAtom) w
  falsum (← forMatcher (replaceTerm src (mkOptionNone ty) body))
  withLocalDeclD `freeAtom atom fun freeAtom => do
    let r := mkApp2 (mkConst ``CRV.LinearTargetAtom.free) w freeAtom
    let each ← forMatcher (replaceTerm src (mkOptionSome ty r) body)
    let guard := trueEq (mkApp3 (mkConst ``CRV.lraAtomNoTarget) w target freeAtom)
    let yes ← guardTarget each guard
    lambdaTelescope yes fun proof out => do
      unless proof.size == 1 do throwError "unexpected free atom projection proof"
      let atomArgs ← appOf ``CRV.CoreFormula.atom 3 out
      let proj ← appOf ``CRV.LraErasure.projectAtom 5 atomArgs[2]!
      unless proj == #[w, u, er, freeAtom, proof[0]!] do
        throwError "Lean free atom projection changed: {out}"
  withLocalDeclD `op (mkConst ``CRV.CmpOp) fun op => withLocalDeclD `bound poly fun bound => do
    let r := mkApp3 (mkConst ``CRV.LinearTargetAtom.unit) w op bound
    let each ← forMatcher (replaceTerm src (mkOptionSome ty r) body)
    let guard := trueEq (mkApp3 (mkConst ``CRV.lraPolyNoTarget) w target bound)
    let yes ← guardTarget each guard
    lambdaTelescope yes fun proof out => do
      unless proof.size == 1 do throwError "unexpected unit atom projection proof"
      let projected := mkApp5 (mkConst ``CRV.LraErasure.projectPoly) w u er bound proof[0]!
      let out ← if let .letE _ _ value expr _ := out then
          unless ← isDefEq value projected do throwError "expected projected polynomial: {value}"
          pure (expr.instantiate1 projected)
        else pure out
      let vv := mkApp (mkConst ``RV.Poly) u
      withLocalDeclD `value vv fun value => do
        for (c, symbol) in [(``CRV.LraVirtualPt.negInf, ``CRV.lraVSubstNegInfAtom),
            (``CRV.LraVirtualPt.exact, ``CRV.CoreFormula.atom), (``CRV.LraVirtualPt.after, ``CRV.lraVSubstAfterAtom)] do
          let point := if c == ``CRV.LraVirtualPt.negInf then mkApp (mkConst c) u
            else mkApp2 (mkConst c) u value
          let result ← forMatcher (replaceTerm pt point out)
          let arity := if c == ``CRV.LraVirtualPt.after then 5 else 3
          let args ← appOf symbol arity result
          if c == ``CRV.LraVirtualPt.exact then
            let comparison ← appOf ``CRV.mkArithAtom 4 args[2]!
            unless comparison == #[u, op, value, projected] do throwError "unexpected exact substitution"
          else if c == ``CRV.LraVirtualPt.after then
            unless args == #[inputs[0]!, u, op, value, projected] do throwError "unexpected successor substitution"
          else
            unless args == #[inputs[0]!, u, op] do throwError "unexpected negative-infinity substitution"
  return "LraFormula::Atom(op, l, r) => match lra_extract_linear_atom(op, l, r, depth) {\n" ++
    "    Some(LraLinearAtom::Free(cmp, a, b))\n" ++
    "        if lra_poly_no_target(a, depth) && lra_poly_no_target(b, depth) =>\n" ++
    "        LraFormula::Atom(cmp, lra_rename_poly(a, project), lra_rename_poly(b, project)),\n" ++
    "    Some(LraLinearAtom::Unit(cmp, b)) if lra_poly_no_target(b, depth) =>\n" ++
    "        lra_subst_unit(cmp, point, lra_rename_poly(b, project), depth),\n" ++
    "    _ => lra_truth_formula(false),\n}"

private def relArm (inputs fields : Array Expr) (body : Expr) : MetaM String := do
  let w := inputs[1]!
  let u := inputs[2]!
  let er := inputs[3]!
  let rel := fields[fields.size-2]!
  let xs := fields.back!
  let target := mkApp3 (mkConst ``CRV.LraErasure.target) w u er
  let ty ← inferType xs
  let guard ← forallTelescope ty fun vars _ => do
    unless vars.size == 1 do throwError "expected finite argument list"
    mkForallFVars vars (falseEq (mkApp3 (mkConst ``CRV.LraTargeting.test) w target (mkApp xs vars[0]!)))
  let yes ← guardTarget body guard
  lambdaTelescope yes fun proof out => do
    unless proof.size == 1 do throwError "unexpected relation guard proof"
    let args ← appOf ``CRV.CoreFormula.rel 4 out
    unless args[2]! == rel do throwError "relation identifier changed in virtual substitution"
    lambdaTelescope args[3]! fun ys result => do
      unless ys.size == 1 do throwError "expected a projected relation argument"
      let proj ← appOf ``CRV.LraErasure.project 5 result
      unless proj == #[w, u, er, mkApp xs ys[0]!, mkApp proof[0]! ys[0]!] do
        throwError "unexpected relation argument projection: {result}"
  return "LraFormula::Rel(rel, args) => if args.contains(depth) {\n" ++
    "    lra_truth_formula(false)\n} else {\n" ++
    "    LraFormula::Rel(rel, Seq::new(args.len(), |i: int| project(args[i])))\n}"

private def tpArm (inputs : Array Expr) (v body : Expr) : MetaM String := do
  let w := inputs[1]!
  let u := inputs[2]!
  let er := inputs[3]!
  let target := mkApp3 (mkConst ``CRV.LraErasure.target) w u er
  let yes ← guardTarget body (falseEq (mkApp3 (mkConst ``CRV.LraTargeting.test) w target v))
  lambdaTelescope yes fun proof out => do
    unless proof.size == 1 do throwError "unexpected timepoint guard proof"
    let args ← appOf ``CRV.CoreFormula.tp 3 out
    let proj ← appOf ``CRV.LraErasure.project 5 args[2]!
    unless proj == #[w, u, er, v, proof[0]!] do throwError "unexpected timepoint projection: {out}"
  return "LraFormula::Tp(v) => if v == depth {\n" ++
    "    lra_truth_formula(false)\n} else {\n    LraFormula::Tp(project(v))\n}"

private structure Shape where
  op : String
  children : Nat
  interval : Bool := false

private def shapes : List (Name × Shape) := [
  (``CRV.CoreFormula.neg, ⟨"Neg",1,false⟩),
  (``CRV.CoreFormula.prev, ⟨"Prev",1,true⟩),
  (``CRV.CoreFormula.once, ⟨"Once",1,true⟩),
  (``CRV.CoreFormula.next, ⟨"Next",1,true⟩),
  (``CRV.CoreFormula.eventually, ⟨"Eventually",1,true⟩),
  (``CRV.CoreFormula.exAdom, ⟨"ExAdom",1,false⟩),
  (``CRV.CoreFormula.conj, ⟨"Conj",2,false⟩),
  (``CRV.CoreFormula.disj, ⟨"Disj",2,false⟩),
  (``CRV.CoreFormula.since, ⟨"Since",2,true⟩),
  (``CRV.CoreFormula.until, ⟨"Until",2,true⟩)]

private def recursiveArm (ctor : Name) (inputs fields : Array Expr) (body : Expr) : MetaM String := do
  let some shape := shapes.lookup ctor | throwError "unsupported virtual constructor: {ctor}"
  let numArgs := fields.size
  let out ← appOf ctor numArgs body
  let offsets := numArgs - shape.children
  if shape.interval then
    unless out[offsets-1]! == fields[offsets-1]! do throwError "virtual substitution changes interval: {body}"
  let binder := ctor == ``CRV.CoreFormula.exAdom
  let w := inputs[1]!
  let u := inputs[2]!
  let er := inputs[3]!
  let pt := inputs[4]!
  let outEr := if binder then mkApp3 (mkConst ``CRV.LraErasure.lift) w u er else er
  let outPt := if binder then mkApp2 (mkConst ``CRV.LraVirtualPt.lift) u pt else pt
  for i in [offsets:numArgs] do
    let call ← appOf ``CRV.substLraVirtualPt 6 out[i]!
    unless call[0]! == inputs[0]! && call[3]! == outEr && call[4]! == outPt &&
        call[5]! == fields[i]! do
      throwError "virtual substitution changes recursive scope or argument: {out[i]!}"
  let ty := if shape.children == 1 then "Unary" else "Binary"
  let interval := if shape.interval then "(_)" else ""
  let op := "op @ Lra" ++ ty ++ "::" ++ shape.op ++ interval
  let names := if shape.children == 1 then ["p"] else ["p", "q"]
  let args := String.intercalate ", " names
  let depth := if binder then "depth + 1" else "depth"
  let calls := names.map fun n => "Box::new(lra_subst_virtual_point(*" ++ n ++ ", point, slots, " ++ depth ++ "))"
  return "LraFormula::" ++ ty ++ "(" ++ op ++ ", " ++ args ++ ") =>\n    LraFormula::" ++
    ty ++ "(op, " ++ String.intercalate ", " calls ++ ")"

private def compileEquation (eq : Name) : MetaM (Name × String) := do
  forallTelescope (← getConstInfo eq).type fun _ goal => do
    let eqArgs ← appOf ``Eq 3 goal
    let input ← appOf ``CRV.substLraVirtualPt 6 eqArgs[1]!
    let original := input[5]!
    let body := eqArgs[2]!
    let some ctor := original.getAppFn.constName? | throwError "expected a source constructor: {original}"
    let fields := original.getAppArgs
    let row ← if ctor == ``CRV.CoreFormula.atom then atomArm input fields.back! body
      else if ctor == ``CRV.CoreFormula.rel then relArm input fields body
      else if ctor == ``CRV.CoreFormula.tp then tpArm input fields.back! body
      else if ctor == ``CRV.CoreFormula.exR then do
        falsum body
        pure "LraFormula::Unary(LraUnary::ExR, _) => lra_truth_formula(false)"
      else recursiveArm ctor input fields body
    return (ctor, row)

private def emitVirtual : MetaM Unit := do
  let src := ``CRV.substLraVirtualPt
  let some eqs ← getEqnsFor? src | throwError "missing virtual substitution equations"
  let rows ← eqs.toList.mapM compileEquation
  let .inductInfo ty ← getConstInfo ``CRV.CoreFormula | failure
  let names := rows.map Prod.fst
  unless names.length == ty.ctors.length && names.Nodup && ty.ctors.all names.contains do
    throwError "incomplete virtual substitution equations"
  let project ← withBody ``projectIndex ["slots", "depth", "v"] fun scope body => do
    return (← translate scope body).code
  let arms := String.join (rows.map fun (_, row) =>
    "        " ++ row.replace "\n" "\n        " ++ ",\n")
  let code := "pub open spec fn lra_subst_virtual_point(\n    f: LraFormula, point: LraVirtualPoint, slots: nat, depth: int,\n) -> LraFormula\n" ++
    "    decreases f,\n{\n    let project = |v: int| " ++ project ++ ";\n    match f {\n" ++ arms ++ "    }\n}"
  LeanVerus.emit "lra_rqc_philly" "" "lra_subst_virtual_point" "spec" src.toString code

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``initialProjection, ``optProjection, ``liftedProjection, ``projectedPoly_rename,
      ``relationNoTarget_index, ``pointLift_rename, ``atomNoTarget_mk,
      ``projectedAtom_rename, ``CRV.substLraVirtualPt_noExR] do
    let assumps := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless assumps.isEmpty do throwError "unexpected axioms in {decl}: {assumps}"
  emitVirtual

end LeanVerus.LraVirtual
