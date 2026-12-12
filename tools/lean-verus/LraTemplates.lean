import Emit
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.LraTemplates

private def Ambient (A : Type) : Nat → Type
  | 0 => A
  | d + 1 => Option (Ambient A d)

private def optionIndex {A : Type} (encode : A → Int) : Option A → Int
  | none => 0
  | some a => encode a + 1

private def encodeAmbient {A : Type} (encode : A → Int) :
    (d : Nat) → Ambient A d → Int
  | 0, v => encode v
  | d + 1, v => optionIndex (encodeAmbient encode d) v

private def erasureAt (A : Type) : (d : Nat) →
    CRV.LraErasure (Ambient (Option A) d) (Ambient A d)
  | 0 => CRV.LraErasure.opt A
  | d + 1 => (erasureAt A d).lift

private theorem targetIndex {A : Type} (encode : A → Int) (nonneg : ∀ a, 0 ≤ encode a)
    (d : Nat) (v : Ambient (Option A) d) :
    (erasureAt A d).target.test v =
      decide (encodeAmbient (optionIndex encode) d v = (d : Int)) := by
  induction d with
  | zero =>
    cases v with
    | none => rfl
    | some a =>
      have h := nonneg a
      simp [erasureAt, CRV.LraErasure.opt, CRV.LraTargeting.here, encodeAmbient, optionIndex,
        show encode a + 1 ≠ 0 by omega]
  | succ d ih =>
    cases v with
    | none => simp [erasureAt, CRV.LraErasure.lift, CRV.LraTargeting.lift, encodeAmbient, optionIndex]; omega
    | some w =>
      simpa [erasureAt, CRV.LraErasure.lift, CRV.LraTargeting.lift, encodeAmbient, optionIndex] using ih w

private theorem dropTargetIndex {A : Type} (encode : A → Int) (nonneg : ∀ a, 0 ≤ encode a)
    (d : Nat) (v : Ambient (Option A) d) (hv : (erasureAt A d).target.test v = false) :
    encodeAmbient encode d ((erasureAt A d).project v hv) =
      let i := encodeAmbient (optionIndex encode) d v
      if i < d then i else i - 1 := by
  induction d with
  | zero =>
    cases v with
    | none => cases hv
    | some a =>
      have h := nonneg a
      simp [erasureAt, CRV.LraErasure.opt, encodeAmbient, optionIndex, show ¬ encode a + 1 < 0 by omega]
  | succ d ih =>
    cases v with
    | none =>
      simp [erasureAt, CRV.LraErasure.lift, encodeAmbient, optionIndex]
    | some w =>
      have h := ih w hv
      let i := encodeAmbient (optionIndex encode) d w
      change encodeAmbient encode d ((erasureAt A d).project w hv) + 1 =
        if i + 1 < (d : Int) + 1 then i + 1 else i + 1 - 1
      by_cases before : i < d
      · simp [show i + 1 < (d : Int) + 1 by omega, show encodeAmbient encode d ((erasureAt A d).project w hv) = i by simpa [i, before] using h]
      · have ieq : encodeAmbient encode d ((erasureAt A d).project w hv) = i - 1 := by
          simpa [i, before] using h
        rw [ieq, ite_eq_right (by omega)]
        omega

private def bindVar {A : Type} {slots : Nat} :
    Sum (Fin slots) (Option A) → Sum (Fin (slots + 1)) A
  | .inl s => .inl s.succ
  | .inr none => .inl 0
  | .inr (some a) => .inr a

private theorem templateBind_eq {A : Type} (t : CRV.LraTemplate (Option A)) :
    t.bind.slots = t.slots + 1 ∧ t.bind.poly = t.poly.rename bindVar := by
    refine ⟨rfl, ?_⟩
    simp only [CRV.LraTemplate.bind]
    congr 1
    funext x
    rcases x with s | (_ | a) <;> rfl

private def boundIndex {A : Type} (encode : A → Int) :
    (depth slots : Nat) → Sum (Fin slots) (Ambient A depth) → Int
  | 0, _slots, .inl s => s.val
  | 0, slots, .inr a => slots + encode a
  | d + 1, slots, v => boundIndex encode d (slots + 1) (bindVar v)

private theorem boundIndex_slot {A : Type} (encode : A → Int) (d slots : Nat) (s : Fin slots) :
    boundIndex encode d slots (.inl s) = (d : Int) + (s.val : Int) := by
  induction d generalizing slots with
  | zero => simp [boundIndex]
  | succ d ih => simp only [boundIndex, bindVar, ih, Fin.val_succ, Nat.cast_succ]; omega

private theorem boundIndex_value {A : Type} (encode : A → Int) (nonneg : ∀ a, 0 ≤ encode a)
    (d slots : Nat) (v : Ambient A d) :
    boundIndex encode d slots (.inr v) =
      if encodeAmbient encode d v < d then (d : Int) - 1 - encodeAmbient encode d v
      else (slots : Int) + encodeAmbient encode d v := by
  induction d generalizing slots with
  | zero => simp [boundIndex, encodeAmbient, not_lt_of_ge (nonneg v)]
  | succ d ih =>
    cases v with
    | none => simp [boundIndex, bindVar, boundIndex_slot, encodeAmbient, optionIndex]
    | some a =>
      simp only [boundIndex, bindVar, ih, encodeAmbient, optionIndex, Nat.cast_succ]
      by_cases before : encodeAmbient encode d a < d
      · rw [ite_eq_left before, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right before, ite_eq_right (by omega)]; omega

theorem templateProjection_index {A : Type} (encode : A → Int) (nonneg : ∀ a, 0 ≤ encode a)
    (depth : Nat) (v : Ambient (Option A) depth) (hv : (erasureAt A depth).target.test v = false) :
    boundIndex encode depth 0 (.inr ((erasureAt A depth).project v hv)) =
      let i := encodeAmbient (optionIndex encode) depth v
      if i < depth then (depth : Int) - 1 - i else i - 1 := by
  let i := encodeAmbient (optionIndex encode) depth v
  have notTarget : i ≠ (depth : Int) := by
    intro eq
    rw [targetIndex encode nonneg] at hv
    simp [i, eq] at hv
  rw [boundIndex_value encode nonneg, dropTargetIndex encode nonneg]
  change (if (if i < depth then i else i - 1) < depth then
        (depth : Int) - 1 - (if i < depth then i else i - 1)
      else 0 + (if i < depth then i else i - 1)) =
      (if i < depth then (depth : Int) - 1 - i else i - 1)
  by_cases before : i < depth
  · simp [before]
  · have after : ¬ i - 1 < depth := by omega
    simp [before, after]


private def expected (actual target : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual target) do
    throwError "expected {target}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def checkConstructors (type : Name) (names : List Name) : MetaM Unit := do
  let info ← getConstInfoInduct type
  unless names.length == info.ctors.length && names.Nodup && info.ctors.all names.contains do
    throwError "incomplete constructor mapping for {type}"

private structure Shape where
  head : Name
  pattern : String
  fields : Nat
  children : List String

private def shapes : List Shape := [
  ⟨``CRV.CoreFormula.atom, "LraFormula::Atom(op, l, r)", 1, []⟩,
  ⟨``CRV.CoreFormula.rel, "LraFormula::Rel(_, _)", 2, []⟩,
  ⟨``CRV.CoreFormula.tp, "LraFormula::Tp(_)", 1, []⟩,
  ⟨``CRV.CoreFormula.exR, "LraFormula::Unary(LraUnary::ExR, _)", 1, []⟩,
  ⟨``CRV.CoreFormula.exAdom, "LraFormula::Unary(LraUnary::ExAdom, p)", 1, ["p"]⟩,
  ⟨``CRV.CoreFormula.neg, "LraFormula::Unary(LraUnary::Neg, p)", 1, ["p"]⟩,
  ⟨``CRV.CoreFormula.prev, "LraFormula::Unary(LraUnary::Prev(_), p)", 2, ["p"]⟩,
  ⟨``CRV.CoreFormula.once, "LraFormula::Unary(LraUnary::Once(_), p)", 2, ["p"]⟩,
  ⟨``CRV.CoreFormula.next, "LraFormula::Unary(LraUnary::Next(_), p)", 2, ["p"]⟩,
  ⟨``CRV.CoreFormula.eventually, "LraFormula::Unary(LraUnary::Eventually(_), p)", 2, ["p"]⟩,
  ⟨``CRV.CoreFormula.conj, "LraFormula::Binary(LraBinary::Conj, p, q)", 2, ["p", "q"]⟩,
  ⟨``CRV.CoreFormula.disj, "LraFormula::Binary(LraBinary::Disj, p, q)", 2, ["p", "q"]⟩,
  ⟨``CRV.CoreFormula.since, "LraFormula::Binary(LraBinary::Since(_), p, q)", 3, ["p", "q"]⟩,
  ⟨``CRV.CoreFormula.until, "LraFormula::Binary(LraBinary::Until(_), p, q)", 3, ["p", "q"]⟩
]

private def templateTy (t : Expr) : Expr := mkApp (mkConst ``CRV.LraTemplate) t

private def checkEmpty (e u : Expr) : MetaM Unit := do
  let args ← appArgs e ``List.nil 1
  expected args[0]! (templateTy u)

private def atExtractorCase (matcher : MatcherApp) (ctor : Expr) : MetaM Expr := do
  let specialize := { matcher with discrs := #[ctor] }
  let .reduced rhs ← reduceMatcher? specialize.toExpr
    | throwError "template's extraction matcher did not reduce at {ctor}"
  return rhs

private def compileAtom (result w u erasure atom : Expr) : MetaM String := do
  let some matcher ← matchMatcherApp? result | throwError "expected a template extraction matcher"
  unless matcher.discrs.size == 1 && matcher.remaining.isEmpty do
    throwError "template extraction has an unexpected discriminant"
  let target := mkApp3 (mkConst ``CRV.LraErasure.target) w u erasure
  expected matcher.discrs[0]! (mkApp3 (mkConst ``CRV.extractLinearTargetAtom) w target atom)
  checkConstructors ``CRV.LinearTargetAtom [``CRV.LinearTargetAtom.free, ``CRV.LinearTargetAtom.unit]
  checkConstructors ``Option [``Option.none, ``Option.some]
  let extracted := mkApp (mkConst ``CRV.LinearTargetAtom) w
  let someResult := mkApp (mkConst ``Option.some [.zero]) extracted
  let none := mkApp (mkConst ``Option.none [.zero]) extracted
  checkEmpty (← atExtractorCase matcher none) u
  checkEmpty (← atExtractorCase matcher (mkApp someResult (mkApp2 (mkConst ``CRV.LinearTargetAtom.free) w atom))) u
  withLocalDeclD `cmp (mkConst ``CRV.CmpOp) fun cmp =>
    withLocalDeclD `b (mkApp (mkConst ``RV.Poly) w) fun b => do
      let unit := mkApp3 (mkConst ``CRV.LinearTargetAtom.unit) w cmp b
      let branches ← appArgs (← atExtractorCase matcher (mkApp someResult unit)) ``dite 5
      let known := mkApp3 (mkConst ``CRV.lraPolyNoTarget) w target b
      let condition ← appArgs branches[1]! ``Eq 3
      expected condition[0]! (mkConst ``Bool)
      expected condition[1]! known
      expected condition[2]! (mkConst ``Bool.true)
      lambdaTelescope branches[4]! fun fs branch => do
        unless fs.size == 1 do throwError "unexpected rejected-extraction proof arguments"
        checkEmpty branch u
      lambdaTelescope branches[3]! fun fs branch => do
        unless fs.size == 1 do throwError "unexpected template-extraction proof arguments"
        let list ← appArgs branch ``List.cons 3
        expected list[0]! (templateTy u)
        checkEmpty list[2]! u
        let singleton ← appArgs list[1]! ``CRV.LraTemplate.mk 3
        expected singleton[0]! u
        expected singleton[1]! (toExpr (0 : Nat))
        let renamed ← appArgs singleton[2]! ``RV.Poly.rename 4
        expected renamed[0]! u
        let into := mkApp2 (mkConst ``Sum.inr [.zero, .zero]) (mkApp (mkConst ``Fin) singleton[1]!) u
        expected renamed[2]! into
        let projected ← appArgs renamed[3]! ``CRV.LraErasure.projectPoly 5
        expected projected[0]! w
        expected projected[1]! u
        expected projected[2]! erasure
        expected projected[3]! b
        expected projected[4]! fs[0]!
  return "match lra_extract_linear_atom(op, l, r, depth as int) {\n" ++
    "            Some(LraLinearAtom::Unit(_, b)) if lra_poly_no_target(b, depth as int) =>\n" ++
      "                seq![LraTemplate {\n" ++
      "                    slots: depth,\n" ++
      "                    boundary: lra_rename_poly(b, |v: int| if v < depth { depth - 1 - v } else { v - 1 }),\n" ++
      "                }],\n            _ => Seq::empty(),\n        }"

private def compileEquation (theoremName : Name) : MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo theoremName).type fun _ goal => do
    let eq ← appArgs goal ``Eq 3
    let lhs ← appArgs eq[1]! ``CRV.collectLraTemplates 5
    let formula := lhs[4]!
    let head := formula.getAppFn.constName!
    let w := lhs[1]!
    let u := lhs[2]!
    let erasure := lhs[3]!
    let some shape := shapes.find? (·.head == head) | throwError "unmapped formula constructor {head}"
    let fields ← appArgs formula head (shape.fields + 2)
    let children := fields.extract (fields.size - shape.children.length) fields.size
    let mut scope : List (FVarId × String) := []
    for field in children, name in shape.children.toArray do
      let .fvar id := field | throwError "template recursion requires a structural child"
      scope := (id, name) :: scope
    let recur (e : Expr) (lifted : Bool) : MetaM String := do
      let args ← appArgs e ``CRV.collectLraTemplates 5
      let option (t : Expr) := mkApp (mkConst ``Option [.zero]) t
      expected args[0]! lhs[0]!
      expected args[1]! (if lifted then option w else w)
      expected args[2]! (if lifted then option u else u)
      expected args[3]! (if lifted then mkApp3 (mkConst ``CRV.LraErasure.lift) w u erasure else erasure)
      let .fvar id := args[4]! | throwError "template recursion must use a child variable"
      let some name := scope.lookup id | throwError "template recursion changed its structural operand"
      return "lra_collect_templates(*" ++ name ++ (if lifted then ", depth + 1)" else ", depth)")
    let body := eq[2]!
    let lowered ←
      if head == ``CRV.CoreFormula.atom then compileAtom body w u erasure fields[2]!
      else if head == ``CRV.CoreFormula.exAdom then do
        let mapping ← appArgs body ``List.map 4
        let bind ← appArgs mapping[2]! ``CRV.LraTemplate.bind 1
        expected bind[0]! u
        expected mapping[0]! (templateTy (mkApp (mkConst ``Option [.zero]) u))
        expected mapping[1]! (templateTy u)
        recur mapping[3]! true
      else if shape.children.length == 2 then do
        let concat ← appArgs body ``HAppend.hAppend 6
        let item := templateTy u
        let seq := mkApp (mkConst ``List [.succ .zero]) item
        for ty in concat.extract 0 3 do expected ty seq
        expected concat[3]! (mkApp2 (mkConst ``instHAppendOfAppend [.succ .zero]) seq
          (mkApp (mkConst ``List.instAppend [.succ .zero]) item))
        pure ((← recur concat[4]! false) ++ " + " ++ (← recur concat[5]! false))
      else if shape.children.length == 1 then recur body false
      else
        checkEmpty body u
        pure "Seq::empty()"
    return (head, shape.pattern, lowered)

run_meta do
  let source := ``CRV.collectLraTemplates
  for name in [source, ``CRV.LraTemplate.bind, ``templateBind_eq, ``templateProjection_index] do
    for usedAxiom in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains usedAxiom do
        throwError "unexpected axiom {usedAxiom} in {name}"
  let some equations ← getEqnsFor? source | throwError "missing equations for LRA template extraction"
  let arms ← equations.toList.mapM compileEquation
  checkConstructors ``CRV.CoreFormula (arms.map Prod.fst)
  let branches := (arms.map fun (_, _, body) => body).eraseDups.map fun body =>
    let patterns := arms.filterMap fun (_, pattern, rhs) => if rhs == body then some pattern else none
    "        " ++ String.intercalate "\n            | " patterns ++ " => " ++ body ++ ",\n"
  let code := "pub open spec fn lra_collect_templates(f: LraFormula, depth: nat) -> Seq<LraTemplate>\n" ++
    "    decreases f,\n{\n    match f {\n" ++ String.join branches ++ "    }\n}"
  LeanVerus.emit "lra_rqc_philly" "" "lra_collect_templates" "spec" source.toString code

end LeanVerus.LraTemplates
