import Emit
import CrvBlock3.CompilerChecks
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.LraSeparation

private def optionIndex {V : Type} (encode : V → Int) : Option V → Int
  | none => 0
  | some v => encode v + 1

private def liftTest {V : Type} (test : V → Bool) (x : Option V) : Bool :=
  x.elim false test

private def liftIndex (target : Int) : Int :=
  if target < 0 then target else target + 1

theorem liftTest_index {V : Type} (encode : V → Int) (test : V → Bool) (target : Int)
    (nonnegative : ∀ v, 0 ≤ encode v)
    (hTest : ∀ v, test v = decide (encode v = target)) (x : Option V) :
    liftTest test x = decide (optionIndex encode x = liftIndex target) := by
  by_cases absent : target < 0
  · cases x with
    | none => simp [liftTest, optionIndex, liftIndex, absent, show 0 ≠ target by omega]
    | some v =>
      have h := nonnegative v
      simp [liftTest, optionIndex, liftIndex, absent, hTest,
        show encode v ≠ target by omega, show encode v + 1 ≠ target by omega]
  · cases x with
    | none => simp [liftTest, optionIndex, liftIndex, absent, show 0 ≠ target + 1 by omega]
    | some v => simp [liftTest, optionIndex, liftIndex, absent, hTest]

theorem liftTarget_index {V : Type} (encode : V → Int) (D : CRV.LraTargeting V) (target : Int)
    (nonnegative : ∀ v, 0 ≤ encode v)
    (hTest : ∀ v, D.test v = decide (encode v = target)) (x : Option V) :
    D.lift.test x = decide (optionIndex encode x = liftIndex target) := by
  rw [← liftTest_index encode D.test target nonnegative hTest]
  cases x <;> rfl

theorem isNone_index {V : Type} (encode : V → Int) (nonnegative : ∀ v, 0 ≤ encode v)
    (x : Option V) : x.isNone = decide (optionIndex encode x = 0) := by
  cases x with
  | none => rfl
  | some v =>
    have h := nonnegative v
    simp [optionIndex, show encode v + 1 ≠ 0 by omega]

theorem foundTarget_index {V : Type} (encode : V → Int) (D : CRV.LraTargeting V) (target : Int)
    (hTest : ∀ v, D.test v = decide (encode v = target)) (v : V) (hv : 0 ≤ encode v)
    (found : D.test v = true) : liftIndex target = encode v + 1 := by
  have eq : encode v = target := of_decide_eq_true ((hTest v).symm.trans found)
  have nonnegative : ¬ target < 0 := by
    omega
  simp [liftIndex, nonnegative, eq]

private def truthQ {σ : RV.Vocabulary} {V : Type} (value : Bool) : CRV.CoreFormula σ V :=
  if value then CRV.lraCoreVerum else CRV.lraCoreFalsum

private def exAdomQ {σ : RV.Vocabulary} {V : Type} (p : CRV.CoreFormula σ (Option V)) :
    CRV.CoreFormula σ V := .exAdom p

private def conjQ {σ : RV.Vocabulary} {V : Type} (p q : CRV.CoreFormula σ V) :
    CRV.CoreFormula σ V := .conj p q

private def eqVarsQ {σ : RV.Vocabulary} {V : Type} (x y : V) : CRV.CoreFormula σ V :=
  .atom (.eq (.var x) (.var y))

private structure Record where
  name : String
  source : Name
  code : String

private def Record.print (d : Record) : IO Unit :=
  LeanVerus.emit "lra_rqc_philly" "" d.name "spec" (privateToUserName d.source).toString d.code

private def expected (actual target : Expr) : MetaM Unit := do
  unless ← withTransparency .all (isDefEq actual target) do
    throwError "expected {target}, found {actual}"

private def appArgs (expr : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless expr.isAppOfArity head arity do
    throwError "expected {head} applied to {arity} arguments, found {expr}"
  return expr.getAppArgs

private def valOf (name : Name) : MetaM Expr := do
  let .defnInfo decl ← getConstInfo name | throwError "expected definition {name}"
  return decl.value

private abbrev Scope := List (FVarId × String)

private def lookup (scope : Scope) (raw : Expr) : MetaM String := do
  let .fvar id := raw.consumeMData | throwError "expected a scoped operand, found {raw}"
  let some name := scope.lookup id | throwError "unbound operand {raw}"
  return name

private inductive Shape where
  | leaf (pattern : String) (fields : Array String)
  | unary (op : String) (interval : Bool)
  | binary (op : String) (interval : Bool)

private def constructors : List (Name × Shape) := [
  (``CRV.CoreFormula.atom, .leaf "LraFormula::Atom(_, _, _)" #["_"]),
  (``CRV.CoreFormula.rel, .leaf "LraFormula::Rel(rel, args)" #["rel", "args"]),
  (``CRV.CoreFormula.tp, .leaf "LraFormula::Tp(v)" #["v"]),
  (``CRV.CoreFormula.neg, .unary "Neg" false),
  (``CRV.CoreFormula.prev, .unary "Prev" true),
  (``CRV.CoreFormula.once, .unary "Once" true),
  (``CRV.CoreFormula.next, .unary "Next" true),
  (``CRV.CoreFormula.eventually, .unary "Eventually" true),
  (``CRV.CoreFormula.exAdom, .unary "ExAdom" false),
  (``CRV.CoreFormula.exR, .unary "ExR" false),
  (``CRV.CoreFormula.conj, .binary "Conj" false),
  (``CRV.CoreFormula.disj, .binary "Disj" false),
  (``CRV.CoreFormula.since, .binary "Since" true),
  (``CRV.CoreFormula.until, .binary "Until" true)
]

private def Shape.names : Shape → Array String
  | .leaf _ fields => fields
  | .unary _ true => #["i", "p"]
  | .unary _ false => #["p"]
  | .binary _ true => #["i", "p", "q"]
  | .binary _ false => #["p", "q"]

private def Shape.pattern (shape : Shape) (rhs : String) : String :=
  let uses token := (rhs.splitOn token).length > 1
  let field token := if uses ("*" ++ token) then token else "_"
  let interval := fun (has : Bool) => if has then "(" ++ (if uses "(i)" then "i" else "_") ++ ")" else ""
  match shape with
  | .leaf p names =>
    if names == #["rel", "args"] then
      "LraFormula::Rel(" ++ (if uses "(rel," then "rel" else "_") ++ ", " ++
        (if uses "args" then "args" else "_") ++ ")"
    else if names == #["v"] then "LraFormula::Tp(" ++ (if uses "v" then "v" else "_") ++ ")"
    else p
  | .unary name has =>
    "LraFormula::Unary(LraUnary::" ++ name ++ interval has ++ ", " ++ field "p" ++ ")"
  | .binary name has =>
    "LraFormula::Binary(LraBinary::" ++ name ++ interval has ++ ", " ++ field "p" ++ ", " ++ field "q" ++ ")"

private def checkCtors (typeName : Name) (seen : List Name) : MetaM Unit := do
  let info ← getConstInfoInduct typeName
  unless seen.Nodup && seen.length == info.ctors.length && info.ctors.all seen.contains do
    throwError "incomplete constructor mapping for {typeName}"

private def eqZero : Rat := 0
private def eqOne : Rat := 1

private def renderIndex (scope : Scope) (e : Expr) : MetaM String := do
  if e.isFVar then return ← lookup scope e
  if e.isAppOfArity ``Option.none 1 then return "0"
  if e.isAppOfArity ``Option.some 2 then
    return (← lookup scope e.getAppArgs[1]!) ++ " + 1"
  throwError "unsupported variable encoding {e}"

private def polyLeaf (scope : Scope) (e : Expr) : MetaM (Bool × String) := do
  if e.isAppOfArity ``RV.Poly.var 2 then
    return (true, ← renderIndex scope e.getAppArgs[1]!)
  let args ← appArgs e ``RV.Poly.const 2
  if ← isDefEq args[1]! (mkConst ``eqZero) then return (false, "0 as real")
  if ← isDefEq args[1]! (mkConst ``eqOne) then return (false, "1 as real")
  throwError "unsupported rational formula literal {e}"

private def lowerEqAtom (scope : Scope) (e : Expr) (inlineAtom : Bool) : MetaM String := do
  let atom ← appArgs e ``CRV.CoreFormula.atom 3
  let pair ← appArgs atom[2]! ``RV.ArithAtom.eq 3
  let (lVar, l) ← polyLeaf scope pair[1]!
  let (rVar, r) ← polyLeaf scope pair[2]!
  if !inlineAtom && lVar && rVar then return "lra_eq_vars(" ++ l ++ ", " ++ r ++ ")"
  let poly (isVar : Bool) (value : String) :=
    "LraPoly::" ++ (if isVar then "Var(" else "Const(") ++ value ++ ")"
  return "LraFormula::Atom(CmpOp::Eq, " ++ poly lVar l ++ ", " ++ poly rVar r ++ ")"

private def emitPrimitive (source : Name) (target sig : String) (arguments : Array String) : MetaM Record := do
  let body ← lambdaTelescope (← valOf source) fun formals body => do
    unless formals.size == arguments.size + 2 do throwError "unexpected primitive signature {source}"
    let scope := ((formals.extract 2 formals.size).zip arguments).toList.map
      (fun (v, name) => (v.fvarId!, name))
    if source == ``truthQ then
      let yes ← unfoldDefinition (mkApp2 (mkConst ``CRV.lraCoreVerum) formals[0]! formals[1]!)
      let no ← unfoldDefinition (mkApp2 (mkConst ``CRV.lraCoreFalsum) formals[0]! formals[1]!)
      let conditional ← appArgs body ``ite 5
      let test ← appArgs conditional[1]! ``Eq 3
      expected test[1]! formals[2]!
      expected test[2]! (mkConst ``Bool.true)
      expected conditional[3]! yes
      expected conditional[4]! no
      let t ← lowerEqAtom scope yes true
      let f ← lowerEqAtom scope no true
      return "if value {\n        " ++ t ++ "\n    } else {\n        " ++ f ++ "\n    }"
    if source == ``eqVarsQ then return ← lowerEqAtom scope body true
    if source == ``exAdomQ then
      let raw ← appArgs body ``CRV.CoreFormula.exAdom 3
      return "LraFormula::Unary(LraUnary::ExAdom, Box::new(" ++ (← lookup scope raw[2]!) ++ "))"
    let raw ← appArgs body ``CRV.CoreFormula.conj 4
    return "LraFormula::Binary(LraBinary::Conj, Box::new(" ++ (← lookup scope raw[2]!) ++
      "), Box::new(" ++ (← lookup scope raw[3]!) ++ "))"
  return ⟨target, source, "pub open spec fn " ++ target ++ sig ++ " -> LraFormula {\n    " ++ body ++ "\n}"⟩

private inductive Algorithm where
  | binds | guarded | separate
  deriving BEq

private def Algorithm.source : Algorithm → Name
  | .binds => ``CRV.bindsWhere
  | .guarded => ``CRV.guardedAdomQ
  | .separate => ``CRV.separateLraDBWith

private def Algorithm.target : Algorithm → String
  | .binds => "lra_binds_where"
  | .guarded => "lra_formula_guarded_adom"
  | .separate => "lra_separate_db"

private def Algorithm.signature : Algorithm → String
  | .binds => "(f: LraFormula, target: int) -> bool"
  | .guarded => "(f: LraFormula) -> bool"
  | .separate => "(f: LraFormula, target: int, sep_tp: bool) -> LraFormula"

private def Algorithm.arity : Algorithm → Nat
  | .binds => 4
  | .guarded => 3
  | .separate => 5

private def child (scope : Scope) (e : Expr) : MetaM String := do
  let name ← lookup scope e
  if name == "p" || name == "q" then return "*" ++ name
  throwError "expected a structural child, found {e}"

private def lowerTarget (scope : Scope) (e : Expr) : MetaM String := do
  if e.isFVar then return ← lookup scope e
  let lift ← appArgs e ``CRV.LraTargeting.lift 2
  return "lra_lift_target(" ++ (← lookup scope lift[1]!) ++ ")"

private def lowerBindTest (scope : Scope) (e : Expr) : MetaM String := do
  if e.isFVar then return ← lookup scope e
  lambdaTelescope e fun args body => do
    unless args.size == 1 do throwError "unexpected binder testing arity"
    let elimination ← appArgs body ``Option.elim 5
    expected elimination[2]! args[0]!
    expected elimination[3]! (mkConst ``Bool.false)
    let target ← lookup scope elimination[4]!
    return "lra_lift_target(" ++ target ++ ")"

private def relationContains (scope : Scope) (input : Expr) (e : Expr) : MetaM String := do
  let fields ← appArgs input ``CRV.CoreFormula.rel 4
  let any ← appArgs e ``List.any 3
  let domain ← appArgs any[1]! ``List.finRange 1
  expected domain[0]! (mkApp2 (mkConst ``RV.Vocabulary.arity) fields[0]! fields[2]!)
  lambdaTelescope any[2]! fun args body => do
    unless args.size == 1 && body.getAppNumArgs == 1 do
      throwError "expected a relation argument test"
    let test ← lookup scope body.getAppFn
    let access := body.getAppArgs[0]!
    unless access.getAppNumArgs == 1 do throwError "expected indexed relation argument"
    expected access.getAppFn fields[3]!
    expected access.getAppArgs[0]! args[0]!
    let relation ← lookup scope fields[3]!
    return relation ++ ".contains(" ++ test ++ ")"

private partial def lower (algorithm : Algorithm) (scope : Scope) (input : Expr) (raw : Expr) : MetaM String := do
  let e := raw.headBeta.consumeMData
  if algorithm == .separate && e.getAppFn.constName? == input.getAppFn.constName? && (← isDefEq e input) then return "f"
  if e.isFVar then
    let text ← lookup scope e
    return if text == "p" || text == "q" then "*" ++ text else text
  if let .letE _ _ value body _ := e then
    return ← lower algorithm scope input (body.instantiate1 value)
  let some head := e.getAppFn.constName? | throwError "unsupported formula equation {e}"
  let args := e.getAppArgs
  let emit := lower algorithm scope input
  if head == ``Bool.true && args.isEmpty then return "true"
  if head == ``Bool.false && args.isEmpty then return "false"
  if (head == ``Bool.and || head == ``Bool.or) && args.size == 2 then
    let op := if head == ``Bool.and then " && " else " || "
    return (← emit args[0]!) ++ op ++ (← emit args[1]!)
  if head == ``Eq && args.size == 3 && args[2]!.isConstOf ``Bool.true then
    expected args[0]! (mkConst ``Bool)
    return ← emit args[1]!
  if head == ``List.any && algorithm == .binds then return ← relationContains scope input e
  if e.isAppOfArity ``CRV.bindsWhere 4 then
    let p ← child scope args[3]!
    let target ← if algorithm == .guarded then
        let isNone ← appArgs args[2]! ``Option.isNone 1
        let _ ← appArgs args[0]! ``Option 1
        expected args[0]! (mkApp (mkConst ``Option [.zero]) isNone[0]!)
        pure "0"
      else lowerBindTest scope args[2]!
    return "lra_binds_where(" ++ p ++ ", " ++ target ++ ")"
  if algorithm == .guarded && e.isAppOfArity ``CRV.guardedAdomQ 3 then
    return "lra_formula_guarded_adom(" ++ (← child scope args[2]!) ++ ")"
  if algorithm == .separate && e.isAppOfArity ``CRV.separateLraDBWith 5 then
    let sepFlag ← lookup scope args[1]!
    let target ← lowerTarget scope args[3]!
    let p ← child scope args[4]!
    return "lra_separate_db(" ++ p ++ ", " ++ target ++ ", " ++ sepFlag ++ ")"
  if algorithm == .separate && e.isAppOfArity ``CRV.separateLraRel 5 then
    let target ← lowerTarget scope args[2]!
    let r ← lookup scope args[3]!
    let tuple ← lookup scope args[4]!
    return "lra_separate_rel(" ++ r ++ ", " ++ tuple ++ ", " ++ target ++ ", " ++ tuple ++ ".len())"
  if algorithm == .separate && e.isAppOfArity ``CRV.separateLraTp 4 then
    return ← emit (← unfoldDefinition e)
  if e.isAppOfArity ``CRV.LraTargeting.test 3 then
    let v ← renderIndex scope args[2]!
    let target ← lowerTarget scope args[1]!
    return v ++ " == " ++ target
  if head == ``ite && args.size == 5 then
    return "if " ++ (← emit args[1]!) ++ " { " ++ (← emit args[3]!) ++ " } else { " ++ (← emit args[4]!) ++ " }"
  if e.isAppOfArity ``CRV.CoreFormula.tp 3 then
    return "LraFormula::Tp(" ++ (← renderIndex scope args[2]!) ++ ")"
  if e.isAppOfArity ``CRV.CoreFormula.atom 3 then return ← lowerEqAtom scope e false
  if let some shape := constructors.lookup head then
    unless args.size == shape.names.size + 2 do throwError "formula constructor signature changed"
    let fields ← (args.extract 2 args.size).mapM emit
    if head == ``CRV.CoreFormula.exAdom then
      return "lra_ex_adom(" ++ fields[0]! ++ ")"
    if head == ``CRV.CoreFormula.conj then
      return "lra_conj(" ++ fields[0]! ++ ", " ++ fields[1]! ++ ")"
    match shape with
    | .unary op interval =>
      let specOp := op ++ (if interval then "(" ++ fields[0]! ++ ")" else "")
      return "LraFormula::Unary(LraUnary::" ++ specOp ++ ", Box::new(" ++ fields.back! ++ "))"
    | .binary op interval =>
      let specOp := op ++ (if interval then "(" ++ fields[0]! ++ ")" else "")
      let lhs := fields[fields.size - 2]!
      return "LraFormula::Binary(LraBinary::" ++ specOp ++ ", Box::new(" ++ lhs ++ "), Box::new(" ++ fields.back! ++ "))"
    | .leaf .. => throwError "unsupported formula construction {e}"
  throwError "unsupported separation equation {e}"

private def compileEquation (algorithm : Algorithm) (theoremName : Name) :
    MetaM (Name × String × String) := do
  forallTelescope (← getConstInfo theoremName).type fun _ goal => do
    let eq ← appArgs goal ``Eq 3
    let args ← appArgs eq[1]! algorithm.source algorithm.arity
    let formula := args.back!
    let ctor := formula.getAppFn.constName!
    let some shape := constructors.lookup ctor | throwError "unmapped formula constructor {ctor}"
    let fields ← appArgs formula ctor (shape.names.size + 2)
    let mut scope : Scope := []
    for field in fields.extract 2 fields.size, name in shape.names do
      let .fvar id := field | throwError "expected a symbolic constructor field"
      if name != "_" then scope := (id, name) :: scope
    if algorithm == .binds || algorithm == .separate then
      let operand := if algorithm == .binds then args[2]! else args[3]!
      let .fvar id := operand | throwError "expected symbolic targeting"
      scope := (id, "target") :: scope
    if algorithm == .separate then
      let .fvar id := args[1]! | throwError "expected a fixed separation flag"
      scope := (id, "sep_tp") :: scope
    let rhs ← lower algorithm scope formula eq[2]!
    return (ctor, shape.pattern rhs, rhs)

private def compileAlgorithm (algorithm : Algorithm) : MetaM Record := do
  let some equations ← getEqnsFor? algorithm.source | throwError "missing equations for {algorithm.source}"
  let arms ← equations.toList.mapM (compileEquation algorithm)
  checkCtors ``CRV.CoreFormula (arms.map Prod.fst)
  let branches := (arms.map (fun (_, _, body) => body)).eraseDups.map fun body =>
    let patterns := arms.filterMap fun (_, pattern, rhs) => if rhs == body then some pattern else none
    "        " ++ String.intercalate "\n            | " patterns ++ " => " ++ body ++ ",\n"
  let code := "pub open spec fn " ++ algorithm.target ++ algorithm.signature ++ "\n    decreases f,\n{\n" ++
    "    match f {\n" ++ String.join branches ++ "    }\n}"
  return ⟨algorithm.target, algorithm.source, code⟩

private def compileGuardWrapper : MetaM Record := do
  let source := ``CRV.guardedAdomQ_iff
  forallTelescope (← getConstInfo source).type fun _ goal => do
    let eq ← appArgs goal ``Iff 2
    let premise ← appArgs eq[0]! ``Eq 3
    expected premise[2]! (mkConst ``Bool.true)
    let semantic ← appArgs premise[1]! ``CRV.guardedAdomQ 3
    let event ← appArgs eq[1]! ``CRV.EventGuardedAdom 4
    expected semantic[2]! event[3]!
    return ⟨"core_formula_guarded_adom_spec", source,
      "pub open spec fn core_formula_guarded_adom_spec(f: CoreFormula) -> bool {\n" ++
      "    lra_formula_guarded_adom(lra_formula_view(f))\n}"⟩


theorem separateRel_clamp {σ : RV.Vocabulary} (r : σ.Rel) (remaining : Nat)
    {V : Type} (D : CRV.LraTargeting V) (args : Fin (σ.arity r) → V) :
    CRV.separateLraRelGo r remaining D args =
      CRV.separateLraRelGo r (min remaining (σ.arity r)) D args := by
  induction remaining with
  | zero => rfl
  | succ k ih =>
    by_cases valid : k < σ.arity r
    · rw [min_eq_left (by omega : k + 1 ≤ σ.arity r)]
    · rw [CRV.separateLraRelGo, dite_eq_right valid, ih,
        min_eq_right (by omega : σ.arity r ≤ k),
        min_eq_right (by omega : σ.arity r ≤ k + 1)]

theorem argsContain_index {V : Type} {n : Nat} (args : Fin n → V)
    (encode : V → Int) (test : V → Bool) (target : Int)
    (hTest : ∀ v, test v = decide (encode v = target)) :
    (List.finRange n).any (fun i => test (args i)) =
      ((List.finRange n).map (fun i => encode (args i))).contains target := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, hTest]

theorem replaceArgument_index {V : Type} (encode : V → Int) (atIndex current : Nat) (old : V) :
    optionIndex encode (if current = atIndex then none else some old) =
      if current = atIndex then 0 else encode old + 1 := by
  split <;> rfl

private def checkRelBase (theoremName : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo theoremName).type fun _ goal => do
    let eq ← appArgs goal ``Eq 3
    let lhs ← appArgs eq[1]! ``CRV.separateLraRelGo 6
    expected lhs[2]! (toExpr (0 : Nat))
    expected eq[2]! (mkAppN (mkConst ``CRV.CoreFormula.rel) #[lhs[0]!, lhs[3]!, lhs[1]!, lhs[5]!])

private def lowerRelSucc (theoremName : Name) : MetaM String := do
  forallTelescope (← getConstInfo theoremName).type fun _ goal => do
    let eq ← appArgs goal ``Eq 3
    let lhs ← appArgs eq[1]! ``CRV.separateLraRelGo 6
    let next ← appArgs lhs[2]! ``Nat.succ 1
    let k := next[0]!
    let vocab := lhs[0]!
    let relation := lhs[1]!
    let carrier := lhs[3]!
    let targeting := lhs[4]!
    let tuple := lhs[5]!
    let arity := mkApp2 (mkConst ``RV.Vocabulary.arity) vocab relation
    let recur := mkAppN (mkConst ``CRV.separateLraRelGo) (lhs.set! 2 k)
    let guard ← appArgs eq[2]! ``dite 5
    let check ← appArgs guard[1]! ``LT.lt 4
    expected check[0]! (mkConst ``Nat)
    expected check[1]! (mkConst ``instLTNat)
    expected check[2]! k
    expected check[3]! arity
    lambdaTelescope guard[4]! fun fs branch => do
      unless fs.size == 1 do throwError "expected arity miss branch"
      expected branch recur
    lambdaTelescope guard[3]! fun fs branch => do
      unless fs.size == 1 do throwError "expected arity hit branch"
      let pos := mkApp3 (mkConst ``Fin.mk) arity k fs[0]!
      let selected := mkApp tuple pos
      let .letE _ _ value body _ := branch | throwError "missing selected relation argument"
      expected value pos
      let tests ← appArgs (body.instantiate1 value) ``ite 5
      let checks ← appArgs tests[1]! ``Eq 3
      expected checks[0]! (mkConst ``Bool)
      expected checks[1]! (mkApp3 (mkConst ``CRV.LraTargeting.test) carrier targeting selected)
      expected checks[2]! (mkConst ``Bool.true)
      expected tests[4]! recur
      let ex ← appArgs tests[3]! ``CRV.CoreFormula.exAdom 3
      let inserted ← appArgs ex[2]! ``CRV.CoreFormula.conj 4
      let none := mkApp (mkConst ``Option.none [.zero]) carrier
      let someTarget := mkApp2 (mkConst ``Option.some [.zero]) carrier selected
      let comparison := mkAppN (mkConst ``eqVarsQ) #[vocab, mkApp (mkConst ``Option [.zero]) carrier, none, someTarget]
      expected inserted[2]! comparison
      let again ← appArgs inserted[3]! ``CRV.separateLraRelGo 6
      expected again[0]! vocab
      expected again[1]! relation
      expected again[2]! k
      expected again[3]! (mkApp (mkConst ``Option [.zero]) carrier)
      expected again[4]! (mkApp2 (mkConst ``CRV.LraTargeting.lift) carrier targeting)
      lambdaTelescope again[5]! fun formals updated => do
        unless formals.size == 1 do throwError "relation argument update must bind one index"
        let j := formals[0]!
        let choices ← appArgs updated ``ite 5
        let hit ← appArgs choices[1]! ``Eq 3
        expected hit[0]! (mkConst ``Nat)
        expected hit[1]! (mkApp2 (mkConst ``Fin.val) arity j)
        expected hit[2]! k
        expected choices[3]! none
        expected choices[4]! (mkApp2 (mkConst ``Option.some [.zero]) carrier (mkApp tuple j))
    return "    if remaining == 0 {\n        LraFormula::Rel(rel, args)\n" ++
      "    } else {\n        let i = remaining - 1;\n        if i >= args.len() {\n" ++
      "            lra_separate_rel(rel, args, target, i as nat)\n" ++
      "        } else if args[i] == target {\n" ++
      "            let lifted = Seq::new(args.len(), |j: int| if j == i { 0 } else { args[j] + 1 });\n" ++
      "            lra_ex_adom(lra_conj(\n                lra_eq_vars(0, target + 1),\n" ++
      "                lra_separate_rel(rel, lifted, lra_lift_target(target), i as nat),\n" ++
      "            ))\n        } else {\n            lra_separate_rel(rel, args, target, i as nat)\n" ++
      "        }\n    }\n"

private def compileRel : MetaM Record := do
  let source := ``CRV.separateLraRelGo
  let some eqns ← getEqnsFor? source | throwError "missing relation equations"
  let [base, step] := eqns.toList | throwError "expected relation base and successor case"
  checkRelBase base
  let body ← lowerRelSucc step
  let name := "lra_separate_rel"
  return ⟨name, source, "pub open spec fn lra_separate_rel(\n    rel: Seq<char>, args: Seq<int>, target: int, remaining: nat,\n" ++
    ") -> LraFormula\n    decreases remaining,\n{\n" ++ body ++ "}"⟩

private def checkAxioms (source : Name) : MetaM Unit := do
  for usedAxiom in ← collectAxioms source do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains usedAxiom do
      throwError "unexpected axiom {usedAxiom} in {source}"


run_meta do
  let prim ← [
    (``truthQ, "lra_truth_formula", "(value: bool)", #["value"]),
    (``exAdomQ, "lra_ex_adom", "(p: LraFormula)", #["p"]),
    (``conjQ, "lra_conj", "(p: LraFormula, q: LraFormula)", #["p", "q"]),
    (``eqVarsQ, "lra_eq_vars", "(x: int, y: int)", #["x", "y"])
  ].mapM fun (n, toName, sig, args) => emitPrimitive n toName sig args
  let algorithms ← [Algorithm.binds, .guarded, .separate].mapM compileAlgorithm
  let wrapper ← compileGuardWrapper
  let rel ← compileRel
  let records := prim ++ algorithms ++ [wrapper, rel]
  for source in [``liftTest_index, ``liftTarget_index, ``isNone_index, ``foundTarget_index,
      ``separateRel_clamp, ``argsContain_index, ``replaceArgument_index] ++ records.map (·.source) do
    checkAxioms source
  for record in records do record.print
  LeanVerus.emit "compiler" "" "lra_source_guarded" "exec" wrapper.source.toString
    "pub(crate) fn lra_source_guarded(formula: &CoreFormula) -> (ok: bool)
    ensures
        ok == core_formula_guarded_adom_spec(*formula),"

end LeanVerus.LraSeparation
