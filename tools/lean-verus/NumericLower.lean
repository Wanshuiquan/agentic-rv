import Lean
import NumericModel

/-! Lower the common integer expression fragment used by numeric contracts. -/

namespace LeanVerus.Numeric

open Lean Meta

def specDeclarations : List Name := [
  ``rat_wf, ``rat_eq, ``rat_lt, ``rat_le, ``rat_add, ``rat_sub,
  ``rat_mul, ``rat_neg, ``rat_mid, ``rat_zero]

def pairType : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Int) (mkConst ``Int)

def requireType (e t : Expr) : MetaM Unit := do
  unless ← isDefEq (← inferType e) t do
    throwError "expected {t} in numeric spec, found {← inferType e}: {e}"

abbrev Scope := List (FVarId × String)

structure Term where
  code : String
  precedence : Nat := 100

def Term.atPrec (term : Term) (precedence : Nat) : String :=
  if term.precedence < precedence then "(" ++ term.code ++ ")" else term.code

def Term.binary (op : String) (precedence : Nat) (left right : Term) : Term :=
  -- The right side needs tighter precedence for Rust's left-associative
  -- operators. Conjunction and disjunction are semantically associative.
  let rightPrecedence := if op == "&&" || op == "||" then precedence else precedence + 1
  ⟨left.atPrec precedence ++ " " ++ op ++ " " ++ right.atPrec rightPrecedence, precedence⟩

private structure Binary where
  op : String
  precedence : Nat
  arity : Nat
  type : Expr

private def binOps : List (Name × Binary) :=
  let int := mkConst ``Int
  let prop := mkSort .zero
  [(``HAdd.hAdd, ⟨"+", 60, 6, int⟩), (``HSub.hSub, ⟨"-", 60, 6, int⟩),
   (``HMul.hMul, ⟨"*", 70, 6, int⟩), (``HDiv.hDiv, ⟨"/", 70, 6, int⟩),
   (``HMod.hMod, ⟨"%", 70, 6, int⟩), (``LE.le, ⟨"<=", 50, 4, int⟩),
   (``LT.lt, ⟨"<", 50, 4, int⟩), (``GT.gt, ⟨">", 50, 4, int⟩),
   (``GE.ge, ⟨">=", 50, 4, int⟩), (``Eq, ⟨"==", 40, 3, int⟩),
   (``Ne, ⟨"!=", 40, 3, int⟩), (``And, ⟨"&&", 30, 2, prop⟩),
   (``Or, ⟨"||", 20, 2, prop⟩), (``Iff, ⟨"<==>", 10, 2, prop⟩)]

/-- Check resolved typeclass parameters against the standard operations.
Accepting the operator name alone would silently miscompile local instances. -/
private def requireStandard (fn : Name) (e : Expr) (explicit : Array Expr) : MetaM Unit := do
  let standard ← mkAppM fn explicit
  unless ← isDefEq e standard do
    throwError "nonstandard operation in numeric spec: {e}"

/-- Only the integer/positive-denominator pair fragment is supported here.
Use expression structure, resolved types and exact local variable IDs. -/
abbrev Extension := Scope → (Expr → MetaM Term) → Expr → MetaM (Option Term)

partial def translateWith (extension : Extension) (scope : Scope) (raw : Expr) : MetaM Term := do
  let e := raw.consumeMData
  let translate := translateWith extension scope
  if let some custom ← extension scope translate e then return custom
  if e.isFVar then
    let some text := scope.lookup e.fvarId! | throwError "unbound numeric spec variable {e}"
    return ⟨text, if text.endsWith " as int" then 75 else 100⟩
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let args := e.getAppArgs
    requireType e (mkConst ``Int)
    let some n := args[1]!.rawNatLit? | throwError "expected integer literal: {e}"
    let v := mkIntLit (Int.ofNat n)
    unless ← isDefEq e v do throwError "nonstandard integer literal: {e}"
    return ⟨toString n, 100⟩
  let some name := e.getAppFn.constName? | throwError "unsupported numeric spec expression {e}"
  let args := e.getAppArgs
  if let some bin := binOps.lookup name then
    unless args.size == bin.arity do throwError "unexpected arity for {name}: {e}"
    let left := args[args.size - 2]!
    let right := args.back!
    requireType left bin.type
    requireType right bin.type
    requireStandard name e #[left, right]
    let left ← translate left
    let right ← translate right
    return Term.binary bin.op bin.precedence left right
  if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Not 1 then
    let a := args.back!
    let neg := name == ``Neg.neg
    requireType a (if neg then mkConst ``Int else mkSort .zero)
    requireStandard name e #[a]
    return ⟨(if neg then "-" else "!") ++ (← translate a).atPrec 81, 80⟩
  if e.isAppOfArity ``ite 5 then
    let pred := args[1]!
    let yes := args[3]!
    let no := args[4]!
    requireType pred (mkSort .zero)
    requireType yes (mkConst ``Int)
    requireType no (mkConst ``Int)
    -- Int conditionals have the same branches under any lawful decision
    -- procedure for the emitted proposition.
    return ⟨"if " ++ (← translate pred).code ++ " { " ++ (← translate yes).code ++
      " } else { " ++ (← translate no).code ++ " }", 1⟩
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    requireType args.back! pairType
    let a ← translate args.back!
    return ⟨a.atPrec 90 ++ if name == ``Prod.fst then ".0" else ".1", 90⟩
  if e.isAppOfArity ``Prod.mk 4 then
    requireType e pairType
    return ⟨"(" ++ (← translate args[2]!).code ++ ", " ++ (← translate args[3]!).code ++ ")", 100⟩
  if specDeclarations.contains name then
    let info ← getConstInfo name
    return ← forallTelescope info.type fun params _ => do
      unless args.size == params.size do throwError "unexpected arity for {name}: {e}"
      let terms ← args.mapM (translate)
      return ⟨name.getString! ++ "(" ++ String.intercalate ", " (terms.toList.map (·.code)) ++ ")", 100⟩
  throwError "unsupported numeric spec expression {e}"

def translate : Scope → Expr → MetaM Term :=
  translateWith fun _ _ _ => pure none

def requireVarName (name : Name) : MetaM String := do
  let text := name.toString
  unless !text.isEmpty && text.front.isAscii && text.front.isAlpha
      && text.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) do
    throwError "unsupported numeric specification binder: {name}"
  return text

def contract (label : String) (conjuncts : Array String) : String :=
  if conjuncts.isEmpty then "" else
    ("\n    " ++ label) ++ String.join (conjuncts.toList.map fun a => "\n        " ++ a ++ ",")

/-- Compile a three-way comparator from exhaustive equations. The last
argument is the result ordering. Earlier arguments use one numeric view. -/
def orderingContract (source : Name) (ty : Expr) (inputs : List String)
    (render : Scope → Expr → MetaM Term) : MetaM String := do
  let some eqs ← getEqnsFor? source | throwError "expected ordering equations for {source}"
  let cases ← eqs.toList.mapM fun name => do
    forallTelescope (← getConstInfo name).type fun xs e => do
      unless xs.size == inputs.length && e.isAppOfArity ``Eq 3 do
        throwError "expected ordering equation: {e}"
      for x in xs do requireType x ty
      let lhs := e.getAppArgs[1]!
      unless lhs.isAppOfArity source (xs.size + 1) && lhs.getAppArgs.extract 0 xs.size == xs do
        throwError "unexpected comparator arguments: {e}"
      let some tag := lhs.getAppArgs.back!.constName? | throwError "expected Ordering constructor"
      let rhs := e.getAppArgs[2]!
      requireType rhs (mkSort .zero)
      let scope := (xs.toList.map Expr.fvarId!).zip inputs
      return (tag, (← render scope rhs).code)
  let branches ← [(``Ordering.lt, "Less"), (``Ordering.eq, "Equal"),
      (``Ordering.gt, "Greater")].mapM fun (tag, variant) => do
    let some rhs := cases.lookup tag | throwError "missing order case: {tag}"
    return "            Ordering::" ++ variant ++ " => " ++ rhs ++ ",\n"
  unless cases.length == branches.length do throwError "unexpected comparison order cases"
  return contract "ensures" #["match o {\n" ++ String.join branches ++ "        }"]

def withBody (decl : Name) (inputs : List String) (k : Scope → Expr → MetaM α) : MetaM α := do
  let some val := (← getConstInfo decl).value? | throwError "expected numeric definition: {decl}"
  lambdaTelescope val fun params body => do
    unless params.size == inputs.length do throwError "unexpected parameter count for {decl}"
    k ((params.toList.map Expr.fvarId!).zip inputs) body

end LeanVerus.Numeric
