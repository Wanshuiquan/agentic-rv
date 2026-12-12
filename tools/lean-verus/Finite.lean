import Emit
import CrvBlock6.CertifiedIntervalFilter
import CrvBlock3.RqcLRA

open Lean Meta

namespace LeanVerus.Finite

/-- Each constructor map pairs a Lean constant with the spelling of its Rust
variant. Domain registration fails if either list is ambiguous or if a Lean
constructor is missing or carries data. -/
structure Domain where
  leanType : Name
  rustType : String
  variants : List (Name × String)

private def intervalTruth : Domain :=
  ⟨``CRV.IntervalBool3, "IntervalBool3",
    [(``CRV.IntervalBool3.certFalse, "IntervalBool3::CertFalse"),
     (``CRV.IntervalBool3.unknown, "IntervalBool3::Unknown"),
     (``CRV.IntervalBool3.certTrue, "IntervalBool3::CertTrue")]⟩

private def sign : Domain :=
  ⟨``CRV.Sign3, "Sign3",
    [(``CRV.Sign3.neg, "Sign3::Neg"), (``CRV.Sign3.zero, "Sign3::Zero"),
     (``CRV.Sign3.pos, "Sign3::Pos")]⟩

private def comparison : Domain :=
  ⟨``CRV.CmpOp, "CmpOp",
    [(``CRV.CmpOp.eq, "CmpOp::Eq"), (``CRV.CmpOp.ne, "CmpOp::Ne"),
     (``CRV.CmpOp.lt, "CmpOp::Lt"), (``CRV.CmpOp.le, "CmpOp::Le"),
     (``CRV.CmpOp.gt, "CmpOp::Gt"), (``CRV.CmpOp.ge, "CmpOp::Ge")]⟩

private def truth : Domain :=
  ⟨``Bool, "bool", [(``Bool.false, "false"), (``Bool.true, "true")]⟩

private def allDomains := [intervalTruth, sign, comparison, truth]

private def checkDomain (domain : Domain) : MetaM Unit := do
  let .inductInfo decl ← getConstInfo domain.leanType
    | throwError "expected finite inductive type {domain.leanType}"
  let names := domain.variants.map Prod.fst
  let spellings := domain.variants.map Prod.snd
  unless decl.numParams == 0 && decl.numIndices == 0 && decl.levelParams.isEmpty &&
      !decl.ctors.isEmpty && names.Nodup && spellings.Nodup &&
      decl.ctors.all names.contains && names.length == decl.ctors.length do
    throwError "incomplete or ambiguous constructor map for {domain.leanType}"
  for constructor in decl.ctors do
    let .ctorInfo info ← getConstInfo constructor
      | throwError "expected constructor {constructor}"
    unless info.numFields == 0 do
      throwError "constructor {constructor} has fields"

private def domainFor (t : Expr) : MetaM Domain := do
  let .const type [] := t | throwError "expected finite inductive type, found {t}"
  let some domain := allDomains.find? (fun d => d.leanType == type)
    | throwError "unsupported finite type {t}"
  checkDomain domain
  return domain

/-! ## Small Lean definitions and theorems used by the Rust interface

These definitions give a name to the interpretation of a Kleene value in
`evalBoolNRA3_sound` and to its information order. Exhaustive Lean proofs tie
the interpretation and order to the imported truth operations. -/

def kleeneConsistent (v : CRV.IntervalBool3) (truth : Bool) : Bool :=
  (v != .certTrue || truth) && (v != .certFalse || !truth)

def kleeneInfoLe (a b : CRV.IntervalBool3) : Bool :=
  a == .unknown || a == b

theorem kleene_neg_sound (a : CRV.IntervalBool3) (truth : Bool) :
    kleeneConsistent a truth = true → kleeneConsistent a.neg (!truth) = true := by
  cases a <;> cases truth <;> decide

theorem kleene_and_sound (a b : CRV.IntervalBool3) (a_truth b_truth : Bool) :
    kleeneConsistent a a_truth = true → kleeneConsistent b b_truth = true →
    kleeneConsistent (a.and b) (a_truth && b_truth) = true := by
  cases a <;> cases b <;> cases a_truth <;> cases b_truth <;> decide

theorem kleene_or_sound (a b : CRV.IntervalBool3) (a_truth b_truth : Bool) :
    kleeneConsistent a a_truth = true → kleeneConsistent b b_truth = true →
    kleeneConsistent (a.or b) (a_truth || b_truth) = true := by
  cases a <;> cases b <;> cases a_truth <;> cases b_truth <;> decide

theorem kleene_neg_monotone (a a_refined : CRV.IntervalBool3) :
    kleeneInfoLe a a_refined = true → kleeneInfoLe a.neg a_refined.neg = true := by
  cases a <;> cases a_refined <;> decide

theorem kleene_and_monotone (a b a_refined b_refined : CRV.IntervalBool3) :
    kleeneInfoLe a a_refined = true → kleeneInfoLe b b_refined = true →
    kleeneInfoLe (a.and b) (a_refined.and b_refined) = true := by
  cases a <;> cases b <;> cases a_refined <;> cases b_refined <;> decide

theorem kleene_or_monotone (a b a_refined b_refined : CRV.IntervalBool3) :
    kleeneInfoLe a a_refined = true → kleeneInfoLe b b_refined = true →
    kleeneInfoLe (a.or b) (a_refined.or b_refined) = true := by
  cases a <;> cases b <;> cases a_refined <;> cases b_refined <;> decide

def negateSign (s : CRV.Sign3) : CRV.Sign3 := CRV.Sign3.mul .neg s

structure Slot where
  source : Name
  moduleName : String
  owner : String
  specName : String
  execName : String
  args : List String
  result : String
  execArgs : List String := []

private def slots : List Slot :=
  [⟨``CRV.IntervalBool3.neg, "nra_interval_filter", "", "not3_spec", "not3", ["a"], "r", []⟩,
   ⟨``CRV.IntervalBool3.and, "nra_interval_filter", "", "and3_spec", "and3", ["a", "b"], "r", []⟩,
   ⟨``CRV.IntervalBool3.or, "nra_interval_filter", "", "or3_spec", "or3", ["a", "b"], "r", []⟩,
   ⟨``CRV.CmpOp.holdsSign, "nra_rqc", "", "cmp_holds_sign_spec", "cmp_holds_sign",
      ["op", "s"], "b", []⟩,
   ⟨``CRV.Sign3.mul, "nra_rqc", "Sign3", "mul_sign_spec", "mul_sign",
      ["a", "b"], "res", ["self", "rhs"]⟩,
   ⟨``negateSign, "nra_rqc", "Sign3", "neg_sign_spec", "neg_sign", ["s"], "res", ["self"]⟩,
   ⟨``kleeneConsistent, "nra_interval_filter", "", "kleene3_consistent_spec", "",
      ["v", "truth"], "", []⟩,
   ⟨``kleeneInfoLe, "nra_interval_filter", "", "info_le3_spec", "", ["a", "b"], "", []⟩]

private def tuple (xs : List String) : String :=
  match xs with
  | [x] => x
  | _ => "(" ++ String.intercalate ", " xs ++ ")"

private def allInputs : List Domain → List (List (Name × String))
  | [] => [[]]
  | d :: ds => d.variants.flatMap fun value => (allInputs ds).map (value :: ·)

/-- Each row uses kernel reduction of a closed application of the source function.
An expression that fails to reduce to a registered constructor is rejected. -/
private def rustValue (body : Expr) (domain : Domain) : MetaM String := do
  let .const output [] ← withTransparency .all (whnf body)
    | throwError "finite result did not reduce to a constructor: {body}"
  let some rust := domain.variants.lookup output
    | throwError "unmapped constructor {output}"
  return rust

private def specArgs (args : List String) (domains : List Domain) : String :=
  String.intercalate ", " (List.zipWith (fun a d => a ++ ": " ++ d.rustType) args domains)

private def execDefinition (slot : Slot) (domains : List Domain) (ret : String) : MetaM String := do
  let args := if slot.execArgs.isEmpty then slot.args else slot.execArgs
  unless args.length == domains.length && args.Nodup do
    throwError "invalid exec arguments for {slot.source}"
  let hasReceiver := !slot.owner.isEmpty
  if hasReceiver then
    unless args.head? == some "self" && domains.head?.map (·.rustType) == some slot.owner do
      throwError "invalid receiver for {slot.source}"
  let params := if hasReceiver then
      if args.length == 1 then "self" else "self, " ++ specArgs (args.drop 1) (domains.drop 1)
    else specArgs args domains
  return s!"pub fn {slot.execName}({params}) -> ({slot.result}: {ret})\n" ++
    s!"    ensures\n        {slot.result} == {slot.specName}({String.intercalate ", " args}),"

private def emitSlot (slot : Slot) : MetaM Unit := do
  let info ← getConstInfo slot.source
  unless info.levelParams.isEmpty do
    throwError "expected monomorphic finite declaration {slot.source}"
  forallTelescope info.type fun xs resultType => do
    unless xs.size == slot.args.length && slot.args.Nodup && !slot.args.isEmpty do
      throwError "invalid spec arguments for {slot.source}"
    let domains ← xs.toList.mapM fun x => do domainFor (← inferType x)
    -- Bound the size of generated tables so a larger registration fails with a
    -- diagnostic before enumerating its product.
    let cases := domains.foldl (fun n d => n * d.variants.length) 1
    unless cases ≤ 64 do
      throwError "finite domain product for {slot.source} has {cases} cases (limit 64)"
    let out ← domainFor resultType
    let rows ← (allInputs domains).mapM fun row => do
      let body := mkAppN (mkConst slot.source) ((row.map (mkConst ·.1)).toArray)
      let value ← rustValue body out
      return s!"        {tuple (row.map Prod.snd)} => {value},"
    let spec := s!"pub open spec fn {slot.specName}({specArgs slot.args domains}) -> {out.rustType} " ++
      "{\n    match " ++ tuple slot.args ++ " {\n" ++ String.intercalate "\n" rows ++ "\n    }\n}"
    let source := slot.source.toString
    LeanVerus.emit slot.moduleName "" slot.specName "spec" source spec
    unless slot.execName.isEmpty do
      let exec ← execDefinition slot domains out.rustType
      LeanVerus.emit slot.moduleName slot.owner slot.execName "exec" source exec

def comparisonVocabulary : RV.Vocabulary where
  Rel := Empty
  finite := inferInstance
  arity := Empty.elim

def tStarRef : RV.Poly Bool := .var false
def tRef : RV.Poly Bool := .var true

def lraNegInfAtom (op : CRV.CmpOp) : CRV.CoreFormula comparisonVocabulary Bool :=
  CRV.lraVSubstNegInfAtom op

def lraExactAtom (op : CRV.CmpOp) : CRV.CoreFormula comparisonVocabulary Bool :=
  .atom (CRV.mkArithAtom op tStarRef tRef)

def lraAfterAtom (op : CRV.CmpOp) : CRV.CoreFormula comparisonVocabulary Bool :=
  CRV.lraVSubstAfterAtom op tStarRef tRef

def rationalAtomHolds(atom : CRV.CoreFormula comparisonVocabulary Bool) (x y : ℚ) : Prop :=
  match atom with
  | .atom a => a.eval (fun b => if b then (y : ℝ) else (x : ℝ))
  | _ => False

def lraNegInfHolds (op : CRV.CmpOp) : Prop := rationalAtomHolds (lraNegInfAtom op) 0 0
def lraExactHolds (op : CRV.CmpOp) (x y : ℚ) : Prop := rationalAtomHolds (lraExactAtom op) x y
def lraAfterHolds (op : CRV.CmpOp) (x y : ℚ) : Prop := rationalAtomHolds (lraAfterAtom op) x y

theorem lraNegInf_sound (op : CRV.CmpOp) (z t : ℚ) (h : z < t) :
    lraNegInfHolds op ↔ op.eval z t := by
  cases op <;> simp [lraNegInfHolds, rationalAtomHolds, lraNegInfAtom, CRV.lraVSubstNegInfAtom,
    CRV.lraCoreVerum, CRV.lraCoreFalsum, RV.ArithAtom.eval, RV.Poly.eval,
    CRV.CmpOp.eval, h, h.ne, h.le, h.not_gt, h.not_ge]

theorem lraExact_sound (op : CRV.CmpOp) (t_star t z : ℚ) (h : z = t_star) :
    lraExactHolds op t_star t ↔ op.eval z t := by
  subst z
  cases op <;> simp [lraExactHolds, rationalAtomHolds, lraExactAtom, CRV.mkArithAtom,
    tStarRef, tRef, RV.ArithAtom.eval, RV.Poly.eval, CRV.CmpOp.eval]

theorem lraAfter_sound (op : CRV.CmpOp) (t_star t z : ℚ) (h : t_star < z)
    (hBound : t_star < t → z < t) : lraAfterHolds op t_star t ↔ op.eval z t := by
  by_cases hlt : t_star < t
  · have hz := hBound hlt
    cases op <;> simp [lraAfterHolds, rationalAtomHolds, lraAfterAtom, CRV.lraVSubstAfterAtom,
      tStarRef, tRef, CRV.lraCoreVerum, CRV.lraCoreFalsum, RV.ArithAtom.eval, RV.Poly.eval,
      CRV.CmpOp.eval, hlt, hlt.not_ge, hz, hz.ne, hz.le, hz.not_gt, hz.not_ge]
  · have hle := le_of_not_gt hlt
    have hz := hle.trans_lt h
    cases op <;> simp [lraAfterHolds, rationalAtomHolds, lraAfterAtom, CRV.lraVSubstAfterAtom,
      tStarRef, tRef, CRV.lraCoreVerum, CRV.lraCoreFalsum, RV.ArithAtom.eval, RV.Poly.eval,
      CRV.CmpOp.eval, hlt, hle, hz, hz.ne', hz.le, hz.not_gt, hz.not_ge]

theorem holdsSign_iff_rat (op : CRV.CmpOp) (a : ℚ) :
    op.holdsSign (CRV.Sign3.ofRat a) = true ↔ op.eval a 0 := by
  have h := CRV.holdsSign_iff op (a : ℝ)
  rw [CRV.Sign3.ofReal_ratCast] at h
  cases op <;> simpa [CRV.CmpOp.eval] using h

/-! ## Projection of the Cohen–Hörmander interval split

A single final open interval with no extraneous columns reveals the branch and
the newly inserted sign chosen by the original Lean lifting routine. -/

def hormanderSplitRaw(left right : CRV.Sign3) : Option (Bool × CRV.Sign3) :=
  match CRV.insertPolyFromCompressed 0 right left [([], .zero)] [] with
  | [[s]] => some (false, s)
  | [[l], [.zero], [r]] => if l == left && r == right then some (true, l) else none
  | _ => none

def hormanderSplit (left right : CRV.Sign3) : Bool × CRV.Sign3 :=
  (hormanderSplitRaw left right).getD (false, .zero)

theorem hormanderSplit_supported (left right : CRV.Sign3) :
    hormanderSplitRaw left right = some (hormanderSplit left right) := by
  cases left <;> cases right <;> rfl

theorem hormanderSplit_sound (left right : CRV.Sign3) :
    ((hormanderSplit left right).1 = true ↔
      (left = .neg ∧ right = .pos) ∨ (left = .pos ∧ right = .neg)) ∧
    ((hormanderSplit left right).1 = true → (hormanderSplit left right).2 = left) ∧
    ((hormanderSplit left right).1 = false ∧ left ≠ .zero ∧ right ≠ .zero →
      left = right ∧ (hormanderSplit left right).2 = left) := by
  cases left <;> cases right <;> decide

section
open CRV

theorem signOfRatNeg(a : ℚ) : Sign3.ofRat (-a) = negateSign (Sign3.ofRat a) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have hn := neg_pos.mpr h
    simp [Sign3.ofRat, negateSign, Sign3.mul, h, hn.not_gt, hn.ne']
  · simp [Sign3.ofRat, negateSign, Sign3.mul]
  · have hn := neg_lt_zero.mpr h
    simp [Sign3.ofRat, negateSign, Sign3.mul, h.not_gt, h.ne', hn]

theorem signOfRatMul (a b : ℚ) :
    Sign3.ofRat (a * b) = Sign3.mul (Sign3.ofRat a) (Sign3.ofRat b) := by
  simp only [← Sign3.ofReal_ratCast, Rat.cast_mul]
  exact Sign3.ofReal_mul (a : ℝ) (b : ℝ)

def signPowerParity (s : Sign3) (n : Nat) : Sign3 :=
  if n = 0 then .pos else
    match s with
    | .pos => .pos
    | .zero => .zero
    | .neg => if n % 2 = 0 then .pos else .neg

private theorem signPowerNeg (n : Nat) :
    Sign3.pow .neg n = if n % 2 = 0 then .pos else .neg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Sign3.pow.eq_2, ih]
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [Sign3.mul, h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [Sign3.mul, h, h']

theorem signPower_parity (s : Sign3) (n : Nat) : Sign3.pow s n = signPowerParity s n := by
  cases s with
  | neg =>
    rw [signPowerNeg]
    by_cases h : n = 0 <;> simp [signPowerParity, h]
  | pos =>
    induction n with
    | zero => rfl
    | succ n ih => simp [signPowerParity, Sign3.pow.eq_2, Sign3.mul_pos_left] at ih ⊢; exact ih
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [signPowerParity, Sign3.pow.eq_2, Sign3.mul_zero_left]

end

/-! ## Theorem signature lowering -/

private abbrev ProofScope := List (FVarId × String)

private def constructorSpelling (n : Name) : Option String :=
  allDomains.findSome? (fun d => d.variants.lookup n)

private def zeroRat : ℚ := 0

def evalRatCmp (op : CRV.CmpOp) (x y : ℚ) : Prop := op.eval x y

/-- Rust priority of terms emitted without surrounding parentheses. Logical
implications, propositional conjunctions and disjunctions, and remainders
already carry explicit grouping. -/
private partial def proofPrecedence (input : Expr) : Nat :=
  let e := input.consumeMData
  if e.isAppOfArity ``Eq 3 && e.getAppArgs[2]!.isConstOf ``Bool.true then
    proofPrecedence e.getAppArgs[1]!
  else if e.isAppOfArity ``Bool.or 2 then 1
  else if e.isAppOfArity ``Bool.and 2 then 2
  else if e.isAppOfArity ``Iff 2 ||
      ((e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3) && !e.getAppArgs[0]!.isConstOf ``Rat) then 3
  else if e.isAppOfArity ``Bool.not 1 then 4
  else 5

private def proofOperand (minPrecedence : Nat) (e : Expr) (rendered : String) : String :=
  if proofPrecedence e < minPrecedence then "(" ++ rendered ++ ")" else rendered

private partial def proofExpr (scope : ProofScope) (input : Expr) : MetaM String := do
  let e := input.consumeMData
  if let .fvar id := e then
    let some value := scope.lookup id | throwError "unbound proof variable {e}"
    return value
  if let .proj ``Prod k pair := e then
    unless k < 2 do throwError "unsupported product projection {e}"
    return s!"{proofOperand 5 pair (← proofExpr scope pair)}.{k}"
  if let .forallE _ pre post _ := e then
    unless !post.hasLooseBVars && (← isProp pre) && (← isProp post) do
      throwError "unsupported quantified proof expression {e}"
    return s!"({← proofExpr scope pre} ==> {← proofExpr scope post})"
  if (← inferType e).isConstOf ``Rat && (← withTransparency .all (isDefEq e (mkConst ``zeroRat))) then
    return "rat_zero()"
  let some f := e.getAppFn.constName? | throwError "unsupported proof expression {e}"
  let args := e.getAppArgs
  if let some n := e.rawNatLit? then
    return toString n
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Nat then
    let some n := args[1]!.rawNatLit? | throwError "expected natural numeral {e}"
    unless ← isDefEq e (mkNatLit n) do throwError "nonstandard natural numeral {e}"
    return toString n
  if args.isEmpty then
    let some s := constructorSpelling f | throwError "unsupported proof constant {e}"
    return s
  if (f == ``Eq || f == ``Ne) && args.size == 3 then
    if args[0]!.isConstOf ``Rat && f == ``Eq then
      return s!"rat_eq({← proofExpr scope args[1]!}, {← proofExpr scope args[2]!})"
    unless args[0]!.isConstOf ``Nat do
      let _ ← domainFor args[0]!
    if f == ``Eq && args[2]!.isConstOf ``Bool.true then
      return ← proofExpr scope args[1]!
    let a := proofOperand 4 args[1]! (← proofExpr scope args[1]!)
    let b := proofOperand 4 args[2]! (← proofExpr scope args[2]!)
    return s!"{a} {if f == ``Eq then "==" else "!="} {b}"
  if (f == ``Prod.fst || f == ``Prod.snd) && args.size == 3 then
    let operand := proofOperand 5 args[2]! (← proofExpr scope args[2]!)
    return s!"{operand}.{if f == ``Prod.fst then "0" else "1"}"
  if f == ``Bool.not && args.size == 1 then
    let a := proofOperand 4 args[0]! (← proofExpr scope args[0]!)
    return s!"!{a}"
  if (f == ``Bool.and || f == ``Bool.or) && args.size == 2 then
    let precedence := if f == ``Bool.and then 2 else 1
    let a := proofOperand precedence args[0]! (← proofExpr scope args[0]!)
    let b := proofOperand precedence args[1]! (← proofExpr scope args[1]!)
    return s!"{a} {if f == ``Bool.and then "&&" else "||"} {b}"
  if (f == ``And || f == ``Or) && args.size == 2 then
    let precedence := if f == ``And then 2 else 1
    let a := proofOperand precedence args[0]! (← proofExpr scope args[0]!)
    let b := proofOperand precedence args[1]! (← proofExpr scope args[1]!)
    return s!"({a} {if f == ``And then "&&" else "||"} {b})"
  if f == ``Iff && args.size == 2 then
    let a := proofOperand 4 args[0]! (← proofExpr scope args[0]!)
    let b := proofOperand 4 args[1]! (← proofExpr scope args[1]!)
    return s!"{a} == {b}"
  if f == ``LT.lt && args.size == 4 && args[0]!.isConstOf ``Rat then
    let expected ← mkAppM ``LT.lt #[args[2]!, args[3]!]
    unless ← isDefEq e expected do throwError "nonstandard rational comparison {e}"
    return s!"rat_lt({← proofExpr scope args[2]!}, {← proofExpr scope args[3]!})"
  if f == ``CRV.CmpOp.eval && args.size == 6 && args[0]!.isConstOf ``Rat then
    let expected := mkApp3 (mkConst ``evalRatCmp) args[3]! args[4]! args[5]!
    unless ← withTransparency .all (isDefEq e expected) do
      throwError "nonstandard rational comparison operator {e}"
    return s!"{← proofExpr scope args[3]!}.eval_rat_spec({← proofExpr scope args[4]!}, {← proofExpr scope args[5]!})"
  if e.isAppOfArity ``Neg.neg 3 && args[0]!.isConstOf ``Rat then
    let x := args[2]!
    unless ← isDefEq e (← mkAppM ``Neg.neg #[x]) do throwError "nonstandard rational negation {e}"
    return s!"rat_neg({← proofExpr scope x})"
  if e.isAppOfArity ``HMul.hMul 6 && args[0]!.isConstOf ``Rat then
    let x := args[4]!
    let y := args[5]!
    unless ← isDefEq e (← mkAppM ``HMul.hMul #[x, y]) do throwError "nonstandard rational multiplication {e}"
    return s!"rat_mul({← proofExpr scope x}, {← proofExpr scope y})"
  if e.isAppOfArity ``HMod.hMod 6 && args[0]!.isConstOf ``Nat then
    let x := args[4]!
    let y := args[5]!
    unless ← isDefEq e (← mkAppM ``HMod.hMod #[x, y]) do throwError "nonstandard natural remainder {e}"
    return s!"({← proofExpr scope x} % {← proofExpr scope y})"
  let adapted := [(``CRV.Sign3.ofRat,"sign_of_rat_spec",1),
    (``CRV.Sign3.pow,"pow_sign_spec",2),
    (``hormanderSplit,"hormander_interval_split_spec",2),
    (``lraNegInfHolds,"lra_virtual_neg_inf_cmp",1),
    (``lraExactHolds,"lra_virtual_exact_cmp",3),(``lraAfterHolds,"lra_virtual_after_cmp",3)]
  if let some (_, name, arity) := adapted.find? (fun (n,_,_) => n == f) then
    unless args.size == arity do throwError "unexpected proof application {e}"
    let actuals ← args.toList.mapM (proofExpr scope)
    return s!"{name}({String.intercalate ", " actuals})"
  if let some slot := slots.find? (fun slot => slot.source == f) then
    unless args.size == slot.args.length do throwError "unexpected proof application {e}"
    let actuals ← args.toList.mapM (proofExpr scope)
    return s!"{slot.specName}({String.intercalate ", " actuals})"
  throwError "unsupported proof expression {e}"

private def proofSlots : List (String × String × Name) :=
  [("nra_interval_filter", "lemma_not3_sound", ``kleene_neg_sound),
   ("nra_interval_filter", "lemma_and3_sound", ``kleene_and_sound),
   ("nra_interval_filter", "lemma_or3_sound", ``kleene_or_sound),
   ("nra_interval_filter", "lemma_not3_monotone", ``kleene_neg_monotone),
   ("nra_interval_filter", "lemma_and3_monotone", ``kleene_and_monotone),
   ("nra_interval_filter", "lemma_or3_monotone", ``kleene_or_monotone),
   ("nra_rqc", "lemma_mul_sign_comm", ``CRV.Sign3.mul_comm),
   ("nra_rqc", "lemma_mul_sign_assoc", ``CRV.Sign3.mul_assoc),
   ("nra_rqc", "lemma_mul_sign_self_nonzero", ``CRV.Sign3.mul_self_of_ne_zero),
   ("nra_rqc", "lemma_cmp_holds_sign_iff", ``holdsSign_iff_rat),
   ("nra_rqc", "lemma_pow_sign_nonzero", ``CRV.Sign3.pow_ne_zero),
   ("nra_rqc", "lemma_sign_of_rat_neg", ``signOfRatNeg),
   ("nra_rqc", "lemma_sign_of_rat_mul", ``signOfRatMul),
   ("nra_rqc", "lemma_hormander_interval_split_sound", ``hormanderSplit_sound),
   ("lra_rqc_philly", "lemma_lra_virtual_neg_inf_sound", ``lraNegInf_sound),
   ("lra_rqc_philly", "lemma_lra_virtual_exact_sound", ``lraExact_sound),
   ("lra_rqc_philly", "lemma_lra_virtual_after_sound", ``lraAfter_sound)]

private def proofArgs (name : String) (params : List String) : String :=
  let csv := String.intercalate ", " params
  if ["lemma_and3_monotone", "lemma_or3_monotone", "lemma_lra_virtual_exact_sound", "lemma_lra_virtual_after_sound"].contains name then
    "(\n    " ++ csv ++ ",\n)"
  else "(" ++ csv ++ ")"

private partial def proofClauses (goal : Expr) : List Expr :=
  if goal.isAppOfArity ``And 2 then
    proofClauses goal.getAppArgs[0]! ++ proofClauses goal.getAppArgs[1]!
  else [goal]

private def emitProof (moduleName name : String) (source : Name) : MetaM Unit := do
  let info ← getConstInfo source
  unless info.levelParams.isEmpty do
    throwError "unsupported universe parameters in {source}"
  forallTelescope info.type fun xs target => do
    let mut scope : ProofScope := []
    let mut args : List String := []
    let mut pre : List String := []
    for x in xs do
      let typ ← inferType x
      if ← isProp typ then
        pre := pre ++ [← proofExpr scope typ]
      else
        let actual := (← x.fvarId!.getDecl).userName.toString
        let rustType ← if typ.isConstOf ``Rat then pure "(int, int)"
          else if typ.isConstOf ``Nat then pure "nat"
          else (·.rustType) <$> domainFor typ
        if typ.isConstOf ``Rat then
          let wf := if moduleName == "nra_rqc" then s!"{actual}.1 > 0" else s!"rat_wf({actual})"
          pre := pre ++ [wf]
        if scope.any (fun (_, s) => s == actual) then
          throwError "ambiguous proof argument name {actual} in {source}"
        scope := (x.fvarId!, actual) :: scope
        args := args ++ [s!"{actual}: {rustType}"]
    let requires := if pre.isEmpty then "" else
      "\n    requires\n        " ++ String.intercalate ",\n        " pre ++ ","
    let clauses ← (proofClauses target).mapM (proofExpr scope)
    let ensures := "\n    ensures\n        " ++ String.intercalate ",\n        " clauses ++ ","
    let decl := "pub proof fn " ++ name ++ proofArgs name args ++ requires ++ ensures
    LeanVerus.emit moduleName "" name "proof" source.toString decl

/-! ## LRA virtual-point comparisons

Reduce the actual virtual substitution of an arithmetic atom at each comparison
operator. The only supported polynomials in the reduced atom are the two
symbolic input coordinates and the closed constants used by falsum and verum.
`CRV.eval_arithAtomParts` identifies the emitted rational comparison with the
semantics of the resulting atom after interpreting the coordinates. -/

private def lraCoordinate (expr : Expr) (hasCoordinates : Bool) : MetaM String := do
  let e ← withTransparency .all (whnf expr)
  if e.isAppOfArity ``RV.Poly.var 2 && hasCoordinates then
    match e.getAppArgs[1]! with
    | .const ``Bool.false [] => return "t_star"
    | .const ``Bool.true [] => return "t"
    | _ => throwError "unsupported virtual point coordinate {e}"
  throwError "unsupported virtual point polynomial {e}"

private def closedComparison (op : CRV.CmpOp) (a b : ℚ) : Bool := decide (op.eval a b)

private def arithmeticAtom (expr : Expr) (hasCoordinates : Bool) : MetaM String := do
  let body ← withTransparency .all (whnf expr)
  unless body.isAppOfArity ``CRV.CoreFormula.atom 3 do
    throwError "expected virtual point arithmetic atom, found {body}"
  let atom ← withTransparency .all (whnf body.getAppArgs[2]!)
  unless atom.getAppArgs.size == 3 do throwError "unsupported arithmetic atom {atom}"
  let ctor ← match atom.getAppFn.constName? with
    | some ``RV.ArithAtom.eq => pure ``CRV.CmpOp.eq
    | some ``RV.ArithAtom.ne => pure ``CRV.CmpOp.ne
    | some ``RV.ArithAtom.lt => pure ``CRV.CmpOp.lt
    | some ``RV.ArithAtom.le => pure ``CRV.CmpOp.le
    | some ``RV.ArithAtom.gt => pure ``CRV.CmpOp.gt
    | some ``RV.ArithAtom.ge => pure ``CRV.CmpOp.ge
    | _ => throwError "unsupported virtual point arithmetic atom {body}"
  let x ← withTransparency .all (whnf atom.getAppArgs[1]!)
  let y ← withTransparency .all (whnf atom.getAppArgs[2]!)
  if x.isAppOfArity ``RV.Poly.const 2 && y.isAppOfArity ``RV.Poly.const 2 then
    let expr := mkApp3 (mkConst ``closedComparison) (mkConst ctor) x.getAppArgs[1]! y.getAppArgs[1]!
    return ← rustValue expr truth
  let a ← lraCoordinate x hasCoordinates
  let b ← lraCoordinate y hasCoordinates
  match ctor with
  | ``CRV.CmpOp.eq => return s!"rat_eq({a}, {b})"
  | ``CRV.CmpOp.ne => return s!"!rat_eq({a}, {b})"
  | ``CRV.CmpOp.lt => return s!"rat_lt({a}, {b})"
  | ``CRV.CmpOp.le => return s!"rat_le({a}, {b})"
  | ``CRV.CmpOp.gt => return s!"rat_lt({b}, {a})"
  | ``CRV.CmpOp.ge => return s!"rat_le({b}, {a})"
  | _ => throwError "unsupported rational comparison {ctor}"

private def evalLraCmp (source provenance : Name) (name fn : String)
    (hasCoordinates : Bool) : MetaM Unit := do
  checkDomain comparison
  let rows ← comparison.variants.mapM fun (ctor, variant) => do
    let result ← arithmeticAtom (mkApp (mkConst source) (mkConst ctor)) hasCoordinates
    return s!"        {variant} => {result},"
  let specParams := if hasCoordinates then ", t_star: (int, int), t: (int, int)" else ""
  let execParams := if hasCoordinates then ", t_star: &ExactRat, t: &ExactRat" else ""
  let actuals := if hasCoordinates then ", t_star.view_rat(), t.view_rat()" else ""
  let pre := if hasCoordinates then "\n    requires t_star.wf(), t.wf()," else ""
  let spec := s!"pub open spec fn {name}(op: CmpOp{specParams}) -> bool " ++
    "{\n    match op {\n" ++ String.intercalate "\n" rows ++ "\n    }\n}"
  let exec := s!"pub fn {fn}(op: CmpOp{execParams}) -> (result: bool){pre}\n" ++
    s!"    ensures result == {name}(op{actuals}),"
  LeanVerus.emit "lra_rqc_philly" "" name "spec" provenance.toString spec
  LeanVerus.emit "lra_rqc_philly" "" fn "exec" provenance.toString exec

/-! ## Symbolic sign operations -/

private partial def signOfRatBody (scope : ProofScope) (input : Expr) : MetaM String := do
  let e := input.consumeMData
  if let .const n [] := e then
    let some r := sign.variants.lookup n | throwError "expected sign constructor, found {e}"
    return r
  let args := e.getAppArgs
  if e.isAppOfArity ``ite 5 && args[0]!.isConstOf ``CRV.Sign3 then
    let test ← proofExpr scope args[1]!
    let onTrue ← signOfRatBody scope args[3]!
    let onFalse ← signOfRatBody scope args[4]!
    let other := if onFalse.startsWith "if " then onFalse else "{\n        " ++ onFalse ++ "\n    }"
    return "if " ++ test ++ " {\n        " ++ onTrue ++ "\n    } else " ++ other
  throwError "unsupported rational sign body {e}"

private def emitSignOfRat : MetaM Unit := do
  let source := ``CRV.Sign3.ofRat
  let some e := (← getConstInfo source).value? | throwError "missing body for {source}"
  let value ← lambdaTelescope e fun xs body => do
    unless xs.size == 1 && (← inferType xs[0]!).isConstOf ``Rat &&
        (← inferType body).isConstOf ``CRV.Sign3 do
      throwError "unexpected rational sign signature"
    signOfRatBody [(xs[0]!.fvarId!, "r")] body
  let spec := "pub open spec fn sign_of_rat_spec(r: (int, int)) -> Sign3 {\n    " ++ value ++ "\n}"
  let exec := "pub fn from_rat(q: &ExactRat) -> (res: Sign3)\n" ++
    "    requires\n        q.wf(),\n" ++
    "    ensures\n        res == sign_of_rat_spec(q.view_rat()),"
  LeanVerus.emit "nra_rqc" "" "sign_of_rat_spec" "spec" source.toString spec
  LeanVerus.emit "nra_rqc" "Sign3" "from_rat" "exec" source.toString exec

private abbrev PowScope := FVarId × Option FVarId

private partial def powExpr (scope : PowScope) (input : Expr) : MetaM String := do
  let e := input.consumeMData
  if let .fvar n := e then
    unless n == scope.1 do throwError "unknown sign power variable {e}"
    return "s"
  if let .const n [] := e then
    let some r := sign.variants.lookup n | throwError "expected sign constructor, found {e}"
    return r
  let args := e.getAppArgs
  if e.isAppOfArity ``CRV.Sign3.mul 2 then
    return s!"mul_sign_spec({← powExpr scope args[0]!}, {← powExpr scope args[1]!})"
  if e.isAppOfArity ``CRV.Sign3.pow 2 then
    let some k := scope.2 | throwError "recursive power occurrence in the zero case"
    unless args[1]! == .fvar k do throwError "power recurrence does not use predecessor: {e}"
    return s!"pow_sign_spec({← powExpr scope args[0]!}, (n - 1) as nat)"
  throwError "unsupported sign power recurrence {e}"

private def powEquation (eqn : Name) : MetaM (Bool × String) := do
  forallTelescope (← getConstInfo eqn).type fun xs e => do
    unless (xs.size == 1 || xs.size == 2) &&
        (← inferType xs[0]!).isConstOf ``CRV.Sign3 && e.isAppOfArity ``Eq 3 do
      throwError "unexpected sign power equation: {e}"
    let lhs := e.getAppArgs[1]!
    unless lhs.isAppOfArity ``CRV.Sign3.pow 2 && lhs.getAppArgs[0]! == xs[0]! do
      throwError "unexpected sign argument in power equation: {lhs}"
    let exponent := lhs.getAppArgs[1]!
    let zero := xs.size == 1
    let predecessor ← if zero then
      if ← isDefEq exponent (mkNatLit 0) then pure none
      else throwError "unexpected zero branch of sign exponent: {exponent}"
    else
      if (← inferType xs[1]!).isConstOf ``Nat && exponent == mkApp (mkConst ``Nat.succ) xs[1]! then
        pure (some xs[1]!.fvarId!)
      else throwError "unexpected successor branch of sign exponent: {exponent}"
    return (zero, ← powExpr (xs[0]!.fvarId!, predecessor) e.getAppArgs[2]!)

private def emitSignPower : MetaM Unit := do
  let source := ``CRV.Sign3.pow
  let some equations ← getEqnsFor? source | throwError "no sign power equations exported"
  unless equations.size == 2 do throwError "expected two sign power equations"
  let branches ← equations.toList.mapM powEquation
  let some onZero := branches.lookup true | throwError "missing sign power zero case"
  let some onSucc := branches.lookup false | throwError "missing sign power successor case"
  let spec := "pub open spec fn pow_sign_spec(s: Sign3, n: nat) -> Sign3\n" ++
    "    decreases n,\n{\n    if n == 0 {\n        " ++ onZero ++
    "\n    } else {\n        " ++ onSucc ++ "\n    }\n}"
  let exec := "pub fn pow_sign(self, exp: usize) -> (res: Sign3)\n" ++
    "    ensures\n        res == pow_sign_spec(self, exp as nat),"
  LeanVerus.emit "nra_rqc" "" "pow_sign_spec" "spec" source.toString spec
  LeanVerus.emit "nra_rqc" "Sign3" "pow_sign" "exec" source.toString exec

private partial def parityBranch (scope : ProofScope) (e : Expr) : MetaM String := do
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let condition ← proofExpr scope args[1]!
    let yes ← parityBranch scope args[3]!
    let no ← parityBranch scope args[4]!
    return "if " ++ condition ++ " { " ++ yes ++ " } else { " ++ no ++ " }"
  rustValue e sign

private def emitPowerParity : MetaM Unit := do
  let source := ``signPower_parity
  let some model := (← getConstInfo ``signPowerParity).value? | throwError "missing parity model"
  forallTelescope (← getConstInfo source).type fun xs goal => do
    unless xs.size == 2 && goal.isAppOfArity ``Eq 3 &&
        goal.getAppArgs[1]! == mkAppN (mkConst ``CRV.Sign3.pow) xs &&
        goal.getAppArgs[2]! == mkAppN (mkConst ``signPowerParity) xs do
      throwError "unexpected sign parity theorem {goal}"
  let expr ← lambdaTelescope model fun xs goal => do
    unless xs.size == 2 && goal.isAppOfArity ``ite 5 do
      throwError "unexpected sign parity definition {goal}"
    checkDomain sign
    let args := goal.getAppArgs
    let scope := [(xs[1]!.fvarId!, "n")]
    let condition ← proofExpr scope args[1]!
    let base ← parityBranch scope args[3]!
    let arms ← sign.variants.mapM fun (ctor, variant) => do
      let e ← withTransparency .reducible (whnf (args[4]!.replaceFVar xs[0]! (mkConst ctor)))
      let body ← parityBranch scope e
      return s!"                {variant} => {body},"
    return "if " ++ condition ++ " {\n            " ++ base ++
      "\n        } else {\n            match s {\n" ++ String.intercalate "\n" arms ++
      "\n            }\n        }"
  let proof := "pub proof fn lemma_pow_sign_parity(s: Sign3, n: nat)\n" ++
    "    ensures\n        pow_sign_spec(s, n) == (" ++ expr ++ "),\n" ++
    "    decreases n,"
  LeanVerus.emit "nra_rqc" "" "lemma_pow_sign_parity" "proof" source.toString proof

private def emitHormanderSplit : MetaM Unit := do
  checkDomain sign
  let cases ← (allInputs [sign, sign]).mapM fun row => do
    let e := mkAppN (mkConst ``hormanderSplitRaw) ((row.map (mkConst ·.1)).toArray)
    let reduced ← withTransparency .all (whnf e)
    unless reduced.isAppOfArity ``Option.some 2 do
      throwError "unsupported shape in the Lean Cohen–Hörmander split: {reduced}"
    let pair ← withTransparency .all (whnf reduced.getAppArgs[1]!)
    unless pair.isAppOfArity ``Prod.mk 4 do
      throwError "expected Boolean and sign in the Lean split, found {pair}"
    let split ← rustValue pair.getAppArgs[2]! truth
    let headSign ← rustValue pair.getAppArgs[3]! sign
    return s!"        {tuple (row.map Prod.snd)} => ({split}, {headSign}),"
  let spec := "pub open spec fn hormander_interval_split_spec(left: Sign3, right: Sign3) -> (bool, Sign3) {\n" ++
    "    match (left, right) {\n" ++ String.intercalate "\n" cases ++ "\n    }\n}"
  let exec := "pub fn hormander_interval_split(left: Sign3, right: Sign3) -> (res: (bool, Sign3))\n" ++
    "    ensures\n        res == hormander_interval_split_spec(left, right),"
  LeanVerus.emit "nra_rqc" "" "hormander_interval_split_spec" "spec" (``hormanderSplit).toString spec
  LeanVerus.emit "nra_rqc" "" "hormander_interval_split" "exec" (``hormanderSplit).toString exec

/-- Compile-time regression checks on failure paths that can otherwise silently
drop cases or emit arbitrary defaults. -/
private def expectFailure (name diagnostic : String) (action : MetaM Unit) : MetaM Unit := do
  let error ← try
    action
    pure none
  catch err => pure (some (← err.toMessageData.toString))
  match error with
  | none => throwError "finite lowering unexpectedly accepted {name}"
  | some text =>
    unless (text.splitOn diagnostic).length > 1 do
      throwError "finite lowering rejected {name} with the wrong diagnostic: {text}"

private opaque irreducibleResult : CRV.IntervalBool3 := .unknown

private def checkFailurePaths : MetaM Unit := do
  expectFailure "an incomplete constructor map" "incomplete or ambiguous constructor map" do
    checkDomain { intervalTruth with variants := intervalTruth.variants.drop 1 }
  expectFailure "non-injective Rust constructor mappings" "incomplete or ambiguous constructor map" do
    checkDomain { sign with variants := sign.variants.map (fun (n, _) => (n, "Sign3::Zero")) }
  expectFailure "an irreducible output" "unmapped constructor" do
    let _ ← rustValue (mkConst ``irreducibleResult) intervalTruth
  expectFailure "an arithmetic polynomial outside the LRA operand fragment" "unsupported virtual point polynomial" do
    let arg := mkApp3 (mkConst ``RV.Poly.add) (mkConst ``Bool)
      (mkConst ``tStarRef) (mkConst ``tRef)
    let _ ← lraCoordinate arg true

private def checkProofGrouping : MetaM Unit := do
  let boolType := mkConst ``Bool
  withLocalDeclD `left boolType fun left => withLocalDeclD `right boolType fun right => do
    let scope := [(left.fvarId!, "left"), (right.fvarId!, "right")]
    let andExpr := mkApp2 (mkConst ``Bool.and) left right
    let orExpr := mkApp2 (mkConst ``Bool.or) left right
    let isTrue (e : Expr) := mkApp3 (mkConst ``Eq [1]) boolType e (mkConst ``Bool.true)
    let tests :=
      [(mkApp (mkConst ``Bool.not) andExpr, "!(left && right)"),
       (mkApp2 (mkConst ``Bool.and) left orExpr, "left && (left || right)"),
       (mkApp2 (mkConst ``Iff) (isTrue andExpr) (isTrue right), "(left && right) == right")]
    for (term, expected) in tests do
      let code ← proofExpr scope term
      unless code == expected do
        throwError "expected grouped Boolean expression {expected}, found {code}"

private def checkAxioms (decl : Name) : MetaM Unit := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := (← Lean.collectAxioms decl).filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwError "unexpected axioms in {decl}: {unexpected}"

run_meta do
  checkFailurePaths
  checkProofGrouping
  for source in (slots.map (·.source)) ++ (proofSlots.map fun (_, _, n) => n) ++
      [``lraNegInfAtom, ``lraExactAtom, ``lraAfterAtom, ``CRV.eval_arithAtomParts,
       ``CRV.Sign3.ofRat, ``CRV.Sign3.pow, ``hormanderSplit_supported, ``signPower_parity] do
    checkAxioms source
  slots.forM emitSlot
  for (moduleName, name, source) in proofSlots do
    emitProof moduleName name source
  evalLraCmp ``lraNegInfAtom ``CRV.lraVSubstNegInfAtom "lra_virtual_neg_inf_cmp" "eval_neg_inf_cmp" false
  evalLraCmp ``lraExactAtom ``CRV.mkArithAtom "lra_virtual_exact_cmp" "eval_exact_cmp" true
  evalLraCmp ``lraAfterAtom ``CRV.lraVSubstAfterAtom "lra_virtual_after_cmp" "eval_after_cmp" true
  emitSignOfRat
  emitSignPower
  emitPowerParity
  emitHormanderSplit

end LeanVerus.Finite
