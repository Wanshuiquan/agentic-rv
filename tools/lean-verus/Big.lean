import Emit
import NumericLower

/-! Numeric views for concrete signed little-endian 32-bit limbs. The Lean
model starts from the digits delivered by the backend and says nothing about
the correctness of the backend's arithmetic or conversion implementation. -/

namespace LeanVerus.Big

open Lean Meta
open LeanVerus.Numeric

def limbMagnitude : List UInt32 → Nat
  | [] => 0
  | x :: xs => x.toNat + 4294967296 * limbMagnitude xs

def signedLimbValue (negative : Bool) (limbs : List UInt32) : Int :=
  if negative then -(limbMagnitude limbs : Int) else (limbMagnitude limbs : Int)

structure SignedLimbs where
  negative : Bool
  digits : List UInt32

def SignedLimbs.value (b : SignedLimbs) : Int :=
  signedLimbValue b.negative b.digits

def SignedLimbs.isZero (b : SignedLimbs) : Prop := b.value = 0
def SignedLimbs.isPositive (b : SignedLimbs) : Prop := b.value > 0
def SignedLimbs.isNegative (b : SignedLimbs) : Prop := b.value < 0

def SignedLimbs.fromDigitsSpec (negative : Bool) (source : List UInt32) (out : SignedLimbs) : Prop :=
  out.value = signedLimbValue negative source

/-- The native payload can be shared on clone. The contract still preserves
the complete representation, even for an unreduced or invalid rational. -/
def cloneRep {α : Type} (x : α) : α := x

theorem cloneRep_view {α β : Type} (f : α → β) (x : α) :
    cloneRep x = x ∧ f (cloneRep x) = f x := ⟨rfl, rfl⟩

def fromInt (v result : Int) : Prop := result = v

def outsideBounds (v lo hi : Int) : Prop := v < lo ∨ v > hi

theorem outsideBounds_iff (v lo hi : Int) :
    outsideBounds v lo hi ↔ ¬ (lo ≤ v ∧ v ≤ hi) := by
  unfold outsideBounds
  omega

def integerOrder (a b : Int) : Ordering → Prop
  | .lt => a < b
  | .eq => a = b
  | .gt => a > b

def productOrder (a b c d : Int) : Ordering → Prop
  | .lt => a * b < c * d
  | .eq => a * b = c * d
  | .gt => a * b > c * d

/-- Order cross-products with positive denominators by inspecting the same
integer relations as the rational predicates in NumericModel. -/
theorem productOrder_rat (a b : Pair) :
    (productOrder a.1 b.2 b.1 a.2 .lt ↔ rat_lt a b) ∧
    (productOrder a.1 b.2 b.1 a.2 .eq ↔ rat_eq a b) ∧
    (productOrder a.1 b.2 b.1 a.2 .gt ↔ ¬rat_le a b) := by
  simp [productOrder, rat_lt, rat_eq, rat_le]

structure BigIntRep where
  magnitude : SignedLimbs

def BigIntRep.valueSpec (b : BigIntRep) : Int := b.magnitude.value
def bigIntView (b : BigIntRep) : Int := b.valueSpec

structure BigRatRep where
  numerator : SignedLimbs
  denominator : SignedLimbs

def BigRatRep.valueSpec (b : BigRatRep) : Pair :=
  (b.numerator.value, b.denominator.value)

def bigRatView (b : BigRatRep) : Pair := b.valueSpec

def denominatorPositive (b : BigRatRep) : Prop := b.valueSpec.2 > 0

theorem magnitude_pos_of_last (limbs : List UInt32) (positive : (limbs.getLastD 0).toNat > 0) :
    limbMagnitude limbs > 0 := by
  induction limbs with
  | nil => simp at positive
  | cons x xs ih =>
    cases xs with
    | nil => simpa [limbMagnitude] using positive
    | cons y ys =>
      have h := ih (by simpa using positive)
      simp only [limbMagnitude] at h ⊢
      omega

theorem magnitude_drop_last_zero (limbs : List UInt32)
    (lastZero : (limbs.getLastD 0).toNat = 0) : limbMagnitude limbs.dropLast = limbMagnitude limbs := by
  induction limbs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simpa [limbMagnitude] using lastZero.symm
    | cons y ys =>
      have h := ih (by simpa using lastZero)
      change limbMagnitude (x :: (y :: ys).dropLast) = limbMagnitude (x :: y :: ys)
      simp only [limbMagnitude]
      simpa only [limbMagnitude] using congrArg (fun n => x.toNat + 4294967296 * n) h

theorem signed_value_zero_of_normalized (negative : Bool) (limbs : List UInt32)
    (normalized : limbs = [] ∨ (limbs.getLastD 0).toNat > 0) :
    signedLimbValue negative limbs = 0 ↔ limbs = [] := by
  constructor
  · intro h
    rcases normalized with hnil | hpos
    · exact hnil
    · have hmag := magnitude_pos_of_last limbs hpos
      cases negative <;> simp [signedLimbValue] at h <;> omega
  · rintro rfl
    simp [signedLimbValue, limbMagnitude]

theorem signed_value_positive_of_normalized (negative : Bool) (limbs : List UInt32)
    (normalized : limbs = [] ∨ (limbs.getLastD 0).toNat > 0) :
    signedLimbValue negative limbs > 0 ↔ negative = false ∧ limbs ≠ [] := by
  have hn := signed_value_zero_of_normalized negative limbs normalized
  cases negative <;> simp [signedLimbValue] at hn ⊢
  rw [← hn]
  omega

theorem signed_value_negative_of_normalized (negative : Bool) (limbs : List UInt32)
    (normalized : limbs = [] ∨ (limbs.getLastD 0).toNat > 0) :
    signedLimbValue negative limbs < 0 ↔ negative = true ∧ limbs ≠ [] := by
  have hn := signed_value_zero_of_normalized negative limbs normalized
  cases negative <;> simp [signedLimbValue] at hn ⊢
  rw [← hn]
  omega

private def fieldTerm (scope : Scope) (e : Expr) : MetaM String := do
  let .fvar id := e.consumeMData | throwError "expected a limb/model variable: {e}"
  let some f := scope.lookup id | throwError "unbound limb/model variable: {e}"
  return f

private partial def renderMagnitude (scope : Scope) (raw : Expr) : MetaM Numeric.Term := do
  let e := raw.consumeMData
  let args := e.getAppArgs
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Nat then
    let some n := args[1]!.rawNatLit? | throwError "expected literal limb radix: {e}"
    unless ← isDefEq e (mkNatLit n) do throwError "unexpected natural literal: {e}"
    return ⟨toString n ++ if n == 0 then "" else "nat", 100⟩
  if e.isAppOfArity ``UInt32.toNat 1 then
    return ⟨(← fieldTerm scope args[0]!) ++ " as nat", 75⟩
  if e.isAppOfArity ``limbMagnitude 1 then
    return ⟨"limb_magnitude(" ++ (← fieldTerm scope args[0]!) ++ ")", 100⟩
  let operator := if e.isAppOfArity ``HAdd.hAdd 6 then some (``HAdd.hAdd, "+", 60)
    else if e.isAppOfArity ``HMul.hMul 6 then some (``HMul.hMul, "*", 70)
    else none
  let some (fn, op, pri) := operator | throwError "unsupported limb expression: {e}"
  let a := args[4]!
  let b := args[5]!
  for t in #[a, b, e] do requireType t (mkConst ``Nat)
  unless ← isDefEq e (← mkAppM fn #[a, b]) do throwError "unexpected natural operation: {e}"
  return Numeric.Term.binary op pri (← renderMagnitude scope a) (← renderMagnitude scope b)

private def emitMagnitude : MetaM Unit := do
  let decl := ``limbMagnitude
  let some eqs ← getEqnsFor? decl | failure
  let rows ← eqs.toList.mapM fun eq => do
    forallTelescope (← getConstInfo eq).type fun xs body => do
      unless body.isAppOfArity ``Eq 3 do throwError "expected a limb equation: {body}"
      let args := body.getAppArgs
      let call := args[1]!
      unless call.isAppOfArity decl 1 do throwError "expected a limb magnitude application: {call}"
      let p := call.getAppArgs[0]!
      if p.isAppOfArity ``List.nil 1 && xs.isEmpty then
        return (false, (← renderMagnitude [] args[2]!).code)
      unless p.isAppOfArity ``List.cons 3 && p.getAppArgs.extract 1 3 == xs do
        throwError "expected head and tail of the limb sequence"
      let scope := [(xs[0]!.fvarId!, "limbs[0]"), (xs[1]!.fvarId!, "limbs.drop_first()")]
      return (true, (← renderMagnitude scope args[2]!).code)
  let some base := rows.lookup false | failure
  let some step := rows.lookup true | failure
  unless rows.length == 2 do throwError "incomplete limb equations"
  LeanVerus.emit "int_num" "" "limb_magnitude" "spec" decl.toString
    ("pub open spec fn limb_magnitude(limbs: Seq<u32>) -> nat\n    decreases limbs.len(),\n{\n" ++
      "    if limbs.len() == 0 {\n        " ++ base ++ "\n    } else {\n        " ++ step ++ "\n    }\n}")

private partial def renderSigned (scope : Scope) (e : Expr) : MetaM String := do
  let args := e.getAppArgs
  if e.isAppOfArity ``ite 5 then
    return "if " ++ (← renderSigned scope args[1]!) ++ " { " ++ (← renderSigned scope args[3]!) ++
      " } else { " ++ (← renderSigned scope args[4]!) ++ " }"
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
    return ← fieldTerm scope args[1]!
  if e.isAppOfArity ``Nat.cast 3 && args[0]!.isConstOf ``Int &&
      args[2]!.isAppOfArity ``limbMagnitude 1 then
    let canonical := mkApp3 (mkConst ``Nat.cast [.zero]) (mkConst ``Int)
      (mkConst ``instNatCastInt) args[2]!
    unless ← isDefEq e canonical do throwError "unexpected integer representation cast {e}"
    return (← renderMagnitude scope args[2]!).code ++ " as int"
  if e.isAppOfArity ``Neg.neg 3 then
    requireType e (mkConst ``Int)
    unless ← isDefEq e (← mkAppM ``Neg.neg #[args[2]!]) do throwError "unexpected integer negation: {e}"
    return "-(" ++ (← renderSigned scope args[2]!) ++ ")"
  throwError "unsupported signed limb expression: {e}"

private def emitSigned : MetaM Unit := do
  let decl := ``signedLimbValue
  let code ← withBody decl ["negative", "limbs"] renderSigned
  LeanVerus.emit "int_num" "" "signed_limb_value" "spec" decl.toString
    ("pub open spec fn signed_limb_value(negative: bool, limbs: Seq<u32>) -> int {\n    " ++ code ++ "\n}")

private partial def renderFieldValue (scope : Scope) (e : Expr) : MetaM String := do
  let args := e.getAppArgs
  if e.isFVar then return ← fieldTerm scope e
  if e.isAppOfArity ``BigIntRep.valueSpec 1 || e.isAppOfArity ``BigRatRep.valueSpec 1 then
    return (← renderFieldValue scope args[0]!) ++ ".value_spec()"
  if e.isAppOfArity ``SignedLimbs.negative 1 then
    return (← renderFieldValue scope args[0]!) ++ ".negative"
  if e.isAppOfArity ``SignedLimbs.digits 1 then
    return (← renderFieldValue scope args[0]!) ++ ".digits@"
  if e.isAppOfArity ``signedLimbValue 2 then
    return "signed_limb_value(" ++ (← renderFieldValue scope args[0]!) ++ ", " ++
      (← renderFieldValue scope args[1]!) ++ ")"
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Int then
    return (← translate scope e).code
  if e.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Int then
    return (← renderFieldValue scope args[1]!) ++ " == " ++ (← renderFieldValue scope args[2]!)
  if e.isAppOfArity ``LT.lt 4 && args[0]!.isConstOf ``Int then
    unless ← isDefEq e (← mkAppM ``LT.lt (args.extract 2 4)) do throwError "unexpected limb order: {e}"
    return (← renderFieldValue scope args[2]!) ++ " < " ++ (← renderFieldValue scope args[3]!)
  if e.isAppOfArity ``SignedLimbs.value 1 then
    return (← renderFieldValue scope args[0]!) ++ ".value()"
  if e.isAppOfArity ``BigIntRep.magnitude 1 then
    return (← renderFieldValue scope args[0]!) ++ ".inner.magnitude"
  if e.isAppOfArity ``BigRatRep.numerator 1 then
    return (← renderFieldValue scope args[0]!) ++ ".inner.numerator"
  if e.isAppOfArity ``BigRatRep.denominator 1 then
    return (← renderFieldValue scope args[0]!) ++ ".inner.denominator"
  if e.isAppOfArity ``Prod.snd 3 then
    return (← renderFieldValue scope args[2]!) ++ ".1"
  if e.isAppOfArity ``Prod.mk 4 then
    return "(" ++ (← renderFieldValue scope args[2]!) ++ ", " ++ (← renderFieldValue scope args[3]!) ++ ")"
  if e.isAppOfArity ``GT.gt 4 && args[0]!.isConstOf ``Int then
    unless ← isDefEq e (← mkAppM ``GT.gt (args.extract 2 4)) do throwError "unexpected denominator operator: {e}"
    return (← renderFieldValue scope args[2]!) ++ " > " ++ (← translate scope args[3]!).code
  throwError "unsupported signed view projection: {e}"

private def emitSignedStructure : MetaM Unit := do
  let valueCode ← withBody ``SignedLimbs.value ["self"] renderFieldValue
  LeanVerus.emit "int_num" "SignedLimbs" "value" "spec" (``SignedLimbs.value).toString
    ("pub(crate) closed spec fn value(&self) -> int {\n    " ++ valueCode ++ "\n}")
  let fromDigits ← withBody ``SignedLimbs.fromDigitsSpec ["negative", "original@", "res"] renderFieldValue
  LeanVerus.emit "int_num" "SignedLimbs" "from_digits" "exec" (``SignedLimbs.fromDigitsSpec).toString
    ("pub(crate) fn from_digits(negative: bool, original: Vec<u32>) -> (res: Self)" ++
      contract "ensures" #[fromDigits])
  for (name, source) in [("is_zero", ``SignedLimbs.isZero), ("is_positive", ``SignedLimbs.isPositive),
      ("is_negative", ``SignedLimbs.isNegative)] do
    let term ← withBody source ["self"] renderFieldValue
    LeanVerus.emit "int_num" "SignedLimbs" name "exec" source.toString
      ("pub(crate) fn " ++ name ++ "(&self) -> (b: bool)" ++ contract "ensures" #["b <==> (" ++ term ++ ")"])

private def emitArithmetic : MetaM Unit := do
  let some val := (← getConstInfo ``cloneRep).value? | failure
  lambdaTelescope val fun params body => do
    unless params.size == 2 && body == params[1]! do
      throwError "clone must preserve the complete representation"
  for (mod, owner, name, extra) in [
      ("int_num", "ExactInt", "clone_int", #["res.view_int() == self.view_int()"]),
      ("num", "ExactRat", "clone_rat", #[])] do
    LeanVerus.emit mod owner name "exec" (``cloneRep_view).toString
      ("pub fn " ++ name ++ "(&self) -> (res: Self)" ++
        contract "ensures" (#["res == *self"] ++ extra))
  for (mod, name, ty) in [("trace", "clone_snapshot", "Snapshot"),
      ("lia_compiler", "clone_int_snapshot", "IntSnapshot")] do
    LeanVerus.emit mod "" name "exec" (``cloneRep_view).toString
      ("fn " ++ name ++ "(s: &" ++ ty ++ ") -> (res: " ++ ty ++ ")" ++
        contract "ensures" #["res == *s"])
  let fromTerm ← withBody ``fromInt ["v as int", "s.value()"] translate
  LeanVerus.emit "int_num" "SignedLimbs" "from_i128" "exec" (``fromInt).toString
    ("pub(crate) fn from_i128(v: i128) -> (s: Self)" ++ contract "ensures" #[fromTerm.code])
  for (owner, name, ty, input, output) in [
      ("SignedLimbs", "to_exact_int", "ExactInt", "self.value()", "res.view_int()"),
      ("ExactInt", "to_signed_limbs", "SignedLimbs", "self.view_int()", "res.value()")] do
    let eq ← withBody ``fromInt [input, output] translate
    LeanVerus.emit "int_num" owner name "exec" (``fromInt).toString
      ("pub(crate) fn " ++ name ++ "(&self) -> (res: " ++ ty ++ ")" ++ contract "ensures" #[eq.code])
  let accept ← withBody ``fromInt ["self.value()", "v as int"] translate
  let reject ← withBody ``outsideBounds ["self.value()", "i128::MIN as int", "i128::MAX as int"] translate
  LeanVerus.emit "int_num" "SignedLimbs" "try_to_i128" "exec" (``outsideBounds_iff).toString
    ("pub(crate) fn try_to_i128(&self) -> (res: Option<i128>)" ++ contract "ensures" #[
      "match res {\n            Some(v) => " ++ accept.code ++ ",\n            None => " ++ reject.code ++ ",\n        }"])
  let order ← orderingContract ``integerOrder (mkConst ``Int) ["self.view_int()", "rhs.view_int()"] translate
  LeanVerus.emit "int_num" "ExactInt" "compare_verified" "exec" (``integerOrder).toString
    ("pub(crate) fn compare_verified(&self, rhs: &Self) -> (o: Ordering)" ++ order)
  let vars := ["a", "b", "c", "d"]
  let post ← orderingContract ``productOrder (mkConst ``Int) (vars.map (· ++ ".value()")) translate
  let args := String.intercalate ", " (vars.map (· ++ ": &SignedLimbs"))
  LeanVerus.emit "int_num" "" "compare_products" "exec" (``productOrder).toString
    ("pub(crate) fn compare_products(" ++ args ++ ") -> (o: Ordering)" ++ post)

private def emitViews : MetaM Unit := do
  let intView ← withBody ``bigIntView ["b"] renderFieldValue
  LeanVerus.emit "int_num" "" "big_int_view" "spec" (``bigIntView).toString
    ("pub open spec fn big_int_view(b: BigIntVal) -> int {\n    " ++ intView ++ "\n}")
  let intLit ← withBody ``BigIntRep.valueSpec ["self"] renderFieldValue
  LeanVerus.emit "int_num" "BigIntVal" "value_spec" "spec" (``BigIntRep.valueSpec).toString
    ("pub closed spec fn value_spec(&self) -> int {\n    " ++ intLit ++ "\n}")
  let ratView ← withBody ``bigRatView ["b"] renderFieldValue
  LeanVerus.emit "num" "" "big_rat_view" "spec" (``bigRatView).toString
    ("pub open spec fn big_rat_view(b: BigRat) -> (int, int) {\n    " ++ ratView ++ "\n}")
  let ratLit ← withBody ``BigRatRep.valueSpec ["self"] renderFieldValue
  LeanVerus.emit "num" "BigRat" "value_spec" "spec" (``BigRatRep.valueSpec).toString
    ("pub closed spec fn value_spec(&self) -> (int, int) {\n    " ++ ratLit ++ "\n}")
  let den ← withBody ``denominatorPositive ["self"] renderFieldValue
  LeanVerus.emit "num" "BigRat" "den_is_positive" "exec" (``denominatorPositive).toString
    ("pub fn den_is_positive(&self) -> (b: bool)" ++ contract "ensures" #["b <==> (" ++ den ++ ")"])

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``cloneRep_view, ``productOrder_rat, ``magnitude_pos_of_last, ``magnitude_drop_last_zero, ``signed_value_zero_of_normalized,
      ``signed_value_positive_of_normalized, ``signed_value_negative_of_normalized] do
    let assumps := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless assumps.isEmpty do throwError "unexpected axioms in {decl}: {assumps}"
  emitMagnitude
  emitSigned
  emitSignedStructure
  emitArithmetic
  emitViews

end LeanVerus.Big
