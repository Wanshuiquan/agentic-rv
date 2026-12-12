import Lean
import Emit
import NumericLower

/-! Lower the elaborated integer-pair and integer model into Verus contracts.
Rust-specific representation views and borrowing are declared in the interface mapping. -/

namespace LeanVerus.Numeric

open Lean Meta

private def proofDeclarations : List Name := [
  ``lemma_rat_order_total, ``lemma_rat_eq_trans, ``lemma_rat_lt_trans,
  ``lemma_rat_lt_le_trans, ``lemma_rat_le_lt_trans, ``lemma_rat_le_trans,
  ``lemma_rat_mul_congr, ``lemma_rat_add_congr, ``lemma_rat_mid_eq,
  ``lemma_rat_sub_one_lt, ``lemma_rat_lt_add_one, ``lemma_rat_mid_between]

private def declarePair (x : Expr) : MetaM (FVarId × String) := do
  requireType x pairType
  return (x.fvarId!, ← requireVarName (← x.fvarId!.getDecl).userName)

private def pairHeader (scope : Scope) : String :=
  String.intercalate ", " (scope.map fun (_, name) => name ++ ": (int, int)")

private def compileSpec (decl : Name) : MetaM Unit := do
  let name := decl.getString!
  let some value := (← getConstInfo decl).value? | throwError "missing body for {decl}"
  lambdaTelescope value fun params body => do
    let scope ← params.toList.mapM declarePair
    let result ← if ← isProp body then pure "bool" else do
      requireType body pairType
      pure "(int, int)"
    let body ← translate scope body
    let code := s!"pub open spec fn {name}({pairHeader scope}) -> {result} " ++ "{\n    " ++ body.code ++ "\n}"
    LeanVerus.emit "num" "" name "spec" decl.toString code

private def splitConjunction (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then e.getAppArgs else #[e]

private def compileProof (decl : Name) : MetaM Unit := do
  let name := decl.getString!
  forallTelescope (← getConstInfo decl).type fun params body => do
    let mut scope : Scope := []
    let mut requires := #[]
    for x in params do
      let t ← inferType x
      if ← isDefEq t pairType then
        scope := scope ++ [← declarePair x]
      else if ← isProp t then
        requires := requires.push (← translate scope t).code
      else
        throwError "unsupported numeric proof binder: {x} : {t}"
    unless ← isProp body do throwError "expected numeric proof proposition: {body}"
    let ensures ← (splitConjunction body).mapM fun e => do
      -- Verus needs parentheses around a disjunction on the right of <==>.
      if e.isAppOfArity ``Iff 2 then
        let args := e.getAppArgs
        let lhs ← translate scope args[0]!
        let rhs ← translate scope args[1]!
        return lhs.atPrec 31 ++ " <==> " ++ rhs.atPrec 31
      return (← translate scope e).code
    let code := s!"pub proof fn {name}({pairHeader scope})" ++
      contract "requires" requires ++ contract "ensures" ensures
    LeanVerus.emit "num" "ExactRat" name "proof" decl.toString code

private structure RatExec where
  method : String
  source : Name
  integerInput : Option String := none
  exactView : Bool := false

private def ratExecs : List RatExec := [
  ⟨"from_i64", ``rat_of_int, some "i64", true⟩,
  ⟨"from_i128", ``rat_of_int, some "i128", true⟩,
  ⟨"zero", ``rat_zero, none, true⟩, ⟨"one", ``rat_one, none, true⟩,
  ⟨"is_zero", ``rat_is_zero, none, false⟩, ⟨"is_positive", ``rat_is_positive, none, false⟩,
  ⟨"neg", ``rat_neg, none, false⟩, ⟨"add", ``rat_add, none, false⟩,
  ⟨"sub", ``rat_sub, none, false⟩, ⟨"mul", ``rat_mul, none, false⟩,
  ⟨"midpoint", ``rat_mid, none, false⟩,
  ⟨"lt_rat", ``rat_lt, none, false⟩, ⟨"le_rat", ``rat_le, none, false⟩,
  ⟨"eq_rat", ``rat_eq, none, false⟩]

private def compileRatExec (slot : RatExec) : MetaM Unit := do
  let info ← getConstInfo slot.source
  let some val := info.value? | throwError "expected numeric definition: {slot.source}"
  lambdaTelescope val fun params body => do
    let bodyProp ← isProp body
    if !bodyProp then requireType body pairType
    let mut scope : Scope := []
    let mut paramsRust := #[]
    let mut requires := #[]
    for x in params, i in [:params.size] do
      let t ← inferType x
      if ← isDefEq t pairType then
        let name := if i == 0 then "self" else "rhs"
        unless i < 2 && slot.integerInput.isNone do throwError "unsupported rational interface for {slot.source}"
        scope := scope ++ [(x.fvarId!, name ++ ".view_rat()")]
        paramsRust := paramsRust.push (if i == 0 then "&self" else "rhs: &Self")
        requires := requires.push (name ++ ".wf()")
      else if ← isDefEq t (mkConst ``Int) then
        let some width := slot.integerInput | throwError "integer parameter requires a Rust type"
        unless params.size == 1 do throwError "unsupported integer input for {slot.source}"
        let name ← requireVarName (← x.fvarId!.getDecl).userName
        scope := scope ++ [(x.fvarId!, name ++ " as int")]
        paramsRust := paramsRust.push (name ++ ": " ++ width)
      else
        throwError "unsupported rational API argument {t} for {slot.source}"
    let expr ← if specDeclarations.contains slot.source then
      pure (slot.source.getString! ++ "(" ++ String.intercalate ", " (scope.map Prod.snd) ++ ")")
    else
      pure (← translate scope body).code
    let result := if bodyProp then "b: bool" else "res: Self"
    let header := "pub fn " ++ slot.method ++ "(" ++ String.intercalate ", " paramsRust.toList ++ ") -> (" ++ result ++ ")"
    let ensures ← if bodyProp then pure #["b == " ++ expr] else do
      let mut conditions := #["res.wf()"]
      if slot.exactView then
        let exact ← if body.isAppOfArity ``Prod.mk 4 then do
          -- Integer suffixes constrain the tuple component types for structural
          -- equality. The value-equality predicate supplies its own types.
          let args := body.getAppArgs
          let formatPart := fun x => do
            let part ← translate scope x
            return part.code ++ if x.isAppOfArity ``OfNat.ofNat 3 then "int" else ""
          pure ("(" ++ (← formatPart args[2]!) ++ ", " ++ (← formatPart args[3]!) ++ ")")
        else pure expr
        conditions := conditions.push ("res.view_rat() == " ++
          if slot.source == ``rat_zero then expr else exact)
      pure (conditions.push ("rat_eq(res.view_rat(), " ++ expr ++ ")"))
    let code := header ++ contract "requires" requires ++ contract "ensures" ensures
    LeanVerus.emit "num" "ExactRat" slot.method "exec" slot.source.toString code

private structure IntExec where
  method : String
  source : Name
  scalarType : Option String := none

private def intExecs : List IntExec := [
  ⟨"zero", ``int_zero, none⟩, ⟨"one", ``int_one, none⟩,
  ⟨"from_i64", ``int_of_int, some "i64"⟩, ⟨"from_i128", ``int_of_int, some "i128"⟩,
  ⟨"from_usize", ``int_of_int, some "usize"⟩,
  ⟨"is_zero", ``int_is_zero, none⟩, ⟨"is_positive", ``int_is_positive, none⟩,
  ⟨"is_negative", ``int_is_negative, none⟩, ⟨"neg", ``int_neg, none⟩,
  ⟨"abs_int", ``int_abs, none⟩, ⟨"add", ``int_add, none⟩,
  ⟨"sub", ``int_sub, none⟩, ⟨"mul", ``int_mul, none⟩,
  ⟨"lt_int", ``int_lt, none⟩, ⟨"le_int", ``int_le, none⟩, ⟨"eq_int", ``int_eq, none⟩]

private def compileIntExec (slot : IntExec) : MetaM Unit := do
  let some val := (← getConstInfo slot.source).value? | throwError "expected numeric definition: {slot.source}"
  lambdaTelescope val fun params body => do
    let bodyProp ← isProp body
    if !bodyProp then requireType body (mkConst ``Int)
    let mut scope : Scope := []
    let mut paramsRust := #[]
    for x in params, i in [:params.size] do
      requireType x (mkConst ``Int)
      if let some ty := slot.scalarType then
        unless params.size == 1 do throwError "unsupported scalar interface for {slot.source}"
        let name ← requireVarName (← x.fvarId!.getDecl).userName
        scope := scope ++ [(x.fvarId!, name ++ " as int")]
        paramsRust := paramsRust.push (name ++ ": " ++ ty)
      else
        unless i < 2 do throwError "unsupported integer interface for {slot.source}"
        let name := if i == 0 then "self" else "rhs"
        scope := scope ++ [(x.fvarId!, name ++ ".view_int()")]
        paramsRust := paramsRust.push (if i == 0 then "&self" else "rhs: &Self")
    let expr ← translate scope body
    let result := if bodyProp then "b: bool" else "res: Self"
    let header := "pub fn " ++ slot.method ++ "(" ++ String.intercalate ", " paramsRust.toList ++ ") -> (" ++ result ++ ")"
    let post := if bodyProp then "b <==> (" ++ expr.code ++ ")" else "res.view_int() == " ++ expr.code
    LeanVerus.emit "int_num" "ExactInt" slot.method "exec" slot.source.toString (header ++ contract "ensures" #[post])

private def compileCheckedDiv : MetaM Unit := do
  let divExists ← withBody ``rat_div_exists ["rhs.view_rat()"] translate
  let divOk ← withBody ``rat_div_ok ["self.view_rat()", "rhs.view_rat()", "q.view_rat()"] translate
  let code := "pub fn div_checked(&self, rhs: &Self) -> (res: Option<Self>)" ++
    contract "requires" #["self.wf()", "rhs.wf()"] ++ contract "ensures" #[
      "res.is_some() <==> " ++ divExists.code,
      "match res {\n            Some(q) => q.wf() && " ++ divOk.code ++ ",\n            None => true,\n        }"]
  LeanVerus.emit "num" "ExactRat" "div_checked" "exec" (``rat_div_ok_iff).toString code

private partial def splitRightConjunction (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then
    let args := e.getAppArgs
    #[args[0]!] ++ splitRightConjunction args[1]!
  else #[e]

private def compileEuclideanDiv : MetaM Unit := do
  let wf ← withBody ``int_euclid_wf ["d.view_int()"] translate
  let post ← withBody ``int_euclid_ok
      ["self.view_int()", "d.view_int()", "res.0.view_int()", "res.1.view_int()"] fun scope body =>
    (splitRightConjunction body).mapM fun e => do return (← translate scope e).code
  let code := "pub fn div_rem_euclid_pos(&self, d: &Self) -> (res: (Self, Self))" ++
    contract "requires" #[wf.code] ++ contract "ensures" post
  LeanVerus.emit "int_num" "ExactInt" "div_rem_euclid_pos" "exec" (``int_euclid_ok_iff).toString code

private def compileRatNew : MetaM Unit := do
  let requires ← withBody ``rat_new_nonzero ["den"] translate
  let positive ← withBody ``rat_new_positive ["den"] translate
  let negative ← withBody ``rat_new_negative ["den"] translate
  let args := ["num as int", "den as int", "res.view_rat()"]
  let posOk ← withBody ``rat_new_pos_ok args translate
  let negOk ← withBody ``rat_new_neg_ok args translate
  let code := "pub fn new(num: i128, den: i128) -> (res: Self)" ++
    contract "requires" #[requires.code] ++ contract "ensures" #[
      "res.wf()", positive.code ++ " ==> " ++ posOk.code, negative.code ++ " ==> " ++ negOk.code]
  LeanVerus.emit "num" "ExactRat" "new" "exec" (``rat_new_pos_iff).toString code

private def compileIntToUsize : MetaM Unit := do
  let accept ← withBody ``int_usize_accept ["self.view_int()", "u as int"] translate
  let reject ← withBody ``int_usize_reject ["self.view_int()", "usize::MAX as int"] translate
  let code := "pub fn try_to_usize(&self) -> (res: Option<usize>)" ++ contract "ensures" #[
    "match res {\n            Some(u) => " ++ accept.code ++ ",\n            None => " ++ reject.code ++ ",\n        }"]
  LeanVerus.emit "int_num" "ExactInt" "try_to_usize" "exec" (``int_usize_reject_iff).toString code

private def customAdd : Int := @HAdd.hAdd Int Int Int ⟨fun _ _ => 0⟩ 1 2

run_meta do
  let some body := (← getConstInfo ``customAdd).value? | failure
  let rejected ← try
    let _ ← translate [] body
    pure false
  catch err =>
    unless (← err.toMessageData.toString).startsWith "nonstandard operation" do throw err
    pure true
  unless rejected do throwError "numeric translator accepted a nonstandard addition instance"

run_meta do
  let declarations := proofDeclarations ++ [
    ``wf_ofRat, ``value_ofRat, ``rat_eq_iff, ``rat_lt_iff, ``rat_le_iff,
    ``wf_add, ``wf_sub, ``wf_mul, ``wf_neg, ``wf_mid, ``wf_zero,
    ``value_add, ``value_sub, ``value_mul, ``value_neg, ``value_mid, ``value_zero,
    ``value_one, ``value_of_int, ``int_abs_eq_natAbs, ``rat_div_exists_iff, ``rat_div_ok_iff,
    ``int_euclid_ok_iff, ``rat_new_pos_iff, ``rat_new_neg_iff, ``int_usize_reject_iff]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"

run_meta do
  specDeclarations.forM compileSpec
  proofDeclarations.forM compileProof
  ratExecs.forM compileRatExec
  intExecs.forM compileIntExec
  compileCheckedDiv
  compileEuclideanDiv
  compileRatNew
  compileIntToUsize

end LeanVerus.Numeric
