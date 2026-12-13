import Emit
import TraceMembershipModel

/-! Inspect the actual storage (including empty or duplicate relations).
The active domain is the union over all cells. Ordinary lookup takes the
first matching relation. A malformed cell never denotes a real value. -/
namespace LeanVerus.Snapshot

open Lean Meta LeanVerus.Numeric

abbrev Rows := List (List Pair)
structure Store where
  relations : List (List Char × Rows)

def wellFormed (s : Store) : Prop :=
  ∀ i : Fin s.relations.length,
  ∀ j : Fin (s.relations.get i).2.length,
  ∀ k : Fin ((s.relations.get i).2.get j).length,
    rat_wf (((s.relations.get i).2.get j).get k)

def containsRat (s : Store) (val : Pair) : Prop :=
  rat_wf val ∧
  ∃ i : Fin s.relations.length,
  ∃ j : Fin (s.relations.get i).2.length,
  ∃ k : Fin ((s.relations.get i).2.get j).length,
    rat_wf (((s.relations.get i).2.get j).get k) ∧
    rat_eq (((s.relations.get i).2.get j).get k) val

noncomputable def asReal (q : Pair) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

def containsReal (s : Store) (val : ℝ) : Prop :=
  ∃ q, containsRat s q ∧ asReal q = val

def matchesRow (row : List Pair) (args : List ℝ) : Prop :=
  row.length = args.length ∧ ∀ k : Fin row.length,
    rat_wf (row.get k) ∧ asReal (row.get k) = args[k.val]?.getD 0

def firstNamed (s : Store) (rel : List Char) (i : Fin s.relations.length) : Prop :=
  (s.relations.get i).1 = rel ∧
    ∀ h : Fin s.relations.length, h.val < i.val → (s.relations.get h).1 ≠ rel

def holds (s : Store) (rel : List Char) (args : List ℝ) : Prop :=
  ∃ i : Fin s.relations.length, ∃ j : Fin (s.relations.get i).2.length,
    firstNamed s rel i ∧ matchesRow ((s.relations.get i).2.get j) args

theorem asReal_value (q : Pair) : asReal q = (value q : ℝ) := by
  simp [asReal, value]

theorem containsReal_iff (s : Store) (x : ℝ) :
    containsReal s x ↔ ∃ i : Fin s.relations.length,
      ∃ j : Fin (s.relations.get i).2.length,
      ∃ k : Fin ((s.relations.get i).2.get j).length,
        rat_wf (((s.relations.get i).2.get j).get k) ∧
        asReal (((s.relations.get i).2.get j).get k) = x := by
  constructor
  · rintro ⟨q, ⟨hq, i, j, k, hk, e⟩, rfl⟩
    exact ⟨i, j, k, hk, by rw [asReal_value, asReal_value, (rat_eq_iff hk hq).mp e]⟩
  · rintro ⟨i, j, k, hk, e⟩
    exact ⟨_, ⟨hk, i, j, k, hk, (rat_eq_iff hk hk).mpr rfl⟩, e⟩

theorem firstNamed_unique {s : Store} {rel : List Char} {i j : Fin s.relations.length}
    (hi : firstNamed s rel i) (hj : firstNamed s rel j) : i = j := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (hj.2 i h hi.1)
  · exact Fin.ext h
  · exact False.elim (hi.2 j h hj.1)

theorem matchesRow_iff (row : List Pair) (args : List ℝ) :
    matchesRow row args ↔ (∀ k : Fin row.length, rat_wf (row.get k)) ∧ row.map asReal = args := by
  constructor
  · rintro ⟨hl, hm⟩
    refine ⟨fun k => (hm k).1, List.ext_getElem (by simp [hl]) ?_⟩
    intro k hk hk'
    have h := (hm ⟨k, by simpa using hk⟩).2
    simpa [List.get_eq_getElem, List.getElem?_eq_getElem hk'] using h
  · rintro ⟨hw, rfl⟩
    refine ⟨by simp, fun k => ⟨hw k, ?_⟩⟩
    simp [List.get_eq_getElem]

private abbrev Env := List (FVarId × String)

private def named (env : Env) (x : Expr) : MetaM String := do
  let some name := env.lookup x.fvarId! | throwError "unbound snapshot variable {x}"
  return name

private def realValue (q : String) : String :=
  "(" ++ q ++ ".0 as real) / (" ++ q ++ ".1 as real)"

/-- A Fin index lowers to an int with an explicit range guard. Tuples, rows,
and scalar cells are reached through their actual Vec views. -/
private partial def lower (env : Env) (raw : Expr) : MetaM String := do
  let e := raw.consumeMData
  if e.isFVar then return ← named env e
  let a := e.getAppArgs
  if e.isAppOfArity ``Store.relations 1 then
    return (← lower env a[0]!) ++ ".relations_spec()"
  if e.isAppOfArity ``List.length 2 then return (← lower env a[1]!) ++ ".len()"
  if e.isAppOfArity ``List.get 3 then
    let rows := if a[0]!.isAppOf ``List then "@" else ""
    return (← lower env a[1]!) ++ "[" ++ (← lower env a[2]!) ++ "]" ++ rows
  if e.isAppOfArity ``Prod.snd 3 then
    unless ← isDefEq a[1]! (mkConst ``Rows) do throwError "expected tuple storage {e}"
    return (← lower env a[2]!) ++ ".1@"
  if e.isAppOfArity ``And 2 then
    return (← lower env a[0]!) ++ "\n    && " ++ (← lower env a[1]!)
  if e.isAppOfArity ``rat_wf 1 then
    let q ← lower env a[0]!
    return if a[0]!.isFVar then "rat_wf(" ++ q ++ ")" else "(#[trigger] " ++ q ++ ").wf()"
  if e.isAppOfArity ``rat_eq 2 then
    unless a[0]!.isAppOf ``List.get && a[1]!.isFVar do throwError "unexpected pair equality {e}"
    return "rat_eq(" ++ (← lower env a[0]!) ++ ".view_rat(), " ++ (← lower env a[1]!) ++ ")"
  if e.isAppOfArity ``Eq 3 && a[1]!.isAppOfArity ``asReal 1 then
    return realValue (← lower env a[1]!.getAppArgs[0]!) ++ " == " ++ (← lower env a[2]!)
  if e.isAppOfArity ``containsRat 2 then
    return "#[trigger] snapshot_contains_rat(" ++ (← lower env a[0]!) ++ ", " ++ (← lower env a[1]!) ++ ")"
  if e.isAppOfArity ``firstNamed 3 then
    let rs := (← lower env a[0]!) ++ ".relations_spec()"
    let key ← lower env a[1]!
    let idx ← lower env a[2]!
    return rs ++ "[" ++ idx ++ "].0@ == " ++ key ++
      "\n    && (forall|h: int| 0 <= h < " ++ idx ++ " ==> (#[trigger] " ++ rs ++ "[h].0@) != " ++ key ++ ")"
  if e.isAppOfArity ``matchesRow 2 then
    let row ← lower env a[0]!
    let vals ← lower env a[1]!
    return "(#[trigger] " ++ row ++ ").len() == " ++ vals ++ ".len()" ++
      "\n    && (forall|k: int| 0 <= k < " ++ vals ++ ".len() ==> {\n        let v = #[trigger] " ++ row ++
      "[k];\n        v.wf() && " ++ realValue "v.view_rat()" ++ " == " ++ vals ++ "[k]\n    })"
  if e.isAppOfArity ``Exists 2 && a[0]!.isConstOf ``Pair then
    return ← lambdaTelescope a[1]! fun xs body => do
      unless xs.size == 1 do throwError "expected one rational"
      return "exists|q: (int, int)| " ++ (← lower ((xs[0]!.fvarId!, "q") :: env) body)
  if e.isForall || e.isAppOfArity ``Exists 2 then
    let all := e.isForall
    let rec loop (env : Env) (expr : Expr) (bs limits : List String) : MetaM String := do
      if (all && expr.isForall) || (!all && expr.isAppOfArity ``Exists 2) then
        let t := if all then expr.bindingDomain! else expr.getAppArgs[0]!
        unless t.isAppOfArity ``Fin 1 do throwError "unbounded snapshot index {expr}"
        let some name := ["i", "j", "k"][bs.length]? | throwError "unsupported relation rank"
        let range := "0 <= " ++ name ++ " < " ++ (← lower env t.getAppArgs[0]!)
        return ← withLocalDeclD name.toName t fun x =>
          loop ((x.fvarId!, name) :: env) (if all then expr.bindingBody!.instantiate1 x else
            expr.getAppArgs[1]!.beta #[x]) (bs ++ [name ++ ": int"]) (limits ++ [range])
      let sep := if all then " ==> " else " && "
      let quant := if all then "forall" else "exists"
      return quant ++ "|" ++ String.intercalate ", " bs ++ "|\n    " ++
        String.intercalate "\n    && " limits ++ "\n   " ++ sep ++ (← lower env expr)
    return ← loop env e [] []
  throwError "unsupported snapshot expression {e}"

private def emitPredicate (source : Name) (name sig : String) (args : List String) : MetaM Unit := do
  let some body := (← getConstInfo source).value? | throwError "expected a snapshot definition"
  lambdaTelescope body fun xs expr => do
    unless xs.size == args.length do throwError "unexpected arity {source}"
    let env := xs.toList.zipWith (fun x n => (x.fvarId!, n)) args
    let result ← lower env expr
    let code := "pub open spec fn " ++ name ++ sig ++ " -> bool {\n    " ++ result.replace "\n" "\n    " ++ "\n}"
    LeanVerus.emit "trace" "" name "spec" source.toString code

open LeanVerus.Trace

def inDataDomain (t : Storage Store) (q : Pair) : Prop :=
  t.dataDomainContains containsRat q

def distinct (a b : Pair) : Prop := ¬rat_eq a b

def complete (t : Storage Store) (xs : List Pair) : Prop :=
  ∀ r, rat_wf r → inDataDomain t r → ∃ k : Fin xs.length, rat_eq (xs.get k) r

def enumerates (t : Storage Store) (xs : List Pair) : Prop :=
  allAt xs rat_wf ∧ allIncreasingPairs xs distinct ∧
  allAt xs (inDataDomain t) ∧ complete t xs

/-- Connect arithmetic equality in the exported contract to membership in
the stored domain, including non-canonical fractions. -/
theorem enumerates_iff {t : Storage Store} {xs : List Pair} (h : enumerates t xs)
    (q : Pair) (hq : rat_wf q) :
    (∃ i : Fin xs.length, value (xs.get i) = value q) ↔ inDataDomain t q := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, r, row, k, hk, hcell⟩ := h.2.2.1 i
    exact ⟨j, hq, r, row, k, hk, (rat_eq_iff hk hq).mpr (((rat_eq_iff hk (h.1 i)).mp hcell).trans hi)⟩
  · intro hm
    obtain ⟨k, hk⟩ := h.2.2.2 q hq hm
    exact ⟨k, (rat_eq_iff (h.1 k) hq).mp hk⟩

private partial def domainClauses (t xs e : Expr) : MetaM (List String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    return (← domainClauses t xs e.getAppArgs[0]!) ++ (← domainClauses t xs e.getAppArgs[1]!)
  if e.isAppOfArity ``allAt 3 && e.getAppArgs[1]! == xs then
    let pred := e.getAppArgs[2]!
    let quant := "forall|k: int| 0 <= k < out@.len() ==> "
    if pred.isConstOf ``rat_wf then return [quant ++ "(#[trigger] out@[k]).wf()"]
    if pred == mkApp (mkConst ``inDataDomain) t then
      return [quant ++ "trace_active_domain_contains(*self, (#[trigger] out@[k]).view_rat())"]
  if e.isAppOfArity ``allIncreasingPairs 3 && e.getAppArgs[1]! == xs &&
      e.getAppArgs[2]!.isConstOf ``distinct then
    return ["forall|a: int, b: int| 0 <= a < b < out@.len()\n            ==> " ++
      "!rat_eq((#[trigger] out@[a]).view_rat(), (#[trigger] out@[b]).view_rat())"]
  if e == mkApp2 (mkConst ``complete) t xs then
    return ["forall|r: (int, int)| rat_wf(r) && #[trigger] trace_active_domain_contains(*self, r)\n" ++
      "            ==> exists|k: int| 0 <= k < out@.len() && rat_eq((#[trigger] out@[k]).view_rat(), r)"]
  throwError "unsupported domain clause {e}"

private def emitDomain : MetaM Unit := do
  let some e := (← getConstInfo ``enumerates).value? | throwError "missing domain model"
  lambdaTelescope e fun args body => do
    unless args.size == 2 do throwError "expected storage and output arguments"
    let clauses ← domainClauses args[0]! args[1]! body
    LeanVerus.emit "trace" "IndexedTrace" "active_domain_values" "exec" (``enumerates).toString
      ("pub fn active_domain_values(&self) -> (out: Vec<ExactRat>)\n    requires\n        self.wf(),\n" ++
        "    ensures\n        " ++ String.intercalate ",\n        " clauses ++ ",")

run_meta do
  emitDomain
  for source in [``enumerates_iff, ``wellFormed, ``containsRat, ``containsReal, ``holds, ``asReal_value,
                 ``containsReal_iff, ``matchesRow_iff, ``firstNamed_unique] do
    for ax in ← collectAxioms source do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected {ax}"
  emitPredicate ``wellFormed "snapshot_wf_spec" "(s: Snapshot)" ["s"]
  emitPredicate ``containsRat "snapshot_contains_rat" "(s: Snapshot, val: (int, int))" ["s", "val"]
  emitPredicate ``containsReal "snapshot_contains_real" "(s: Snapshot, val: real)" ["s", "val"]
  emitPredicate ``holds "snapshot_holds_spec" "(s: Snapshot, rel: Seq<char>, args: Seq<real>)" ["s", "rel", "args"]
  LeanVerus.emit "trace" "" "snapshot_is_wf" "exec" (``wellFormed).toString
    "pub fn snapshot_is_wf(s: &Snapshot) -> (b: bool)\n    ensures\n        b == snapshot_wf_spec(*s),"
  LeanVerus.emit "trace" "" "exact_rat_is_wf" "exec" (``rat_wf).toString
    "pub fn exact_rat_is_wf(r: &ExactRat) -> (b: bool)\n    ensures\n        b == r.wf(),"
  let proj := (``Store.relations).toString
  LeanVerus.emit "trace" "Snapshot" "relations_spec" "spec" proj
    "pub closed spec fn relations_spec(&self) -> Seq<(String, Vec<Vec<ExactRat>>)> {\n    self.relations@\n}"
  LeanVerus.emit "trace" "Snapshot" "relations" "exec" proj
    "pub fn relations(&self) -> (out: &[(String, Vec<Vec<ExactRat>>)])\n    ensures\n        out@ == self.relations_spec(),"


run_meta do
  for ax in ← Lean.collectAxioms ``holds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in snapshot holds"
  LeanVerus.emit "trace" "Snapshot" "holds_wf" "exec" (``holds).toString
    "pub(crate) fn holds_wf(&self, rel: &str, tuple: &[ExactRat]) -> (out: bool)
        requires snapshot_wf_spec(*self), crate::compiler::env_rat_wf(tuple@),
        ensures out == snapshot_holds_spec(*self, rel@, crate::compiler::core_lra_real_env(tuple@)),"

private def namedIndex (s : Store) (rel : List Char) (i : Nat) : Prop :=
  ∃ h : i < s.relations.length, (s.relations.get ⟨i, h⟩).1 = rel

private noncomputable def lookupRows (s : Store) (rel : List Char) : Rows := by
  classical
  exact if h : ∃ i, namedIndex s rel i then
    (s.relations.get ⟨Nat.find h, (Nat.find_spec h).choose⟩).2
  else []

private theorem lookupRows_firstNamed (s : Store) (rel : List Char) :
    ((∃ i : Fin s.relations.length, (s.relations.get i).1 = rel) →
      ∃ i : Fin s.relations.length, firstNamed s rel i ∧ lookupRows s rel = (s.relations.get i).2) ∧
    ((∀ i : Fin s.relations.length, (s.relations.get i).1 ≠ rel) → lookupRows s rel = []) := by
  classical
  constructor
  · intro ⟨i, hi⟩
    have hex : ∃ j, namedIndex s rel j := ⟨i.val, i.isLt, hi⟩
    let j : Fin s.relations.length := ⟨Nat.find hex, (Nat.find_spec hex).choose⟩
    refine ⟨j, ⟨(Nat.find_spec hex).choose_spec, ?_⟩, ?_⟩
    · intro k hk he
      exact Nat.find_min hex hk ⟨k.isLt, he⟩
    · simp [lookupRows, hex, j]
  · intro hn
    have h : ¬ ∃ i, namedIndex s rel i := by
      intro ⟨i, hi, he⟩
      exact hn ⟨i, hi⟩ he
    simp [lookupRows, h]

run_meta do
  for ax in ← Lean.collectAxioms ``lookupRows_firstNamed do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in first relation lookup"
  LeanVerus.emit "trace" "Snapshot" "tuples_for" "exec" (``lookupRows_firstNamed).toString
    (String.intercalate "\n" [
      "pub fn tuples_for(&self, rel: &str) -> (out: &[Vec<ExactRat>])",
      "    ensures",
      "        (exists|i: int| 0 <= i < self.relations_spec().len()",
      "            && #[trigger] self.relations_spec()[i].0@ == rel@)",
      "        ==> (exists|i: int| 0 <= i < self.relations_spec().len()",
      "            && #[trigger] self.relations_spec()[i].0@ == rel@",
      "            && (forall|j: int| 0 <= j < i ==> #[trigger] self.relations_spec()[j].0@ != rel@)",
      "            && out@ == self.relations_spec()[i].1@),",
      "        (forall|i: int| 0 <= i < self.relations_spec().len()",
      "            ==> #[trigger] self.relations_spec()[i].0@ != rel@) ==> out@.len() == 0,"])

end LeanVerus.Snapshot
