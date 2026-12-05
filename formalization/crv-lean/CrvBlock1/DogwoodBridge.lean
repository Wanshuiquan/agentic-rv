module

public import CrvBase

@[expose] public section

namespace CRV.Dogwood

inductive DogwoodValue where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | decimal (canonical : Option Int) (raw : String)
  | str (value : String)
  | entity (ty id : String)
  | array (items : List DogwoodValue)
  | obj (members : List (String × DogwoodValue))
  deriving Repr

def DogwoodValue.isNull : DogwoodValue → Bool
  | .null => true
  | _ => false

def DogwoodValue.asInt : DogwoodValue → Option Int
  | .int n => some n
  | _ => none

def frame (s : String) : String := toString s.length ++ ":" ++ s

def uniqueSorted (xs : List String) : List String :=
  (xs.mergeSort (· ≤ ·)).eraseDups

/-- Canonical equality key for the typed value. Decimal tags carry the result of
Cedar's fixed-point parse. Object lists represent maps with last-write semantics. -/
def canonicalize : DogwoodValue → String
  | .null => "N"
  | .bool b => if b then "B1" else "B0"
  | .int n => "I" ++ toString n
  | .decimal (some scaled) _ => "D" ++ toString scaled
  | .decimal none raw => "U" ++ frame raw
  | .str text => "S" ++ frame text
  | .entity ty id => "E" ++ frame ty ++ frame id
  | .array items =>
    let keys := items.attach.filterMap fun ⟨item, _⟩ =>
      if item.isNull then none else some (canonicalize item)
    "A" ++ String.join ((uniqueSorted keys).map frame)
  | .obj members =>
    let entries := members.attach.reverse.foldl (fun (keys, fields) item =>
      let name := item.val.1
      if keys.contains name then (keys, fields)
      else (name :: keys,
        if item.val.2.isNull then fields
        else (frame name ++ frame (canonicalize item.val.2)) :: fields))
      (([] : List String), ([] : List String))
    "O" ++ String.join ((uniqueSorted entries.2).map frame)
termination_by value => sizeOf value
decreasing_by
  · simp_wf
    have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    omega
  · simp_wf
    have h := List.sizeOf_lt_of_mem item.property
    have hv : sizeOf item.val.2 < sizeOf item.val := by cases item.val; simp
    omega

def domEq (a b : DogwoodValue) : Bool := canonicalize a == canonicalize b

abbrev Row := List (String × DogwoodValue)
abbrev Env := Row

def lookup (row : Row) (name : String) : Option DogwoodValue :=
  (row.find? (fun field => field.1 == name)).map Prod.snd

def drop (row : Row) (name : String) : Row := row.filter (fun field => field.1 != name)

def install (row : Row) (field : String × DogwoodValue) : Row :=
  field :: drop row field.1

def overlay (env : Env) (row : Row) : Env := row.foldl install env

def shed (env : Env) (names : List String) : Env := names.foldl drop env

def rowsEq : Row → Row → Bool
  | [], [] => true
  | (x, v) :: rest, (y, w) :: tail => x == y && domEq v w && rowsEq rest tail
  | _, _ => false

def distinct (rows : List Row) : List Row :=
  (rows.foldl (fun seen row => if seen.any (rowsEq row) then seen else row :: seen) []).reverse

/-- Missing columns are skipped and the order follows the projection list. -/
def projectDedup (vars : List String) (rows : List Row) : List Row :=
  distinct (rows.map fun row => vars.filterMap fun x => (lookup row x).map (fun v => (x, v)))

def joinRows (left right : Row) : Option Row :=
  right.foldlM (fun row field =>
    match lookup row field.1 with
    | none => some (row ++ [field])
    | some v => if domEq v field.2 then some row else none) left

def i64Min : Int := -9223372036854775808

def i64Max : Int := 9223372036854775807

def FitsI64 (x : Int) : Prop := i64Min ≤ x ∧ x ≤ i64Max

instance (x : Int) : Decidable (FitsI64 x) := inferInstanceAs (Decidable (i64Min ≤ x ∧ x ≤ i64Max))

def clampI64 (x : Int) : Int := min i64Max (max i64Min x)

/-- Parse the four-digit fixed-point value used by Cedar's decimal extension. -/
def canonicalDecimal (raw : String) : Option Int := do
  let [whole, fraction] := raw.splitOn "." | none
  let negative := whole.startsWith "-"
  let digits := if negative then (whole.drop 1).toString else whole
  if digits.isEmpty || fraction.isEmpty || fraction.length > 4 ||
      !digits.toList.all Char.isDigit || !fraction.toList.all Char.isDigit then none else do
    let n ← digits.toNat?
    let f ← fraction.toNat?
    let scaled := (if negative then -(n : Int) else (n : Int)) * 10000
    let subunit := (f : Int) * (10 : Int) ^ (4 - fraction.length)
    let result := if negative then scaled - subunit else scaled + subunit
    if FitsI64 scaled ∧ FitsI64 result then some result else none

def DogwoodValue.decimalFromRaw (raw : String) : DogwoodValue := .decimal (canonicalDecimal raw) raw

def castI64 (x : Int) : Int :=
  if FitsI64 x then x else (x - i64Min) % (i64Max - i64Min + 1) + i64Min

def sumColumn (rows : List Row) (name : String) : Int :=
  (rows.filterMap fun row => (lookup row name).bind DogwoodValue.asInt).sum

/-- Wider accumulation followed by one clamp. The projection precedes the sum. -/
def sumClampI64 (rows : List Row) (name : String) : Int := clampI64 (sumColumn rows name)

inductive Arith where
  | add | sub | mul
  deriving DecidableEq, Repr

inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

inductive Agg where
  | sum (name : String)
  | count
  deriving Repr

def Arith.exact : Arith → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def arithSaturateI64 (op : Arith) (a b : Int) : Int := clampI64 (op.exact a b)

theorem clampI64_of_fits {x : Int} (h : FitsI64 x) : clampI64 x = x := by
  simp [clampI64, max_eq_right h.1, min_eq_right h.2]

theorem arithSaturateI64_of_fits (op : Arith) (a b : Int) (h : FitsI64 (op.exact a b)) :
    arithSaturateI64 op a b = op.exact a b := clampI64_of_fits h

inductive TimeUnit where
  | seconds | minutes | hours | days
  deriving Repr

def TimeUnit.factor : TimeUnit → Int
  | .seconds => 1
  | .minutes => 60
  | .hours => 3600
  | .days => 86400

structure Window where
  amount : Int
  unit : TimeUnit
  deriving Repr

def Window.exactSeconds (w : Window) : Int := w.amount * w.unit.factor

def Window.checkedSeconds (w : Window) : Option Int :=
  if FitsI64 w.exactSeconds then some w.exactSeconds else none

def checkedSub (a b : Int) : Option Int := if FitsI64 (a - b) then some (a - b) else none

def intervalTest (seconds delta : Int) : Bool := decide (0 ≤ delta ∧ delta ≤ seconds)

theorem windowTest_of_checked (w : Window) (a b seconds delta : Int)
    (hm : w.checkedSeconds = some seconds) (hs : checkedSub a b = some delta) :
    intervalTest (clampI64 w.exactSeconds) (clampI64 (a - b)) = intervalTest seconds delta := by
  unfold Window.checkedSeconds at hm
  unfold checkedSub at hs
  split at hm <;> split at hs <;> simp_all [clampI64_of_fits]

structure Identity where
  namespaceName : String
  action : String
  kind : String
  deriving BEq, Repr

structure Predicate (T : Type) where
  identity : Identity
  args : List (String × T)
  deriving Repr

mutual
  inductive Term where
    | var (name : String)
    | lit (value : DogwoodValue)
    | wildcard
    | arith (op : Arith) (left right : Term)
    | agg (kind : Agg) (forVars : List String) (body : DogwoodFormula)

  /-- The expanded past-only condition fragment. -/
  inductive DogwoodFormula where
    | predicate (p : Predicate Term)
    | tp (name : String)
    | and (left right : DogwoodFormula)
    | not (inner : DogwoodFormula)
    | formerly (window : Window) (body : DogwoodFormula)
    | previous (window : Window) (body : DogwoodFormula)
    | since (window : Window) (left right : DogwoodFormula)
    | exists (name : String) (body : DogwoodFormula)
    | comparison (op : Cmp) (left right : Term)
end

/-- Logged fields are keyed by resolved field paths. An event contributes at
most one match to a predicate at its index. -/
structure Event where
  ts : Int
  identity : Identity
  fields : Row
  deriving Repr

abbrev Trace := List Event

def matchPred (tr : Trace) (i : Nat) (env : Env) (p : Predicate Term) : Option Row := do
  let event ← tr[i]?
  if event.identity != p.identity then none else
    let row ← p.args.foldlM (fun binds (path, term) => do
      let value ← lookup event.fields path
      if value.isNull then none else
        match term with
        | .wildcard => some binds
        | .var x =>
          match (lookup env x).orElse (fun _ => lookup binds x) with
          | none => some ((x, value) :: binds)
          | some old => if domEq old value then some binds else none
        | .lit lit => if domEq lit value then some binds else none
        | _ => none) []
    pure (row.mergeSort (fun a b => a.1 ≤ b.1))

def evalComparison (op : Cmp) (a b : Option DogwoodValue) : Bool :=
  match a, b with
  | some a, some b =>
    match op with
    | .eq => domEq a b
    | .ne => !domEq a b
    | other =>
      match a.asInt, b.asInt with
      | some x, some y =>
        match other with
        | .lt => decide (x < y)
        | .le => decide (x ≤ y)
        | .gt => decide (x > y)
        | .ge => decide (x ≥ y)
        | _ => false
      | _, _ => false
  | _, _ => false

/-- Each component records the checks made at the visited program nodes. -/
structure NumericAudit where
  intervalMul : Bool := true
  timestampSub : Bool := true
  i64Arithmetic : Bool := true
  deriving DecidableEq, Repr

abbrev Exec := StateM NumericAudit
abbrev Runtime (A : Type) := Trace → Nat → Env → Exec A

def checkArithmetic (n : Int) : Exec Unit :=
  modify fun a => { a with i64Arithmetic := a.i64Arithmetic && decide (FitsI64 n) }

def within (tr : Trace) (i j : Nat) (w : Window) : Exec Bool := do
  match tr[i]?, tr[j]? with
  | some now, some thenEvent =>
    let delta := now.ts - thenEvent.ts
    modify fun a => { a with
      intervalMul := a.intervalMul && w.checkedSeconds.isSome
      timestampSub := a.timestampSub && (checkedSub now.ts thenEvent.ts).isSome }
    pure (intervalTest (clampI64 w.exactSeconds) (clampI64 delta))
  | _, _ => pure false

def pointValue (i : Nat) : Exec DogwoodValue := do
  checkArithmetic i
  pure (.int (castI64 i))

def bareVar : Term → Option String
  | .var name => some name
  | _ => none

/-- The scan/test operators are shared by the two entry points. -/
inductive LeafOp : Type → Type 1 where
  | predicateTest (p : Predicate Term) : LeafOp Bool
  | predicateScan (p : Predicate Term) : LeafOp (List Row)
  | pointTest (x : String) : LeafOp Bool
  | pointScan (x : String) : LeafOp (List Row)
  | literal (v : DogwoodValue) : LeafOp (Option DogwoodValue)
  | variable (x : String) : LeafOp (Option DogwoodValue)
  | unresolved : LeafOp (Option DogwoodValue)

inductive UnaryOp : Type → Type → Type 1 where
  | withPredicate (p : Predicate Term) : UnaryOp Bool Bool
  | negate : UnaryOp Bool Bool
  | reject : UnaryOp Bool (List Row)
  | formerlyBool (w : Window) : UnaryOp Bool Bool
  | formerlyRows (w : Window) : UnaryOp (List Row) (List Row)
  | previousBool (w : Window) : UnaryOp Bool Bool
  | previousRows (w : Window) : UnaryOp (List Row) (List Row)
  | existsBool (x : String) : UnaryOp (List Row) Bool
  | projectExists (x : String) : UnaryOp (List Row) (List Row)
  | group (kind : Agg) (vars : List String) : UnaryOp (List Row) (Option DogwoodValue)

inductive BinaryOp : Type → Type → Type → Type 1 where
  | and : BinaryOp Bool Bool Bool
  | join : BinaryOp (List Row) (List Row) (List Row)
  | sinceBool (w : Window) : BinaryOp Bool Bool Bool
  | sinceRows (w : Window) : BinaryOp Bool (List Row) (List Row)
  | compareTest (op : Cmp) : BinaryOp (Option DogwoodValue) (Option DogwoodValue) Bool
  | compareRows (op : Cmp) (leftVar rightVar : Option String) :
      BinaryOp (Option DogwoodValue) (Option DogwoodValue) (List Row)
  | arithmetic (op : Arith) : BinaryOp (Option DogwoodValue) (Option DogwoodValue) (Option DogwoodValue)

structure PlanAlgebra (F : Type → Type u) where
  leaf : ∀ {A}, LeafOp A → F A
  unary : ∀ {A B}, UnaryOp A B → F A → F B
  binary : ∀ {A B C}, BinaryOp A B C → F A → F B → F C

def runLeaf : LeafOp A → Runtime A
  | .predicateTest p => fun tr i env => pure (matchPred tr i env p).isSome
  | .predicateScan p => fun tr i env => pure (matchPred tr i env p).toList
  | .pointTest x => fun _ i env => do
    let value ← pointValue i
    pure ((lookup env x).all (fun bound => domEq bound value))
  | .pointScan x => fun _ i env => do
    let value ← pointValue i
    pure (if (lookup env x).all (fun bound => domEq bound value) then [[(x, value)]] else [])
  | .literal v => fun _ _ _ => pure (some v)
  | .variable x => fun _ _ env => pure (lookup env x)
  | .unresolved => fun _ _ _ => pure none

def collectRows (indices : List Nat) (run : Nat → Exec (List Row)) : Exec (List Row) :=
  List.flatten <$> indices.mapM run

def previous {A : Type} (w : Window) (empty : A) (body : Runtime A) : Runtime A :=
  fun tr i env => do
    if i > 0 then
      if ← within tr i (i - 1) w then body tr (i - 1) env else pure empty
    else pure empty

def runUnary : UnaryOp A B → Runtime A → Runtime B
  | .withPredicate p, body => fun tr i env =>
    match matchPred tr i env p with
    | some row => body tr i (overlay env row)
    | none => pure false
  | .negate, body => fun tr i env => not <$> body tr i env
  | .reject, body => fun tr i env => do
    if ← body tr i env then pure [] else pure [[]]
  | .formerlyBool w, body => fun tr i env => do
    (List.range (i + 1)).reverse.anyM fun j => do
      if ← within tr i j w then body tr j env else pure false
  | .formerlyRows w, body => fun tr i env =>
    collectRows (List.range (i + 1)) fun j => do
      if ← within tr i j w then body tr j env else pure []
  | .previousBool w, body => previous w false body
  | .previousRows w, body => previous w [] body
  | .existsBool x, body => fun tr i env => do
    pure (!(← body tr i (drop env x)).isEmpty)
  | .projectExists x, body => fun tr i env => do
    pure (distinct ((← body tr i (drop env x)).map (fun row => drop row x)))
  | .group kind vars, body => fun tr i env => do
    let rows := projectDedup vars (← body tr i (shed env vars))
    match kind with
    | .sum name =>
      checkArithmetic (sumColumn rows name)
      pure (some (.int (sumClampI64 rows name)))
    | .count =>
      checkArithmetic rows.length
      pure (some (.int (castI64 rows.length)))

def spanAfter (j i : Nat) : List Nat := List.range' (j + 1) (i - j)

def unbound (env : Env) (name : Option String) : Option String :=
  name.filter fun x => (lookup env x).isNone

def rowsForComparison (op : Cmp) (x y : Option String)
    (left right : Runtime (Option DogwoodValue)) : Runtime (List Row) := fun tr i env => do
  if op == .eq then
    match unbound env x, unbound env y with
    | some name, none =>
      return (← right tr i env).toList.map (fun v => [(name, v)])
    | none, some name =>
      return (← left tr i env).toList.map (fun v => [(name, v)])
    | _, _ => pure ()
  let a ← left tr i env
  let b ← right tr i env
  pure (if evalComparison op a b then [[]] else [])

def runBinary : BinaryOp A B C → Runtime A → Runtime B → Runtime C
  | .and, left, right => fun tr i env => do
    if ← left tr i env then right tr i env else pure false
  | .join, left, right => fun tr i env => do
    let rows ← left tr i env
    List.flatten <$> rows.mapM (fun a => do
      pure ((← right tr i (overlay env a)).filterMap (joinRows a)))
  | .sinceBool w, left, right => fun tr i env => do
    (List.range (i + 1)).reverse.anyM fun j => do
      if ← within tr i j w then
        if ← right tr j env then (spanAfter j i).allM (fun k => left tr k env) else pure false
      else pure false
  | .sinceRows w, left, right => fun tr i env => do
    let rows ← collectRows (List.range (i + 1)) fun j => do
      if ← within tr i j w then
        let anchors ← right tr j env
        anchors.filterM (fun row => (spanAfter j i).allM (fun k => left tr k (overlay env row)))
      else pure []
    pure (distinct rows)
  | .compareTest op, left, right => fun tr i env => do
    pure (evalComparison op (← left tr i env) (← right tr i env))
  | .compareRows op x y, left, right => rowsForComparison op x y left right
  | .arithmetic op, left, right => fun tr i env => do
    let some a := (← left tr i env).bind DogwoodValue.asInt | return none
    let some b := (← right tr i env).bind DogwoodValue.asInt | return none
    checkArithmetic (op.exact a b)
    pure (some (.int (arithSaturateI64 op a b)))

def reference : PlanAlgebra Runtime := ⟨runLeaf, runUnary, runBinary⟩

/-- An executable, typed Boolean/relational plan. Operators encode which mode
is required at every edge, including the row input to exists and aggregates. -/
inductive CorePlan : Type → Type 1 where
  | leaf : LeafOp A → CorePlan A
  | unary : UnaryOp A B → CorePlan A → CorePlan B
  | binary : BinaryOp A B C → CorePlan A → CorePlan B → CorePlan C

def planAlgebra : PlanAlgebra CorePlan := ⟨CorePlan.leaf, CorePlan.unary, CorePlan.binary⟩

@[simp] theorem planAlgebra_leaf (op : LeafOp A) :
    planAlgebra.leaf op = CorePlan.leaf op := rfl

@[simp] theorem planAlgebra_unary (op : UnaryOp A B) (p : CorePlan A) :
    planAlgebra.unary op p = CorePlan.unary op p := rfl

@[simp] theorem planAlgebra_binary (op : BinaryOp A B C) (p : CorePlan A) (q : CorePlan B) :
    planAlgebra.binary op p q = CorePlan.binary op p q := rfl

def directPredicate : DogwoodFormula → Option (Predicate Term)
  | .predicate p => some p
  | _ => none

mutual
  def lowerTerm (a : PlanAlgebra F) : Term → F (Option DogwoodValue)
    | .var x => a.leaf (.variable x)
    | .lit v => a.leaf (.literal v)
    | .wildcard => a.leaf .unresolved
    | .arith op l r => a.binary (.arithmetic op) (lowerTerm a l) (lowerTerm a r)
    | .agg kind vars body => a.unary (.group kind vars) (lowerFormula a body).2
  termination_by t => sizeOf t

  def lowerFormula (a : PlanAlgebra F) : DogwoodFormula → F Bool × F (List Row)
    | .predicate p => (a.leaf (.predicateTest p), a.leaf (.predicateScan p))
    | .tp x => (a.leaf (.pointTest x), a.leaf (.pointScan x))
    | .and l r =>
      let left := lowerFormula a l
      let right := lowerFormula a r
      (match directPredicate l with
       | some p => a.unary (.withPredicate p) right.1
       | none => a.binary .and left.1 right.1,
       a.binary .join left.2 right.2)
    | .not f => let plan := (lowerFormula a f).1
      (a.unary .negate plan, a.unary .reject plan)
    | .formerly w f => let plan := lowerFormula a f
      (a.unary (.formerlyBool w) plan.1, a.unary (.formerlyRows w) plan.2)
    | .previous w f => let plan := lowerFormula a f
      (a.unary (.previousBool w) plan.1, a.unary (.previousRows w) plan.2)
    | .since w l r =>
      let left := (lowerFormula a l).1
      let right := lowerFormula a r
      (a.binary (.sinceBool w) left right.1, a.binary (.sinceRows w) left right.2)
    | .exists x f => let plan := (lowerFormula a f).2
      (a.unary (.existsBool x) plan, a.unary (.projectExists x) plan)
    | .comparison op l r =>
      let left := lowerTerm a l
      let right := lowerTerm a r
      (a.binary (.compareTest op) left right, a.binary (.compareRows op (bareVar l) (bareVar r)) left right)
  termination_by f => sizeOf f
end

def CorePlan.interpret (a : PlanAlgebra F) : CorePlan A → F A
  | .leaf op => a.leaf op
  | .unary op plan => a.unary op (interpret a plan)
  | .binary op left right => a.binary op (interpret a left) (interpret a right)

mutual
  private theorem interpret_lowerTerm (a : PlanAlgebra F) (t : Term) :
      (lowerTerm planAlgebra t).interpret a = lowerTerm a t := by
    cases t with
    | var x => simp [lowerTerm, CorePlan.interpret]
    | lit v => simp [lowerTerm, CorePlan.interpret]
    | wildcard => simp [lowerTerm, CorePlan.interpret]
    | arith op l r =>
      simp only [lowerTerm, planAlgebra_binary, CorePlan.interpret]
      rw [interpret_lowerTerm a l, interpret_lowerTerm a r]
    | agg kind vars f =>
      simp only [lowerTerm, planAlgebra_unary, CorePlan.interpret]
      rw [(interpret_lowerFormula a f).2]
  termination_by sizeOf t

  private theorem interpret_lowerFormula (a : PlanAlgebra F) (f : DogwoodFormula) :
      ((lowerFormula planAlgebra f).1.interpret a = (lowerFormula a f).1) ∧
      ((lowerFormula planAlgebra f).2.interpret a = (lowerFormula a f).2) := by
    cases f with
    | predicate p => simp [lowerFormula, CorePlan.interpret]
    | tp x => simp [lowerFormula, CorePlan.interpret]
    | and l r =>
      have hl := interpret_lowerFormula a l
      have hr := interpret_lowerFormula a r
      cases hd : directPredicate l <;>
        simp [lowerFormula, CorePlan.interpret, hd, hl.1, hl.2, hr.1, hr.2]
    | not f | formerly w f | previous w f | «exists» x f =>
      have h := interpret_lowerFormula a f
      simp [lowerFormula, CorePlan.interpret, h.1, h.2]
    | since w l r =>
      have hl := interpret_lowerFormula a l
      have hr := interpret_lowerFormula a r
      simp [lowerFormula, CorePlan.interpret, hl.1, hr.1, hr.2]
    | comparison op l r =>
      have hl := interpret_lowerTerm a l
      have hr := interpret_lowerTerm a r
      simp [lowerFormula, CorePlan.interpret, hl, hr]
  termination_by sizeOf f
end

/-- Boolean evaluation of the source condition. -/
def evalBool (tr : Trace) (i : Nat) (env : Env) (f : DogwoodFormula) : Bool :=
  (((lowerFormula reference f).1 tr i env).run {}).1

/-- Relational evaluation of the source condition, in the reference row order. -/
def evalRows (tr : Trace) (i : Nat) (env : Env) (f : DogwoodFormula) : List Row :=
  (((lowerFormula reference f).2 tr i env).run {}).1

mutual
  def Term.freeVariables : Term → List String
    | .var x => [x]
    | .lit _ | .wildcard => []
    | .arith _ l r => l.freeVariables ++ r.freeVariables
    | .agg _ vars f => f.freeVariables.filter (fun x => !vars.contains x)
  termination_by t => sizeOf t

  def DogwoodFormula.freeVariables : DogwoodFormula → List String
    | .predicate p => p.args.filterMap (fun arg => bareVar arg.2)
    | .tp x => [x]
    | .and l r | .since _ l r => l.freeVariables ++ r.freeVariables
    | .not f | .formerly _ f | .previous _ f => f.freeVariables
    | .exists x f => f.freeVariables.filter (· != x)
    | .comparison _ l r => l.freeVariables ++ r.freeVariables
  termination_by f => sizeOf f
end

def Closed (f : DogwoodFormula) : Prop := f.freeVariables = []

inductive Mode where
  | bool | rows
  deriving BEq

def exportsIn (mode : Mode) (vars : List String) : List String :=
  if mode == .rows then vars else []

mutual
  /-- Check term reads in the current environment. Aggregate binders shadow
  names in that environment and must be produced by the body. -/
  def termScoped (bound : List String) : Term → Bool
    | .var x => bound.contains x
    | .lit _ => true
    | .wildcard => false
    | .arith _ l r => termScoped bound l && termScoped bound r
    | .agg kind vars f =>
      match rowFlow .rows (bound.filter (fun x => !vars.contains x)) f with
      | none => false
      | some cols => vars.all cols.contains &&
        match kind with
        | .sum name => vars.contains name
        | .count => true
  termination_by t => sizeOf t

  /-- Check reads left to right and return the names produced in row position. -/
  def rowFlow (mode : Mode) (bound : List String) : DogwoodFormula → Option (List String)
    | .predicate p =>
      if p.args.all (fun (_, term) => match term with
        | .var _ | .lit _ | .wildcard => true
        | _ => false) then
        some (exportsIn mode (p.args.filterMap (fun arg => bareVar arg.2)))
      else none
    | .tp x => some (exportsIn mode [x])
    | .and l r => do
      let ls ← rowFlow mode bound l
      let scope := match directPredicate l with
        | some p => bound ++ p.args.filterMap (fun arg => bareVar arg.2)
        | none => bound ++ ls
      let rs ← rowFlow mode scope r
      pure (ls ++ rs)
    | .not f => (rowFlow .bool bound f).map (fun _ => [])
    | .formerly _ f | .previous _ f => rowFlow mode bound f
    | .since _ l r => do
      let rs ← rowFlow mode bound r
      let _ ← rowFlow .bool (bound ++ rs) l
      pure rs
    | .exists x f => do
      let cols ← rowFlow .rows (bound.filter (· != x)) f
      if cols.contains x then some (exportsIn mode (cols.filter (· != x))) else none
    | .comparison op l r =>
      if mode == .rows && op == .eq then
        match (bareVar l).filter (fun x => !bound.contains x),
              (bareVar r).filter (fun x => !bound.contains x) with
        | some x, none => if termScoped bound r then some [x] else none
        | none, some x => if termScoped bound l then some [x] else none
        | _, _ => if termScoped bound l && termScoped bound r then some [] else none
      else if termScoped bound l && termScoped bound r then some [] else none
  termination_by f => sizeOf f
end

def RangeRestricted (mode : Mode) (f : DogwoodFormula) : Prop :=
  (rowFlow mode [] f).isSome = true

/-- Only past operators occur in the source AST, including under aggregates. -/
structure SafeFragment where
  formula : DogwoodFormula
  closed : Closed formula
  boolRestricted : RangeRestricted .bool formula
  rowsRestricted : RangeRestricted .rows formula

instance (f : DogwoodFormula) : Decidable (Closed f) :=
  inferInstanceAs (Decidable (f.freeVariables = []))

instance (mode : Mode) (f : DogwoodFormula) : Decidable (RangeRestricted mode f) :=
  inferInstanceAs (Decidable ((rowFlow mode [] f).isSome = true))

/-- Check the static prerequisites before lowering the two entry points. -/
def certifySafeFragment (f : DogwoodFormula) : Option SafeFragment :=
  if hc : Closed f then
    if hb : RangeRestricted .bool f then
      if hr : RangeRestricted .rows f then some ⟨f, hc, hb, hr⟩ else none
    else none
  else none

/-- Lower the two entry points to separately typed plans. -/
def toCorePlan (safe : SafeFragment) : CorePlan Bool × CorePlan (List Row) :=
  lowerFormula planAlgebra safe.formula

/-- Evidence for checked multiplication of interval seconds, subtraction of
visited timestamps, and every visited arithmetic node and integer conversion. -/
structure NonOverflowing (a : NumericAudit) : Prop where
  checked_mul : a.intervalMul = true
  checked_sub : a.timestampSub = true
  arithmetic : a.i64Arithmetic = true

def boolAudit (tr : Trace) (i : Nat) (env : Env) (f : DogwoodFormula) : NumericAudit :=
  (((lowerFormula reference f).1 tr i env).run {}).2

def rowsAudit (tr : Trace) (i : Nat) (env : Env) (f : DogwoodFormula) : NumericAudit :=
  (((lowerFormula reference f).2 tr i env).run {}).2

/-- The checked plan returns a result exactly when its visited numeric
operations are representable. It uses mathematical integer operations with
an explicit representability check at the boundary of each operation. -/
def evalCheckedPlan (plan : CorePlan A) (tr : Trace) (i : Nat) (env : Env) : Option A :=
  let outcome := ((plan.interpret reference) tr i env).run {}
  let a := outcome.2
  if a.intervalMul && a.timestampSub && a.i64Arithmetic then some outcome.1 else none

/-- The corresponding Boolean and relational plans compute the reference
results at every decision point whose numeric checks succeed in both modes. -/
theorem dogwood_safe_fragment_sound (safe : SafeFragment) (tr : Trace)
    (i : Fin tr.length) (env : Env)
    (hb : NonOverflowing (boolAudit tr i.val env safe.formula))
    (hr : NonOverflowing (rowsAudit tr i.val env safe.formula)) :
    evalCheckedPlan (toCorePlan safe).1 tr i.val env = some (evalBool tr i.val env safe.formula) ∧
    evalCheckedPlan (toCorePlan safe).2 tr i.val env = some (evalRows tr i.val env safe.formula) := by
  have h := interpret_lowerFormula reference safe.formula
  have b1 := hb.checked_mul
  have b2 := hb.checked_sub
  have b3 := hb.arithmetic
  have r1 := hr.checked_mul
  have r2 := hr.checked_sub
  have r3 := hr.arithmetic
  unfold boolAudit at b1 b2 b3
  unfold rowsAudit at r1 r2 r3
  simp [evalCheckedPlan, toCorePlan, h.1, h.2, evalBool, evalRows, b1, b2, b3, r1, r2, r3]

/-- `tp(t)` only passes its binding to the equality in relational mode. -/
def openTpComparison : DogwoodFormula :=
  .and (.tp "t") (.comparison .eq (.var "t") (.lit (.int 0)))

def singletonTrace : Trace := [⟨0, ⟨"", "", ""⟩, []⟩]

private theorem state_map_const_modify {A : Type} (x : A) (f : NumericAudit → NumericAudit)
    (a : NumericAudit) : (((fun _ : Unit => x) <$> (modify f : Exec Unit)) a).1 = x := rfl

theorem open_tp_modes_diverge :
    evalBool singletonTrace 0 [] openTpComparison = false ∧
    (evalRows singletonTrace 0 [] openTpComparison).length = 1 := by
  simp [evalBool, evalRows, openTpComparison, lowerFormula, lowerTerm, directPredicate,
    bareVar, reference, runLeaf, runBinary, StateT.run, pointValue, checkArithmetic,
    rowsForComparison, unbound, castI64, evalComparison, domEq, lookup, joinRows, overlay,
    drop, install, FitsI64, i64Min, i64Max, state_map_const_modify]

theorem exists_tp_modes_agree :
    evalBool singletonTrace 0 [] (.exists "t" openTpComparison) = true ∧
    (evalRows singletonTrace 0 [] (.exists "t" openTpComparison)).length = 1 := by
  simp [evalBool, evalRows, openTpComparison, lowerFormula, lowerTerm, directPredicate,
    bareVar, reference, runLeaf, runUnary, runBinary, StateT.run, pointValue, checkArithmetic,
    rowsForComparison, unbound, castI64, evalComparison, domEq, lookup, joinRows, overlay,
    drop, install, distinct, FitsI64, i64Min, i64Max, state_map_const_modify]

end CRV.Dogwood
