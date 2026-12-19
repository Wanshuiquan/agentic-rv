module

public import CrvBase

@[expose] public section

/-! Typed finite relations and a NULL-free SQL fragment. Row types are schemas.
Only the clock is available to scalar predicates. The source of a scan is
explicit, so no scalar predicate needs to run a database subquery. -/
namespace CRV.Relational

open RV
open scoped Classical
noncomputable section

structure Clock (n : Nat) where
  base : Nat
  ts : Fin n → ℚ

structure Tables (σ : Vocabulary) (D : Type) (n : Nat) where
  clock : Clock n
  domain : List D
  facts : (r : σ.Rel) → List (Fin n × (Fin (σ.arity r) → D))

inductive Source (σ : Vocabulary) (D : Type) (n : Nat) : Type → Type 1 where
  | seed : Source σ D n Unit
  | ticks : Source σ D n (Fin n)
  | adom : Source σ D n D
  | relation (r : σ.Rel) : Source σ D n (Fin n × (Fin (σ.arity r) → D))

variable {σ : Vocabulary} {D : Type} {n : Nat}

def Source.rows (db : Tables σ D n) : Source σ D n A → List A
  | .seed => [()]
  | .ticks => List.finRange n
  | .adom => db.domain
  | .relation r => db.facts r

inductive RA (σ : Vocabulary) (D : Type) (n : Nat) : Type → Type 1 where
  | scan {A : Type} : Source σ D n A → RA σ D n A
  | restrict {A : Type} : (Clock n → A → Prop) → RA σ D n A → RA σ D n A
  | project {A B : Type} : (A → B) → RA σ D n A → RA σ D n B
  | product {A B : Type} : RA σ D n A → RA σ D n B → RA σ D n (A × B)
  | union {A : Type} : RA σ D n A → RA σ D n A → RA σ D n A
  | inter {A : Type} : RA σ D n A → RA σ D n A → RA σ D n A
  | diff {A : Type} : RA σ D n A → RA σ D n A → RA σ D n A

def RA.eval (db : Tables σ D n) : RA σ D n A → Finset A
  | .scan s => (s.rows db).toFinset
  | .restrict p q => (q.eval db).filter (p db.clock)
  | .project f q => (q.eval db).image f
  | .product q r => (q.eval db) ×ˢ (r.eval db)
  | .union q r => q.eval db ∪ r.eval db
  | .inter q r => q.eval db ∩ r.eval db
  | .diff q r => q.eval db \ r.eval db

/-- Abstract SQL. FROM and CROSS JOIN preserve duplicates. Set operators
use DISTINCT, and SELECT combines scalar projection, WHERE and DISTINCT. -/
inductive SQL (σ : Vocabulary) (D : Type) (n : Nat) : Type → Type 1 where
  | table {A : Type} : Source σ D n A → SQL σ D n A
  | selectDistinct {A B : Type} : (A → B) → (Clock n → A → Prop) → SQL σ D n A → SQL σ D n B
  | crossJoin {A B : Type} : SQL σ D n A → SQL σ D n B → SQL σ D n (A × B)
  | union {A : Type} : SQL σ D n A → SQL σ D n A → SQL σ D n A
  | intersect {A : Type} : SQL σ D n A → SQL σ D n A → SQL σ D n A
  | except {A : Type} : SQL σ D n A → SQL σ D n A → SQL σ D n A

def SQL.rows (db : Tables σ D n) : SQL σ D n A → List A
  | .table s => s.rows db
  | .selectDistinct f p q =>
      (((q.rows db).filter (fun a => decide (p db.clock a))).map f).dedup
  | .crossJoin q r => (q.rows db).product (r.rows db)
  | .union q r => (q.rows db ++ r.rows db).dedup
  | .intersect q r => ((q.rows db).filter (fun a => decide (a ∈ r.rows db))).dedup
  | .except q r => ((q.rows db).filter (fun a => decide (a ∉ r.rows db))).dedup

def RA.sql : RA σ D n A → SQL σ D n A
  | .scan s => .table s
  | .restrict p q => .selectDistinct id p q.sql
  | .project f q => .selectDistinct f (fun _ _ => True) q.sql
  | .product q r => .crossJoin q.sql r.sql
  | .union q r => .union q.sql r.sql
  | .inter q r => .intersect q.sql r.sql
  | .diff q r => .except q.sql r.sql

theorem RA.sql_correct (db : Tables σ D n) (q : RA σ D n A) (a : A) :
    a ∈ q.sql.rows db ↔ a ∈ q.eval db := by
  induction q with
  | product _ _ ih iq => cases a; simp [sql, SQL.rows, eval, ih, iq]
  | _ => simp [sql, SQL.rows, eval, *]

/-- At the public boundary project a set, even for a bare table scan. -/
def RA.query (q : RA σ D n A) : SQL σ D n A :=
  .selectDistinct id (fun _ _ => True) q.sql

theorem RA.query_nodup (db : Tables σ D n) (q : RA σ D n A) :
    (q.query.rows db).Nodup := by
  simp [query, SQL.rows, List.nodup_dedup]

@[simp] theorem RA.query_correct (db : Tables σ D n) (q : RA σ D n A) (a : A) :
    a ∈ q.query.rows db ↔ a ∈ q.eval db := by
  simp [query, SQL.rows, sql_correct]

end
end CRV.Relational
