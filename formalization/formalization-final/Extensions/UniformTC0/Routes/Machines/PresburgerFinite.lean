module

public import Extensions.UniformTC0.Routes.Machines.PresburgerPredicates

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.PresburgerPredicates.Predicate

/-- A formula-fixed finite disjunction is compiled by the existing concrete
replay machines. Its index set is never enumerated at query time. -/
def any (predicates : List Predicate) : Predicate :=
  predicates.foldr Predicate.disj (.eq 0 0 0 1)

@[simp] theorem eval_any (predicates : List Predicate) (q : Nat × Nat × Nat) :
    (any predicates).eval q = true ↔ ∃ p ∈ predicates, p.eval q = true := by
  induction predicates with
  | nil => simp [any, eval, AffineQueries.form]
  | cons p ps ih =>
      change (p.eval q || (any ps).eval q) = true ↔ _
      simp [ih]

/-- The finite number of clauses is a constant of the compiled machine. -/
def anyFin (count : Nat) (clause : Fin count → Predicate) : Predicate :=
  any (List.ofFn clause)

@[simp] theorem eval_anyFin (count : Nat) (clause : Fin count → Predicate)
    (q : Nat × Nat × Nat) :
    (anyFin count clause).eval q = true ↔ ∃ i : Fin count, (clause i).eval q = true := by
  simp [anyFin]

/-- A static Boolean test is resolved at construction time. -/
def when (condition : Bool) (p : Predicate) : Predicate :=
  if condition then p else .eq 0 0 0 1

@[simp] theorem eval_when (condition : Bool) (p : Predicate)
    (q : Nat × Nat × Nat) :
    (when condition p).eval q = true ↔ condition = true ∧ p.eval q = true := by
  cases condition <;> simp [when, eval, AffineQueries.form]

end RV.Extensions.UniformTC0.Routes.Machines.PresburgerPredicates.Predicate
