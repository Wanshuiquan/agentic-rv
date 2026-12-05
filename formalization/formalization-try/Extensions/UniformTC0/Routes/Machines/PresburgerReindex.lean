module

public import Extensions.UniformTC0.Routes.Machines.PresburgerFinite

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.PresburgerPredicates.Predicate

/-- Permuting fields changes only the fixed finite program, not its time bound. -/
def swapLast : Predicate → Predicate
  | .eq a b c t => .eq a c b t
  | .lt a b c t => .lt a c b t
  | .rem m a b c r h => .rem m a c b r h
  | .conj p q => .conj p.swapLast q.swapLast
  | .disj p q => .disj p.swapLast q.swapLast
  | .neg p => .neg p.swapLast

theorem eval_swapLast (p : Predicate) (q : Nat × Nat × Nat) :
    p.swapLast.eval q = p.eval (q.1,q.2.2,q.2.1) := by
  induction p with
  | eq a b c t => simp [swapLast, eval, AffineQueries.form]; ring_nf; rfl
  | lt a b c t => simp [swapLast, eval, AffineQueries.form]; ring_nf; rfl
  | rem m a b c r h => simp [swapLast, eval, Nat.add_right_comm]
  | conj p r hp hr => simp [swapLast, eval, hp, hr]
  | disj p r hp hr => simp [swapLast, eval, hp, hr]
  | neg p hp => simp [swapLast, eval, hp]

/-- A fixed-modulus address residue uses a finite disjunction. The number of
clauses is a formula constant and is independent of the query fields. -/
def differenceResidue (m : Nat) (hm : 0 < m) (scale offset : Nat) : Predicate :=
  anyFin m (fun r => .conj (.rem m 1 0 0 r hm)
    (.rem m 0 0 1 (scale*r+offset) hm))

theorem eval_differenceResidue (m : Nat) (hm : 0 < m) (scale offset : Nat)
    (q : Nat × Nat × Nat) :
    (differenceResidue m hm scale offset).eval q = true ↔
      q.2.2 % m = (scale*q.1+offset)%m := by
  simp only [differenceResidue, eval_anyFin, eval, Bool.and_eq_true,
    decide_eq_true_eq, one_mul, zero_mul, add_zero, zero_add]
  constructor
  · rintro ⟨r, hr, he⟩
    rw [Nat.mod_eq_of_lt r.isLt] at hr
    rw [he, ← hr]
    simp [Nat.add_mod, Nat.mul_mod]
  · intro h
    refine ⟨⟨q.1%m, Nat.mod_lt _ hm⟩, ?_, ?_⟩
    · simp
    · simpa [Nat.add_mod, Nat.mul_mod] using h

end RV.Extensions.UniformTC0.Routes.Machines.PresburgerPredicates.Predicate
