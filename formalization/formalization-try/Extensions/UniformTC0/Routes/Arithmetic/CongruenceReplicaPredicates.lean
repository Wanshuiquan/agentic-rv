module

public import Extensions.UniformTC0.Routes.Arithmetic.PowerWeightQueries

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaPredicates
open Machines Machines.PresburgerPredicates PowerWeightPredicates

/-- Static finite clauses for the replica at offset `copy` in each modulus-wide
row. The variable address is the third query field and the input length is the
first. No division or exponential operation occurs in the query program. -/
def formula (m a p copy : Nat) (hm : 0 < m) (hp : 0 < p) : Predicate :=
  .disj
    (Predicate.anyFin a (fun j => Predicate.when (decide (copy < 2 ^ j.val % m))
      (.eq (-1) 0 1 (m*j.val+copy))))
    (Predicate.anyFin p (fun r =>
      Predicate.when (decide (copy < 2 ^ (a+r.val) % m))
        (.conj (.neg (.lt (-1) 0 1 (m*a+copy)))
          (.rem (m*p) (m*p-1) 0 1 (copy+m*(a+r.val)) (Nat.mul_pos hm hp)))))

theorem formula_eval (m a p copy : Nat) (hm : 0 < m) (hp : 0 < p)
    (q : Nat × Nat × Nat) :
    (formula m a p copy hm hp).eval q = true ↔
      (∃ j : Fin a, copy < 2 ^ j.val % m ∧ q.2.2 = q.1 + m*j.val + copy) ∨
      (∃ r : Fin p, copy < 2 ^ (a+r.val) % m ∧
        q.1 + m*a + copy ≤ q.2.2 ∧
        ((m*p-1)*q.1+q.2.2) % (m*p) = (copy+m*(a+r.val)) % (m*p)) := by
  have eq_shift (t : Nat) : -(q.1 : Int) + (q.2.2 : Int) = (t : Int) ↔
      q.2.2 = q.1 + t := by omega
  have le_shift (t : Nat) : (t : Int) ≤ -(q.1 : Int) + (q.2.2 : Int) ↔
      q.1 + t ≤ q.2.2 := by omega
  simp only [formula, Predicate.eval, Bool.or_eq_true, Predicate.eval_anyFin,
    Predicate.eval_when, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not, not_lt]
  simp only [AffineQueries.form, neg_one_mul, zero_mul, one_mul, add_zero,
    zero_add, eq_shift, le_shift, Nat.add_assoc]
  simp only [← Nat.cast_mul, ← Nat.cast_add, Bool.not_eq_true_eq_eq_false,
    decide_eq_false_iff_not, not_lt, eq_shift, le_shift, Nat.add_assoc]

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaPredicates
