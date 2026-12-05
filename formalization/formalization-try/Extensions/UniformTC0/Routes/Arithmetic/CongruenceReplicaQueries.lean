module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaPredicates
public import Extensions.UniformTC0.Routes.Arithmetic.ReplicaCycle
public import Extensions.UniformTC0.Routes.Machines.PresburgerReindex

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaPredicates
open Machines Machines.PresburgerPredicates PowerWeightPredicates

theorem formula_correct (m a p copy : Nat) (hm : 0 < m) (hp : 0 < p)
    (hc : ∀ j, 2 ^ (a+j) % m = 2 ^ (a+j%p) % m)
    (q : Nat × Nat × Nat) :
    (formula m a p copy hm hp).eval q = true ↔
      ∃ i : Nat, q.2.2 = q.1 + m*i+copy ∧ copy < 2 ^ i % m := by
  rw [formula_eval]
  constructor
  · rintro (⟨j,hj,hg⟩ | ⟨r,hr,hg⟩)
    · exact ⟨j,hg,hj⟩
    · obtain ⟨i,hai,hgi,hir⟩ := (replica_cycle_iff m p q.1 q.2.2 a r copy hm hp r.isLt).mp hg
      refine ⟨i,hgi,?_⟩
      have hw := hc (i-a)
      rw [Nat.add_sub_of_le hai, hir] at hw
      simpa only [hw] using hr
  · rintro ⟨i,hg,hi⟩
    by_cases hai : i<a
    · exact Or.inl ⟨⟨i,hai⟩,hi,hg⟩
    · have hai' : a ≤ i := by omega
      let r : Fin p := ⟨(i-a)%p,Nat.mod_lt _ hp⟩
      right
      refine ⟨r,?_,?_⟩
      · have hw := hc (i-a)
        rw [Nat.add_sub_of_le hai'] at hw
        simpa only [r,← hw] using hi
      · exact (replica_cycle_iff m p q.1 q.2.2 a r copy hm hp r.isLt).mpr
          ⟨i,hai',hg,rfl⟩

noncomputable def replicaPredicate (m : Nat) (hm : 0 < m) (copy : Nat) : Predicate :=
  formula m (cycle m hm).start (cycle m hm).period copy hm (cycle m hm).positive

theorem replicaPredicate_correct (m : Nat) (hm : 0 < m) (copy : Nat)
    (q : Nat × Nat × Nat) :
    (replicaPredicate m hm copy).eval q = true ↔
      ∃ i : Nat, q.2.2 = q.1+m*i+copy ∧ copy < 2^i%m :=
  formula_correct m _ _ copy hm (cycle m hm).positive (cycle m hm).reduce q

/-- The active replica rectangle is recognized by a fixed finite query program,
without scanning input-bit positions or dividing a variable gate address. -/
noncomputable def usedReplicaPredicate (m : Nat) (hm : 0 < m) : Predicate :=
  .conj (.lt (-(m+1 : Nat) : Int) 0 1 0)
    (Predicate.anyFin m (fun copy => replicaPredicate m hm copy))

theorem usedReplicaPredicate_correct (m : Nat) (hm : 0 < m)
    (q : Nat × Nat × Nat) :
    (usedReplicaPredicate m hm).eval q = true ↔
      ∃ (i : Fin q.1) (copy : Fin m),
        q.2.2 = q.1+m*i.val+copy.val ∧ copy.val<2^i.val%m := by
  have hlt : (-((m+1 : Nat) : Int) * (q.1 : Int) + (q.2.2 : Int) < 0) ↔
      q.2.2 < q.1 + m*q.1 := by
    have hcast : (q.2.2 : Int) < (q.1 : Int) + (m : Int)*q.1 ↔
        q.2.2 < q.1 + m*q.1 := by norm_cast
    rw [← hcast]
    push_cast
    constructor <;> intro h <;> nlinarith
  simp only [usedReplicaPredicate, Predicate.eval, Bool.and_eq_true,
    decide_eq_true_eq, Predicate.eval_anyFin, replicaPredicate_correct,
    AffineQueries.form, zero_mul, one_mul, add_zero, hlt]
  constructor
  · rintro ⟨hg,copy,i,hgi,hc⟩
    have hmi : m*i < m*q.1 := by omega
    have hi : i < q.1 := (Nat.mul_lt_mul_left hm).mp hmi
    exact ⟨⟨i,hi⟩,copy,hgi,hc⟩
  · rintro ⟨i,copy,hg,hc⟩
    have hrow : m*i.val+copy.val < m*(i.val+1) := by
      have := copy.isLt
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hni : m*(i.val+1) ≤ m*q.1 := Nat.mul_le_mul_left _ i.isLt
    exact ⟨by omega,copy,i,hg,hc⟩

noncomputable def usedReplicaWitness (m : Nat) (hm : 0 < m) :
    BoolLinearWitness NumericQueries.encoding (usedReplicaPredicate m hm).eval :=
  (usedReplicaPredicate m hm).tripleWitness

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaPredicates
