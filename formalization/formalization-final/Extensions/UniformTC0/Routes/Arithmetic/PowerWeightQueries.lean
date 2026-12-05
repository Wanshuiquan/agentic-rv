module

public import Extensions.UniformTC0.Routes.Arithmetic.PowerPeriodicity

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.PowerWeightPredicates
open Machines Machines.PresburgerPredicates

/-- A cycle depends only on the formula-fixed modulus, never on the input or
on the gate address supplied to the query machine. -/
structure Cycle (modulus : Nat) where
  start : Nat
  period : Nat
  positive : 0 < period
  reduce : ∀ j : Nat,
    2 ^ (start + j) % modulus = 2 ^ (start + j % period) % modulus

theorem cycle_nonempty (modulus : Nat) (hm : 0 < modulus) :
    Nonempty (Cycle modulus) := by
  obtain ⟨a, p, hp, hc⟩ := exists_power_cycle modulus hm
  exact ⟨⟨a, p, hp, power_cycle_remainder modulus a p hp hc⟩⟩

noncomputable def cycle (modulus : Nat) (hm : 0 < modulus) : Cycle modulus :=
  Classical.choice (cycle_nonempty modulus hm)

noncomputable def weightPredicate (modulus : Nat) (hm : 0 < modulus)
    (cutoff : Nat) : Predicate :=
  formula modulus (cycle modulus hm).start (cycle modulus hm).period cutoff
    (cycle modulus hm).positive

theorem weightPredicate_correct (modulus : Nat) (hm : 0 < modulus)
    (cutoff : Nat) (q : Nat × Nat × Nat) :
    (weightPredicate modulus hm cutoff).eval q = decide (cutoff < 2 ^ q.2.2 % modulus) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [weightPredicate, decide_eq_true_eq] using formula_correct modulus (cycle modulus hm).start (cycle modulus hm).period
    cutoff (cycle modulus hm).positive (cycle modulus hm).reduce q

/-- An actual serialized three-field machine tests a fixed-modulus replicated
weight. It has no arithmetic power instruction and no period oracle: its finite
program is assembled from the fixed affine/congruence clauses above. -/
noncomputable def weightWitness (modulus : Nat) (hm : 0 < modulus)
    (cutoff : Nat) : BoolLinearWitness NumericQueries.encoding
      (fun q => decide (cutoff < 2 ^ q.2.2 % modulus)) :=
  (weightPredicate modulus hm cutoff).tripleWitness.congr
    (weightPredicate_correct modulus hm cutoff)

theorem weight_computableInLinearQueryTime (modulus : Nat) (hm : 0 < modulus)
    (cutoff : Nat) : Model.ComputableInLinearQueryTime NumericQueries.encoding
      (fun q => decide (cutoff < 2 ^ q.2.2 % modulus)) :=
  (weightWitness modulus hm cutoff).computableInLinearQueryTime

end RV.Extensions.UniformTC0.Routes.Arithmetic.PowerWeightPredicates
