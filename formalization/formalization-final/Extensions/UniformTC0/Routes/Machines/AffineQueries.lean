module

public import Extensions.UniformTC0.Routes.Machines.AffineScanner

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.AffineQueries

open TripleScanner
open AffineScanner

noncomputable section

/-- The integer affine form evaluated on the three natural-number fields. -/
def form (a b c : Int) (q : Nat × Nat × Nat) : Int :=
  a * (q.1 : Int) + b * (q.2.1 : Int) + c * (q.2.2 : Int)

/-- A concrete serialized finite-machine witness for a fixed affine equality.
The coefficient three is inherited from the three-field parser and scanner. -/
def eqWitness (a b c t : Int) :
    BoolLinearWitness NumericQueries.encoding
      (fun q => decide (form a b c q = t)) where
  program := TripleQuery.program (eqAutomaton a b c t)
  coefficient := 3
  coefficient_pos := by decide
  run q := by
    have h := (TripleQuery.linearWitness (eqAutomaton a b c t)).run
      (Computability.encodeNat q.1, Computability.encodeNat q.2.1,
        Computability.encodeNat q.2.2)
    have heq : (eqAutomaton a b c t).accept
        (result (eqAutomaton a b c t) (eqAutomaton a b c t).initial
          (Computability.encodeNat q.1) (Computability.encodeNat q.2.1)
          (Computability.encodeNat q.2.2)) =
        decide (form a b c q = t) := by
      apply Bool.eq_iff_iff.mpr
      rw [eq_initial_correct]
      simp only [NumericQueries.value_encodeNat, form]
      exact ⟨decide_eq_true, of_decide_eq_true⟩
    rw [heq] at h
    change EvalsToInTime (TripleQuery.machine (eqAutomaton a b c t)).step _ _ _
    simpa only [TripleQuery.linearWitness, ← NumericQueries.encoding_eq] using h

theorem eq_computableInLinearQueryTime (a b c t : Int) :
    Model.ComputableInLinearQueryTime NumericQueries.encoding
      (fun q => decide (form a b c q = t)) :=
  (eqWitness a b c t).computableInLinearQueryTime

/-- A concrete serialized finite-machine witness for a fixed strict affine
inequality.  Floor division in the finite scanner preserves the sign test. -/
def ltWitness (a b c t : Int) :
    BoolLinearWitness NumericQueries.encoding
      (fun q => decide (form a b c q < t)) where
  program := TripleQuery.program (ltAutomaton a b c t)
  coefficient := 3
  coefficient_pos := by decide
  run q := by
    have h := (TripleQuery.linearWitness (ltAutomaton a b c t)).run
      (Computability.encodeNat q.1, Computability.encodeNat q.2.1,
        Computability.encodeNat q.2.2)
    have heq : (ltAutomaton a b c t).accept
        (result (ltAutomaton a b c t) (ltAutomaton a b c t).initial
          (Computability.encodeNat q.1) (Computability.encodeNat q.2.1)
          (Computability.encodeNat q.2.2)) =
        decide (form a b c q < t) := by
      apply Bool.eq_iff_iff.mpr
      rw [lt_initial_correct]
      simp only [NumericQueries.value_encodeNat, form]
      exact ⟨decide_eq_true, of_decide_eq_true⟩
    rw [heq] at h
    change EvalsToInTime (TripleQuery.machine (ltAutomaton a b c t)).step _ _ _
    simpa only [TripleQuery.linearWitness, ← NumericQueries.encoding_eq] using h

theorem lt_computableInLinearQueryTime (a b c t : Int) :
    Model.ComputableInLinearQueryTime NumericQueries.encoding
      (fun q => decide (form a b c q < t)) :=
  (ltWitness a b c t).computableInLinearQueryTime

end

end RV.Extensions.UniformTC0.Routes.Machines.AffineQueries
