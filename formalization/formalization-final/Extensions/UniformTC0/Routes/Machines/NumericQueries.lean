module

public import Extensions.UniformTC0.Routes.Machines.TripleQueryComplete

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.NumericQueries

open TripleScanner

@[simp] theorem value_encodePosNum (p : PosNum) :
    AdditionScanner.value (encodePosNum p) = p := by
  induction p with
  | one => simp [encodePosNum, AdditionScanner.value]
  | bit0 p ih => simp [encodePosNum, AdditionScanner.value, ih]; omega
  | bit1 p ih => simp [encodePosNum, AdditionScanner.value, ih]; omega

@[simp] theorem value_encodeNum (n : Num) :
    AdditionScanner.value (encodeNum n) = n := by
  cases n with
  | zero => rfl
  | pos p => exact value_encodePosNum p

@[simp] theorem value_encodeNat (n : Nat) :
    AdditionScanner.value (Computability.encodeNat n) = n := by
  unfold Computability.encodeNat
  rw [value_encodeNum]
  exact Num.to_of_nat n

/-- The same numeric field encoding used by the seven local-query tags. -/
def encoding (q : Nat × Nat × Nat) : List Bool :=
  Model.LocalQuery.encodeField q.1 ++ Model.LocalQuery.encodeField q.2.1 ++
    Model.LocalQuery.encodeField q.2.2

theorem encoding_eq (q : Nat × Nat × Nat) :
    encoding q = TripleQuery.encode (Computability.encodeNat q.1, Computability.encodeNat q.2.1, Computability.encodeNat q.2.2) := rfl

/-- A full serialized-input finite-machine witness for the arithmetic relation
`a+b=c`; the coefficient is independent of all operand values and widths. -/
def additionWitness : BoolLinearWitness encoding
    (fun q => decide (q.1 + q.2.1 = q.2.2)) where
  program := TripleQuery.program AdditionScanner.automaton
  coefficient := 3
  coefficient_pos := by decide
  run q := by
    have h := (TripleQuery.linearWitness AdditionScanner.automaton).run
      (Computability.encodeNat q.1, Computability.encodeNat q.2.1, Computability.encodeNat q.2.2)
    have heq : AdditionScanner.automaton.accept
        (result AdditionScanner.automaton AdditionScanner.automaton.initial
          (Computability.encodeNat q.1) (Computability.encodeNat q.2.1) (Computability.encodeNat q.2.2)) =
        decide (q.1 + q.2.1 = q.2.2) := by
      apply Bool.eq_iff_iff.mpr
      simpa [AdditionScanner.automaton] using
        AdditionScanner.result_correct AdditionScanner.automaton.initial
          (Computability.encodeNat q.1) (Computability.encodeNat q.2.1) (Computability.encodeNat q.2.2)
    change EvalsToInTime (TripleQuery.machine AdditionScanner.automaton).step _ _ _
    simpa only [TripleQuery.linearWitness, heq, ← encoding_eq] using h

theorem addition_computableInLinearQueryTime :
    Model.ComputableInLinearQueryTime encoding
      (fun q => decide (q.1 + q.2.1 = q.2.2)) :=
  additionWitness.computableInLinearQueryTime

end RV.Extensions.UniformTC0.Routes.Machines.NumericQueries
