module

public import Extensions.UniformTC0.Routes.Machines.LengthCountRun

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.LengthCount

theorem inc_encodeNat (n : Nat) :
    inc (Computability.encodeNat n) = Computability.encodeNat (n+1) := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [DyadicSliceDropTransducer.encodeNat_bit b n hn]
    cases b
    · simp only [inc]
      have he : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit]
      rw [he, DyadicSliceDropTransducer.encodeNat_bit true n (by simp)]
    · simp only [inc]
      have he : Nat.bit true n + 1 = Nat.bit false (n+1) := by
        simp [Nat.bit]
        omega
      rw [he, DyadicSliceDropTransducer.encodeNat_bit false (n+1) (by omega), ih]

theorem addLength_encodeNat (input : List Bool) (n : Nat) :
    addLength input (Computability.encodeNat n) =
      Computability.encodeNat (n + input.length) := by
  induction input generalizing n with
  | nil => simp [addLength]
  | cons b input ih =>
    simp only [addLength, List.length_cons]
    rw [inc_encodeNat, ih]
    congr 1
    omega

def run (word : List Bool) :
    EvalsToInTime machine.step
      (initList machine word)
      (some (haltList machine (Computability.encodeNat word.length)))
      (6*(word.length+1)) := by
  rw [init_eq, halt_eq]
  have h := runWords word []
  have he : addLength word [] = Computability.encodeNat word.length := by
    simpa [Computability.encodeNat, Computability.encodeNum] using
      addLength_encodeNat word 0
  rw [he] at h
  simp only [ones] at h
  exact { h with steps_le_m := le_trans h.steps_le_m (by omega) }

def witness : WordLinearWitness id Computability.encodeNat List.length where
  program := program
  coefficient := 6
  coefficient_pos := by omega
  outputCoefficient := 1
  output_length word := by
    rw [Model.encodeNat_length]
    change word.length.size ≤ 1 * (word.length + 1)
    rw [Nat.one_mul]
    apply Nat.size_le.mpr
    have h := Nat.lt_pow_self (n := word.length+1) (a := 2) (by omega)
    omega
  run := run

end RV.Extensions.UniformTC0.Routes.Machines.LengthCount
