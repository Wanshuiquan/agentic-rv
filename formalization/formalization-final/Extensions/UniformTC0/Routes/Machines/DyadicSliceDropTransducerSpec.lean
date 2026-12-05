module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropArithmetic
public import Extensions.UniformTC0.Routes.Machines.WordLinearWitness

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducer

open Computability

private theorem encodeNum_bit (b : Bool) (m : Num) (h : m = 0 → b = true) :
    Computability.encodeNum (Num.bit b m) = b :: Computability.encodeNum m := by
  cases m with
  | zero =>
    cases b with
    | false => exact (Bool.false_ne_true (h rfl)).elim
    | true => rfl
  | pos p => cases b <;> rfl

theorem encodeNat_bit (b : Bool) (n : Nat) (h : n = 0 → b = true) :
    Computability.encodeNat (Nat.bit b n) = b :: Computability.encodeNat n := by
  unfold Computability.encodeNat
  rw [← Num.ofNat'_eq (Nat.bit b n), Num.ofNat'_bit, Num.ofNat'_eq]
  apply encodeNum_bit
  intro hn
  apply h
  exact Num.of_nat_inj.mp (by simpa using hn)

@[simp] theorem encodeNat_div_two (n : Nat) :
    Computability.encodeNat (n / 2) = (Computability.encodeNat n).tail := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    cases n with
    | zero => cases b <;> rfl
    | succ n =>
      rw [show Nat.bit b (n + 1) / 2 = n + 1 by
        simp only [Nat.bit]
        cases b <;> simp <;> omega]
      rw [encodeNat_bit b (n + 1) (by omega)]
      rfl

/-- Dropping `k` LSB-first canonical bits is exactly division by `2^k`,
including the cases where `k` exceeds the bit length. -/
@[simp] theorem encodeNat_div_pow_two (k n : Nat) :
    Computability.encodeNat (n / 2 ^ k) = (Computability.encodeNat n).drop k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, encodeNat_div_two, ih]
    cases encodeNat n <;> simp [List.drop_succ_cons]

theorem encodeNat_div_pow_two_length_le (k n : Nat) :
    (Computability.encodeNat (n / 2 ^ k)).length ≤ (Computability.encodeNat n).length := by
  rw [encodeNat_div_pow_two]
  simp

/-- The serialized three-field input consumed by the high-slice transducer. -/
def encoding (q : Nat × Nat) : List Bool :=
  NumericQueries.encoding (2 ^ q.1, q.2, 0)

/-- Its canonical numerical output payload, ready to be relayed into another
Boolean-stack machine as an input word. -/
def output (q : Nat × Nat) : List Bool :=
  Computability.encodeNat (q.2 / 2 ^ q.1)

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducer
