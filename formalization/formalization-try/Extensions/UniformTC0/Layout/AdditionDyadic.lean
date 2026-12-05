module

public import Extensions.UniformTC0.Layout.AdditionCircuit
public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

/-!
# Dyadic specialization of the explicit addition DAG

Specializing both operand widths to `2^k - 1` makes the number of columns
exactly `2^k`. Consequently every gate address is a fixed concatenation of a
four-bit tag, two `k`-bit columns, and a two-bit variant. The results here are
arithmetic specifications only; no timed-machine claim is made.
-/

namespace RV.Extensions.UniformTC0.Layout.AdditionDyadic

open AdditionSpec
open RV.Extensions.UniformTC0.Model

noncomputable section

/-- Each operand reserves the last dyadic column for the outgoing carry. -/
def operandWidth (k : Nat) : Nat := capacity k - 1

/-- The specialized indexed addition circuit. -/
def dyadicCircuit (k : Nat) :
    IndexedCircuit (operandWidth k + operandWidth k) :=
  circuit (operandWidth k) (operandWidth k)

@[simp] theorem columns_eq_capacity (k : Nat) :
    columns (operandWidth k) (operandWidth k) = capacity k := by
  simp [columns, operandWidth, Nat.sub_add_cancel (capacity_pos k)]

@[simp] theorem dyadic_gateCount (k : Nat) :
    gateCount (operandWidth k) (operandWidth k) = 2 ^ (6 + 2 * k) := by
  rw [gateCount, columns_eq_capacity]
  simp only [capacity]
  rw [show 64 = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]
  congr 1
  omega

@[simp] theorem dyadicCircuit_gateCount (k : Nat) :
    (dyadicCircuit k).gateCount = 2 ^ (6 + 2 * k) := by
  simp [dyadicCircuit]

/-- In the dyadic case rank is literal mixed-radix bit-field concatenation. -/
theorem rank_val_dyadic (k : Nat)
    (g : Gate (operandWidth k) (operandWidth k)) :
    (AdditionSpec.rank g).val =
      ((g.tag.val * 2 ^ k + g.column.val) * 2 ^ k + g.source.val) * 4 +
        g.variant.val := by
  rw [AdditionSpec.rank_val]
  simp only [columns_eq_capacity, capacity]

/-- Every encoded gate address fits in exactly `6 + 2*k` bits. -/
theorem rank_lt_two_pow (k : Nat)
    (g : Gate (operandWidth k) (operandWidth k)) :
    (AdditionSpec.rank g).val < 2 ^ (6 + 2 * k) := by
  exact (AdditionSpec.rank g).isLt.trans_eq (dyadic_gateCount k)

/-- An operand column embeds into the non-final dyadic columns. -/
def operandColumn {k : Nat} (j : Fin (operandWidth k)) :
    Fin (columns (operandWidth k) (operandWidth k)) :=
  ⟨j.val, j.isLt.trans (by
    rw [columns_eq_capacity]
    exact Nat.sub_lt (capacity_pos k) (by omega))⟩

@[simp] theorem operandColumn_val {k : Nat} (j : Fin (operandWidth k)) :
    (operandColumn j).val = j.val := rfl

/-- The reserved final column has the all-ones `k`-bit address. -/
@[simp] theorem finalColumn_val (k : Nat) :
    (finalColumn (operandWidth k) (operandWidth k)).val = capacity k - 1 := by
  simp [finalColumn, operandWidth]

/-- Left input gates below the final column address the first operand directly. -/
theorem gateKind_left_operand {k : Nat} (j : Fin (operandWidth k)) :
    gateKind (operandWidth k) (operandWidth k)
        (leftGate (operandWidth k) (operandWidth k) (operandColumn j)) =
      .input (j.castAdd (operandWidth k)) := by
  simp [gateKind, leftGate, mkGate, operandColumn]

/-- Right input gates below the final column address the second operand after
one operand-width offset. -/
theorem gateKind_right_operand {k : Nat} (j : Fin (operandWidth k)) :
    gateKind (operandWidth k) (operandWidth k)
        (rightGate (operandWidth k) (operandWidth k) (operandColumn j)) =
      .input (j.natAdd (operandWidth k)) := by
  simp [gateKind, rightGate, mkGate, operandColumn]

/-- The left input at the reserved carry column is canonical zero padding. -/
theorem gateKind_left_final (k : Nat) :
    gateKind (operandWidth k) (operandWidth k)
        (leftGate (operandWidth k) (operandWidth k)
          (finalColumn (operandWidth k) (operandWidth k))) = .const false := by
  simp [gateKind, leftGate, mkGate]
  unfold operandWidth
  omega

/-- The right input at the reserved carry column is canonical zero padding. -/
theorem gateKind_right_final (k : Nat) :
    gateKind (operandWidth k) (operandWidth k)
        (rightGate (operandWidth k) (operandWidth k)
          (finalColumn (operandWidth k) (operandWidth k))) = .const false := by
  simp [gateKind, rightGate, mkGate]
  unfold operandWidth
  omega

/-- Input indices selected by either input tag are within the specialized
circuit's input arity. -/
theorem left_input_index_lt {k : Nat} (j : Fin (operandWidth k)) :
    (j.castAdd (operandWidth k)).val < operandWidth k + operandWidth k :=
  (j.castAdd (operandWidth k)).isLt

theorem right_input_index_lt {k : Nat} (j : Fin (operandWidth k)) :
    (j.natAdd (operandWidth k)).val < operandWidth k + operandWidth k :=
  (j.natAdd (operandWidth k)).isLt

/-- Closed output-gate address formula for any selected sum column. -/
theorem output_rank_val (k : Nat)
    (j : Fin (columns (operandWidth k) (operandWidth k))) :
    (AdditionSpec.rank (outputGate (operandWidth k) (operandWidth k) j)).val =
      ((10 * 2 ^ k + j.val) * 2 ^ k) * 4 := by
  rw [rank_val_dyadic]
  simp [outputGate, mkGate, zeroColumn, zeroVariant]

/-- Address of the default circuit output (the final carry/sum column). -/
theorem circuit_output_val (k : Nat) :
    (dyadicCircuit k).output.val =
      ((10 * 2 ^ k + (2 ^ k - 1)) * 2 ^ k) * 4 := by
  change (AdditionSpec.rank (outputGate (operandWidth k) (operandWidth k)
    (finalColumn (operandWidth k) (operandWidth k)))).val = _
  rw [output_rank_val, finalColumn_val]
  rfl

/-- Decode an in-range numeric gate address into its four arithmetic fields. -/
def gateAt? (k q : Nat) :
    Option (Gate (operandWidth k) (operandWidth k)) :=
  if h : q < 2 ^ (6 + 2 * k) then
    some (AdditionSpec.unrank (Fin.cast (dyadic_gateCount k).symm ⟨q, h⟩))
  else none

@[simp] theorem gateAt?_isSome (k q : Nat) :
    (gateAt? k q).isSome = decide (q < 2 ^ (6 + 2 * k)) := by
  by_cases h : q < 2 ^ (6 + 2 * k) <;> simp [gateAt?, h]

/-- A closed arithmetic truth table for future timed direct-connection work.
The first numeric query field is interpreted as the public dyadic parameter
`k`, rather than as the derived input arity. -/
noncomputable def localAnswer : LocalQuery → Bool := by
  classical
  exact fun query => match query with
  | .gateExists k gate => decide (gate < 2 ^ (6 + 2 * k))
  | .isOutput k gate => decide (gate = (dyadicCircuit k).output.val)
  | .isInput k gate input =>
      match gateAt? k gate with
      | none => false
      | some g => decide (∃ h : input < operandWidth k + operandWidth k,
          gateKind (operandWidth k) (operandWidth k) g = .input ⟨input, h⟩)
  | .isConst k gate value =>
      match gateAt? k gate with
      | none => false
      | some g => decide
          (gateKind (operandWidth k) (operandWidth k) g = .const value)
  | .isNeg k gate =>
      match gateAt? k gate with
      | none => false
      | some g => decide (gateKind (operandWidth k) (operandWidth k) g = .neg)
  | .isThreshold k gate cutoff =>
      match gateAt? k gate with
      | none => false
      | some g => decide
          (gateKind (operandWidth k) (operandWidth k) g = .threshold cutoff)
  | .edge k parent child =>
      match gateAt? k parent, gateAt? k child with
      | some p, some c => decide (Connected ⟨p, c⟩)
      | _, _ => false

@[simp] theorem localAnswer_gateExists (k gate : Nat) :
    localAnswer (.gateExists k gate) = decide (gate < 2 ^ (6 + 2 * k)) := rfl

@[simp] theorem localAnswer_isOutput (k gate : Nat) :
    localAnswer (.isOutput k gate) =
      decide (gate = ((10 * 2 ^ k + (2 ^ k - 1)) * 2 ^ k) * 4) := by
  simp only [localAnswer, circuit_output_val]


end
end RV.Extensions.UniformTC0.Layout.AdditionDyadic
