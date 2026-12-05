module

public import Extensions.Structured.Encoding
public import Extensions.Route3.Circuits

@[expose] public section

/-! A tagged fixed-position serialization. Tags are compile-time positions;
they are not supplied by the input. Every numeric bit is an ordinary sign or
binary magnitude bit. Query selection uses the one-hot query field. -/
namespace RV.Extensions.Structured

/-- One sign wire and two width-N binary magnitude blocks. -/
abbrev RatWire (N : Nat) := Unit ⊕ (Fin N ⊕ Fin N)

/-- All physical numeric cells: timestamps, row coordinates, free values. -/
abbrev RatCell (σ : Vocabulary) (n N : Nat) :=
  Fin N ⊕ ((Σ r : σ.Rel, Fin N × Fin N × Fin (σ.arity r)) ⊕ Fin n)

/-- Logical numeric references also include the selected query time. -/
abbrev ValueRef (σ : Vocabulary) (n N : Nat) := RatCell σ n N ⊕ Unit

/-- Mask, numeric, row-presence, and query-selector input positions. -/
abbrev Wire (σ : Vocabulary) (n N : Nat) :=
  Fin N ⊕ ((RatCell σ n N × RatWire N) ⊕ ((Σ r : σ.Rel, Fin N × Fin N) ⊕ Fin N))

def rationalBit {N : Nat} (q : BinaryRat) : RatWire N → Bool
  | .inl _ => decide (q.numerator < 0)
  | .inr (.inl i) => q.numerator.natAbs.testBit i
  | .inr (.inr i) => q.denominator.testBit i

namespace FixedInput

variable {σ : Vocabulary} {n N : Nat}

def cell (x : FixedInput σ n N) : RatCell σ n N → BinaryRat
  | .inl i => x.time i
  | .inr (.inl ⟨r, i, j, k⟩) => x.row i r j k
  | .inr (.inr v) => x.valuation v

def refRat (x : FixedInput σ n N) : ValueRef σ n N → BinaryRat
  | .inl c => x.cell c
  | .inr _ => x.time x.query

noncomputable def refValue (x : FixedInput σ n N) (r : ValueRef σ n N) : ℝ :=
  (x.refRat r).value

def wireValue (x : FixedInput σ n N) : Wire σ n N → Bool
  | .inl i => x.timeActive i
  | .inr (.inl (c, b)) => rationalBit (x.cell c) b
  | .inr (.inr (.inl ⟨r, i, j⟩)) => x.rowActive i r j
  | .inr (.inr (.inr i)) => decide (i = x.query)

/-- Dense binary vector indexed by a fixed enumeration of wire tags. -/
noncomputable def wireBits (x : FixedInput σ n N) :
    Fin (Fintype.card (Wire σ n N)) → Bool :=
  fun i => x.wireValue ((Fintype.equivFin (Wire σ n N)).symm i)

/-- This is a serialization of raw fields, independent of the query formula. -/
noncomputable def wireEncode (x : FixedInput σ n N) : List Bool :=
  List.ofFn x.wireBits

@[simp] theorem wireEncode_length (x : FixedInput σ n N) :
    x.wireEncode.length = Fintype.card (Wire σ n N) := by
  simp [wireEncode]

@[simp] theorem wireBits_at_tag (x : FixedInput σ n N) (w : Wire σ n N) :
    x.wireBits (Fintype.equivFin (Wire σ n N) w) = x.wireValue w := by
  simp [wireBits]

end FixedInput

open ThresholdCircuit

/-- Read one statically chosen physical wire. -/
noncomputable def inputWire {σ : Vocabulary} {n N : Nat} (w : Wire σ n N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  .input (Fintype.equivFin (Wire σ n N) w)

@[simp] theorem eval_inputWire {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) (w : Wire σ n N) :
    (inputWire w).eval x.wireBits = x.wireValue w := by
  simp [inputWire, ThresholdCircuit.eval]

/-- Numeric references use raw field wires; query time is a parallel one-hot
selection. The circuit has no semantic oracle. -/
noncomputable def refBitCircuit {σ : Vocabulary} {n N : Nat}
    (r : ValueRef σ n N) (b : RatWire N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  match r with
  | .inl c => inputWire (.inr (.inl (c, b)))
  | .inr _ => orMany (fun i : Fin N =>
      and2 (inputWire (.inr (.inr (.inr i))))
        (inputWire (.inr (.inl (.inl i, b)))))

@[simp] theorem eval_refBitCircuit {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) (r : ValueRef σ n N) (b : RatWire N) :
    (refBitCircuit r b).eval x.wireBits = true ↔
      rationalBit (x.refRat r) b = true := by
  cases r with
  | inl c => simp [refBitCircuit, FixedInput.wireValue, FixedInput.refRat]
  | inr u =>
    simp only [refBitCircuit, eval_orMany, eval_and2, eval_inputWire,
      FixedInput.wireValue, decide_eq_true_eq, FixedInput.refRat, FixedInput.cell]
    simp

theorem depth_refBitCircuit_le {σ : Vocabulary} {n N : Nat}
    (r : ValueRef σ n N) (b : RatWire N) :
    (refBitCircuit r b).depth ≤ 2 := by
  cases r with
  | inl c => simp [refBitCircuit, inputWire, ThresholdCircuit.depth]
  | inr u =>
    rw [refBitCircuit, depth_orMany]
    have hh : ∀ i : Fin N,
        (and2 (inputWire (σ := σ) (n := n) (.inr (.inr (.inr i))))
          (inputWire (.inr (.inl (.inl i, b))))).depth ≤ 1 := by
      intro i
      exact (depth_and2_le _ _).trans (by simp [inputWire, ThresholdCircuit.depth])
    have := Finset.sup_le (s := Finset.univ) (fun i _ => hh i)
    omega

theorem size_refBitCircuit_le {σ : Vocabulary} {n N : Nat}
    (r : ValueRef σ n N) (b : RatWire N) :
    (refBitCircuit r b).size ≤ 1 + 3 * N := by
  cases r with
  | inl c => simp [refBitCircuit, inputWire, ThresholdCircuit.size]
  | inr u =>
    simp [refBitCircuit, size_orMany, size_and2, inputWire,
      ThresholdCircuit.size, Nat.mul_comm]

/-- The tagged layout has precisely the same bit count as the rectangular
layout, although the two fixed wire enumerations may differ. -/
theorem wire_card_eq_encodedWidth (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n N : Nat) :
    Fintype.card (Wire σ n N) = FixedInput.encodedWidth order n N := by
  simp only [Wire, RatCell, RatWire, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit]
  simp only [FixedInput.encodedWidth, FixedInput.timeWidth, FixedInput.rowWidth, ratWidth]
  rw [Equiv.sum_comp order (fun r => N * (1 + σ.arity r * (1 + 2*N)))]
  simp only [Nat.mul_add, Nat.add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

end RV.Extensions.Structured
