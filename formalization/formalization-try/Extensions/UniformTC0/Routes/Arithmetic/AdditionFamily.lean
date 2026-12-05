module

public import Extensions.UniformTC0.Layout.AdditionEvaluation
public import Extensions.UniformTC0.Layout.AdditionDyadic
public import Extensions.UniformTC0.Model.BinaryDirectConnection
public import Extensions.UniformTC0.Routes.Totalization.WidthFamily

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open IndexedCircuit
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

/-- A selected output port of one shared addition DAG.  The family parameter is
the actual input length queried by `LocalQuery`.  At the unique valid length
`a+b` it is the selected-port adder; every other length is a real false
circuit. -/
def additionBitFamily (a b : Nat) (j : Fin (columns a b)) (n : Nat) :
    IndexedCircuit n :=
  if h : n = a + b then h ▸ circuitAt a b j else constantCircuit n false

@[simp] theorem additionBitFamily_valid (a b : Nat) (j : Fin (columns a b)) :
    additionBitFamily a b j (a + b) = circuitAt a b j := by
  simp [additionBitFamily]

@[simp] theorem additionBitFamily_invalid (a b : Nat) (j : Fin (columns a b))
    (n : Nat) (h : n ≠ a + b) :
    additionBitFamily a b j n = constantCircuit n false := by
  simp [additionBitFamily, h]

@[simp] theorem additionBitFamily_wellFormed (a b : Nat)
    (j : Fin (columns a b)) (n : Nat) :
    (additionBitFamily a b j n).WellFormed := by
  by_cases h : n = a + b
  · subst n
    simp
  · simp [additionBitFamily, h]

@[simp] theorem additionBitFamily_depthAtMost (a b : Nat)
    (j : Fin (columns a b)) (n : Nat) :
    (additionBitFamily a b j n).DepthAtMost 15 := by
  by_cases h : n = a + b
  · subst n
    simp
  · simp [additionBitFamily, h]

/-- Every selected port retains the single quadratic shared DAG. -/
theorem additionBitFamily_gateCount_le (a b : Nat)
    (j : Fin (columns a b)) (n : Nat) :
    (additionBitFamily a b j n).gateCount ≤ 256 * (n + 1) ^ 2 := by
  by_cases h : n = a + b
  · subst n
    simpa using gateCount_le_quadratic a b
  · rw [additionBitFamily_invalid a b j n h]
    have : 1 ≤ 256 * (n + 1) ^ 2 := by nlinarith [show 1 ≤ n + 1 by omega]
    simpa [constantCircuit] using this

/-- At its represented length, a selected port computes exactly its sum bit. -/
@[simp] theorem additionBitFamily_output_eq_boolSumBit (a b : Nat)
    (j : Fin (columns a b)) (input : Fin (a + b) → Bool) :
    (additionBitFamily a b j (a + b)).evaluation input
        (additionBitFamily a b j (a + b)).output =
      RV.Extensions.UniformTC0.Layout.AdditionArithmetic.boolSumBit
        (leftWord a b input) (rightWord a b input) j.val := by
  rw [additionBitFamily_valid]
  exact circuitAt_output_eq_boolSumBit a b input j

/-- Reading every selected port preserves sharing and reconstructs the exact
binary sum. -/
theorem additionBitFamily_allOutputs_binaryValue (a b : Nat)
    (input : Fin (a + b) → Bool) :
    Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) =>
          (additionBitFamily a b j (a + b)).evaluation input
            (additionBitFamily a b j (a + b)).output) =
      Structured.Arithmetic.binaryValue
          (fun j : Fin a => input (j.castAdd b)) +
        Structured.Arithmetic.binaryValue
          (fun j : Fin b => input (j.natAdd a)) := by
  calc
    Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) =>
          (additionBitFamily a b j (a + b)).evaluation input
            (additionBitFamily a b j (a + b)).output) =
      Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) =>
          (circuitAt a b j).evaluation input (circuitAt a b j).output) := by
            congr 1
            funext j
            rw [additionBitFamily_valid]
    _ = _ := allOutputs_binaryValue a b input

/-- All selected ports are views of the same circuit kinds. -/
theorem additionPorts_kind_shared (a b : Nat) (j k : Fin (columns a b)) :
    (circuitAt a b j).kind = (circuitAt a b k).kind := by
  rfl

/-- All selected ports are views of the same circuit edges. -/
theorem additionPorts_edge_shared (a b : Nat) (j k : Fin (columns a b)) :
    (circuitAt a b j).edge = (circuitAt a b k).edge := by
  rfl

/-- The standard seven-way direct-connection truth table, now indexed by the
actual input length. -/
def additionLocalAnswer (a b : Nat) (j : Fin (columns a b)) : LocalQuery → Bool :=
  Model.localAnswer (additionBitFamily a b j)

@[simp] theorem additionLocalAnswer_gateExists (a b : Nat) (j : Fin (columns a b))
    (n gate : Nat) :
    additionLocalAnswer a b j (.gateExists n gate) =
      decide (gate < (additionBitFamily a b j n).gateCount) := rfl

@[simp] theorem additionLocalAnswer_isOutput (a b : Nat) (j : Fin (columns a b))
    (n gate : Nat) :
    additionLocalAnswer a b j (.isOutput n gate) =
      decide (∃ h : gate < (additionBitFamily a b j n).gateCount,
        (⟨gate, h⟩ : Fin (additionBitFamily a b j n).gateCount) =
          (additionBitFamily a b j n).output) := rfl

@[simp] theorem additionLocalAnswer_isInput (a b : Nat) (j : Fin (columns a b))
    (n gate input : Nat) :
    additionLocalAnswer a b j (.isInput n gate input) =
      decide (∃ hg : gate < (additionBitFamily a b j n).gateCount,
        ∃ hi : input < n,
          (additionBitFamily a b j n).kind ⟨gate, hg⟩ = .input ⟨input, hi⟩) := rfl

@[simp] theorem additionLocalAnswer_isConst (a b : Nat) (j : Fin (columns a b))
    (n gate : Nat) (value : Bool) :
    additionLocalAnswer a b j (.isConst n gate value) =
      decide (∃ h : gate < (additionBitFamily a b j n).gateCount,
        (additionBitFamily a b j n).kind ⟨gate, h⟩ = .const value) := rfl

@[simp] theorem additionLocalAnswer_isNeg (a b : Nat) (j : Fin (columns a b))
    (n gate : Nat) :
    additionLocalAnswer a b j (.isNeg n gate) =
      decide (∃ h : gate < (additionBitFamily a b j n).gateCount,
        (additionBitFamily a b j n).kind ⟨gate, h⟩ = .neg) := rfl

@[simp] theorem additionLocalAnswer_isThreshold (a b : Nat) (j : Fin (columns a b))
    (n gate cutoff : Nat) :
    additionLocalAnswer a b j (.isThreshold n gate cutoff) =
      decide (∃ h : gate < (additionBitFamily a b j n).gateCount,
        (additionBitFamily a b j n).kind ⟨gate, h⟩ = .threshold cutoff) := rfl

@[simp] theorem additionLocalAnswer_edge (a b : Nat) (j : Fin (columns a b))
    (n parent child : Nat) :
    additionLocalAnswer a b j (.edge n parent child) =
      decide (∃ hp : parent < (additionBitFamily a b j n).gateCount,
        ∃ hc : child < (additionBitFamily a b j n).gateCount,
          (additionBitFamily a b j n).edge ⟨parent, hp⟩ ⟨child, hc⟩ = true) := rfl

end

end RV.Extensions.UniformTC0.Routes.Arithmetic

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Layout
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open RV.Extensions.UniformTC0.Routes.Totalization
open IndexedCircuit

noncomputable section

/-- Actual combined input width of the level-`k` dyadic adder. -/
def dyadicInputWidth (k : Nat) : Nat :=
  AdditionDyadic.operandWidth k + AdditionDyadic.operandWidth k

/-- Recover the dyadic exponent from the actual combined input length. -/
def dyadicExponent (n : Nat) : Nat := Nat.log2 (n / 2 + 1)

@[simp] theorem dyadicExponent_valid (k : Nat) :
    dyadicExponent (dyadicInputWidth k) = k := by
  unfold dyadicExponent dyadicInputWidth
  rw [show AdditionDyadic.operandWidth k + AdditionDyadic.operandWidth k =
    AdditionDyadic.operandWidth k * 2 by omega]
  rw [Nat.mul_div_left _ (by omega)]
  unfold AdditionDyadic.operandWidth
  rw [Nat.sub_add_cancel (capacity_pos k)]
  exact Nat.log2_two_pow

/-- One selected output of the dyadic shared adder. An out-of-range port is an
actual false circuit with the same input arity. -/
def dyadicPortCircuit (k column : Nat) :
    IndexedCircuit (AdditionDyadic.operandWidth k + AdditionDyadic.operandWidth k) :=
  if hcolumn : column < capacity k then
    circuitAt (AdditionDyadic.operandWidth k) (AdditionDyadic.operandWidth k)
      ⟨column, by simpa using hcolumn⟩
  else constantCircuit _ false

@[simp] theorem dyadicPortCircuit_valid (k column : Nat)
    (hcolumn : column < capacity k) :
    dyadicPortCircuit k column =
      circuitAt (AdditionDyadic.operandWidth k) (AdditionDyadic.operandWidth k)
        ⟨column, by simpa using hcolumn⟩ := by
  unfold dyadicPortCircuit
  rw [dite_eq_left hcolumn]

@[simp] theorem dyadicPortCircuit_invalid (k column : Nat)
    (hcolumn : ¬column < capacity k) :
    dyadicPortCircuit k column = constantCircuit _ false := by
  simp [dyadicPortCircuit, hcolumn]

@[simp] theorem dyadicPortCircuit_wellFormed (k column : Nat) :
    (dyadicPortCircuit k column).WellFormed := by
  unfold dyadicPortCircuit
  split
  · exact circuitAt_wellFormed _ _ _
  · exact constantCircuit_wellFormed _ _

@[simp] theorem dyadicPortCircuit_depthAtMost (k column : Nat) :
    (dyadicPortCircuit k column).DepthAtMost 15 := by
  unfold dyadicPortCircuit
  split
  · exact circuitAt_depthAtMost _ _ _
  · exact constantCircuit_depth _ _ _

@[simp] theorem dyadicExponent_inputWidth (k : Nat) :
    dyadicExponent (dyadicInputWidth k) = k := dyadicExponent_valid k

/-- The real growing-width family. Its index is the actual input length `n`.
Exactly lengths `2*(2^k-1)` select a dyadic adder; all other lengths select a
one-gate false circuit. -/
def dyadicAdditionBitFamily (column : Nat) : (n : Nat) → IndexedCircuit n :=
  selectFamily dyadicInputWidth dyadicExponent (fun k => dyadicPortCircuit k column)

@[simp] theorem dyadicAdditionBitFamily_valid (k column : Nat) :
    dyadicAdditionBitFamily column (dyadicInputWidth k) =
      dyadicPortCircuit k column := by
  exact selectFamily_valid dyadicInputWidth dyadicExponent dyadicExponent_inputWidth
    (fun k => dyadicPortCircuit k column) k

@[simp] theorem dyadicAdditionBitFamily_invalid (column n : Nat)
    (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionBitFamily column n = constantCircuit n false := by
  exact selectFamily_invalid dyadicInputWidth dyadicExponent
    (fun k => dyadicPortCircuit k column) n hlength

@[simp] theorem dyadicAdditionBitFamily_wellFormed (column n : Nat) :
    (dyadicAdditionBitFamily column n).WellFormed :=
  selectFamily_wellFormed dyadicInputWidth dyadicExponent
    (fun k => dyadicPortCircuit k column) (fun k => dyadicPortCircuit_wellFormed k column) n

@[simp] theorem dyadicAdditionBitFamily_depthAtMost (column n : Nat) :
    (dyadicAdditionBitFamily column n).DepthAtMost 15 :=
  selectFamily_depth dyadicInputWidth dyadicExponent
    (fun k => dyadicPortCircuit k column) 15
    (fun k => dyadicPortCircuit_depthAtMost k column) n

private theorem dyadicPortCircuit_gateCount_le (column k : Nat) :
    (dyadicPortCircuit k column).gateCount ≤
      256 * (dyadicInputWidth k + 1) ^ 2 := by
  by_cases hcolumn : column < capacity k
  · rw [dyadicPortCircuit_valid _ _ hcolumn]
    simpa [dyadicInputWidth] using gateCount_le_quadratic
      (AdditionDyadic.operandWidth k) (AdditionDyadic.operandWidth k)
  · rw [dyadicPortCircuit_invalid _ _ hcolumn]
    simp [constantCircuit]
    nlinarith [show 1 ≤ dyadicInputWidth k + 1 by omega]

/-- The actual-length family has a uniform quadratic gate bound. -/
theorem dyadicAdditionBitFamily_gateCount_le (column n : Nat) :
    (dyadicAdditionBitFamily column n).gateCount ≤ 256 * (n + 1) ^ 2 := by
  exact selectFamily_size dyadicInputWidth dyadicExponent
    (fun k => dyadicPortCircuit k column) 256 2 (by omega)
    (dyadicPortCircuit_gateCount_le column) n

/-- Exact selected-bit semantics at every represented dyadic input length. -/
theorem dyadicAdditionBitFamily_output_eq_boolSumBit (k column : Nat)
    (hcolumn : column < capacity k)
    (input : Fin (dyadicInputWidth k) → Bool) :
    (dyadicAdditionBitFamily column (dyadicInputWidth k)).evaluation input
        (dyadicAdditionBitFamily column (dyadicInputWidth k)).output =
      AdditionArithmetic.boolSumBit
        (leftWord (AdditionDyadic.operandWidth k) (AdditionDyadic.operandWidth k) input)
        (rightWord (AdditionDyadic.operandWidth k) (AdditionDyadic.operandWidth k) input)
        column := by
  rw [dyadicAdditionBitFamily_valid, dyadicPortCircuit_valid _ _ hcolumn]
  exact circuitAt_output_eq_boolSumBit _ _ input
    ⟨column, by simpa using hcolumn⟩

private theorem binaryValue_cast {n m : Nat} (h : n = m) (x : Fin n → Bool) :
    Structured.Arithmetic.binaryValue (fun i : Fin m => x (Fin.cast h.symm i)) =
      Structured.Arithmetic.binaryValue x := by
  subst m
  rfl

/-- Every output of the growing dyadic family is a port of one shared DAG and
together the ports decode to exact binary addition. -/
theorem dyadicAdditionBitFamily_allOutputs_binaryValue (k : Nat)
    (input : Fin (dyadicInputWidth k) → Bool) :
    Structured.Arithmetic.binaryValue
        (fun j : Fin (capacity k) =>
          (dyadicAdditionBitFamily j.val (dyadicInputWidth k)).evaluation input
            (dyadicAdditionBitFamily j.val (dyadicInputWidth k)).output) =
      Structured.Arithmetic.binaryValue
          (fun j : Fin (AdditionDyadic.operandWidth k) =>
            input (j.castAdd (AdditionDyadic.operandWidth k))) +
        Structured.Arithmetic.binaryValue
          (fun j : Fin (AdditionDyadic.operandWidth k) =>
            input (j.natAdd (AdditionDyadic.operandWidth k))) := by
  let w := AdditionDyadic.operandWidth k
  have hcolumns : columns w w = capacity k :=
    AdditionDyadic.columns_eq_capacity k
  let port : Fin (capacity k) → Fin (columns w w) :=
    fun j => Fin.cast hcolumns.symm j
  calc
    Structured.Arithmetic.binaryValue
        (fun j : Fin (capacity k) =>
          (dyadicAdditionBitFamily j.val (dyadicInputWidth k)).evaluation input
            (dyadicAdditionBitFamily j.val (dyadicInputWidth k)).output) =
      Structured.Arithmetic.binaryValue
        (fun j : Fin (capacity k) =>
          (circuitAt w w (port j)).evaluation input (circuitAt w w (port j)).output) := by
            congr 1
            funext j
            rw [dyadicAdditionBitFamily_valid,
              dyadicPortCircuit_valid k j.val j.isLt]
            rfl
    _ = Structured.Arithmetic.binaryValue
        (fun j : Fin (columns w w) =>
          (circuitAt w w j).evaluation input (circuitAt w w j).output) := by
            let values : Fin (columns w w) → Bool := fun j =>
              (circuitAt w w j).evaluation input (circuitAt w w j).output
            change Structured.Arithmetic.binaryValue
                (fun j : Fin (capacity k) => values (Fin.cast hcolumns.symm j)) =
              Structured.Arithmetic.binaryValue values
            exact binaryValue_cast hcolumns values
    _ = _ := allOutputs_binaryValue w w input

/-- Seven-way direct-connection table for the real actual-length dyadic family. -/
def dyadicAdditionLocalAnswer (column : Nat) : LocalQuery → Bool :=
  Model.localAnswer (dyadicAdditionBitFamily column)

/-- The complete local table is the recovered dyadic port table exactly at a
represented input length, and the structural table of the real one-gate false
circuit at every other length. -/
theorem dyadicAdditionLocalAnswer_select (column : Nat) (q : LocalQuery) :
    dyadicAdditionLocalAnswer column q =
      if dyadicInputWidth (dyadicExponent (queryLength q)) = queryLength q then
        answerAt (dyadicPortCircuit (dyadicExponent (queryLength q)) column) q
      else constantLocalAnswer false q := by
  exact localAnswer_selectFamily dyadicInputWidth dyadicExponent
    (fun k => dyadicPortCircuit k column) q

@[simp] theorem dyadicAdditionLocalAnswer_gateExists (column n gate : Nat) :
    dyadicAdditionLocalAnswer column (.gateExists n gate) =
      decide (gate < (dyadicAdditionBitFamily column n).gateCount) := rfl

@[simp] theorem dyadicAdditionLocalAnswer_isOutput (column n gate : Nat) :
    dyadicAdditionLocalAnswer column (.isOutput n gate) =
      decide (∃ h : gate < (dyadicAdditionBitFamily column n).gateCount,
        (⟨gate, h⟩ : Fin (dyadicAdditionBitFamily column n).gateCount) =
          (dyadicAdditionBitFamily column n).output) := rfl

@[simp] theorem dyadicAdditionLocalAnswer_isInput (column n gate input : Nat) :
    dyadicAdditionLocalAnswer column (.isInput n gate input) =
      decide (∃ hg : gate < (dyadicAdditionBitFamily column n).gateCount,
        ∃ hi : input < n,
          (dyadicAdditionBitFamily column n).kind ⟨gate, hg⟩ = .input ⟨input, hi⟩) := rfl

@[simp] theorem dyadicAdditionLocalAnswer_isConst (column n gate : Nat) (value : Bool) :
    dyadicAdditionLocalAnswer column (.isConst n gate value) =
      decide (∃ h : gate < (dyadicAdditionBitFamily column n).gateCount,
        (dyadicAdditionBitFamily column n).kind ⟨gate, h⟩ = .const value) := rfl

@[simp] theorem dyadicAdditionLocalAnswer_isNeg (column n gate : Nat) :
    dyadicAdditionLocalAnswer column (.isNeg n gate) =
      decide (∃ h : gate < (dyadicAdditionBitFamily column n).gateCount,
        (dyadicAdditionBitFamily column n).kind ⟨gate, h⟩ = .neg) := rfl

@[simp] theorem dyadicAdditionLocalAnswer_isThreshold (column n gate cutoff : Nat) :
    dyadicAdditionLocalAnswer column (.isThreshold n gate cutoff) =
      decide (∃ h : gate < (dyadicAdditionBitFamily column n).gateCount,
        (dyadicAdditionBitFamily column n).kind ⟨gate, h⟩ = .threshold cutoff) := rfl

@[simp] theorem dyadicAdditionLocalAnswer_edge (column n parent child : Nat) :
    dyadicAdditionLocalAnswer column (.edge n parent child) =
      decide (∃ hp : parent < (dyadicAdditionBitFamily column n).gateCount,
        ∃ hc : child < (dyadicAdditionBitFamily column n).gateCount,
          (dyadicAdditionBitFamily column n).edge ⟨parent, hp⟩ ⟨child, hc⟩ = true) := rfl

private theorem dyadicAdditionLocalAnswer_invalid (column n : Nat)
    (hlength : ¬∃ k, dyadicInputWidth k = n) (q : LocalQuery)
    (hq : queryLength q = n) :
    dyadicAdditionLocalAnswer column q = constantLocalAnswer false q := by
  unfold dyadicAdditionLocalAnswer
  rw [localAnswer_eq_answerAt, hq,
    dyadicAdditionBitFamily_invalid column n hlength, answerAt_constant]

@[simp] theorem dyadicAdditionLocalAnswer_invalid_gateExists
    (column n gate : Nat) (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionLocalAnswer column (.gateExists n gate) = decide (gate < 1) := by
  simpa [constantLocalAnswer] using
    dyadicAdditionLocalAnswer_invalid column n hlength (.gateExists n gate) rfl

@[simp] theorem dyadicAdditionLocalAnswer_invalid_isOutput
    (column n gate : Nat) (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionLocalAnswer column (.isOutput n gate) = decide (gate = 0) := by
  simpa [constantLocalAnswer] using
    dyadicAdditionLocalAnswer_invalid column n hlength (.isOutput n gate) rfl

@[simp] theorem dyadicAdditionLocalAnswer_invalid_isInput
    (column n gate input : Nat) (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionLocalAnswer column (.isInput n gate input) = false := by
  simpa [constantLocalAnswer] using
    dyadicAdditionLocalAnswer_invalid column n hlength (.isInput n gate input) rfl

@[simp] theorem dyadicAdditionLocalAnswer_invalid_isConst
    (column n gate : Nat) (value : Bool)
    (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionLocalAnswer column (.isConst n gate value) =
      decide (gate = 0 ∧ false = value) := by
  simpa [constantLocalAnswer] using
    dyadicAdditionLocalAnswer_invalid column n hlength (.isConst n gate value) rfl

@[simp] theorem dyadicAdditionLocalAnswer_invalid_isNeg
    (column n gate : Nat) (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionLocalAnswer column (.isNeg n gate) = false := by
  simpa [constantLocalAnswer] using
    dyadicAdditionLocalAnswer_invalid column n hlength (.isNeg n gate) rfl

@[simp] theorem dyadicAdditionLocalAnswer_invalid_isThreshold
    (column n gate cutoff : Nat) (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionLocalAnswer column (.isThreshold n gate cutoff) = false := by
  simpa [constantLocalAnswer] using
    dyadicAdditionLocalAnswer_invalid column n hlength (.isThreshold n gate cutoff) rfl

@[simp] theorem dyadicAdditionLocalAnswer_invalid_edge
    (column n parent child : Nat) (hlength : ¬∃ k, dyadicInputWidth k = n) :
    dyadicAdditionLocalAnswer column (.edge n parent child) = false := by
  simpa [constantLocalAnswer] using
    dyadicAdditionLocalAnswer_invalid column n hlength (.edge n parent child) rfl

end

end RV.Extensions.UniformTC0.Routes.Arithmetic
