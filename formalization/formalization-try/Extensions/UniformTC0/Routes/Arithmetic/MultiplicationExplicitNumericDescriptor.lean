module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitUniformIndexed

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric

open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication
open RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitBinaryRows
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
open ArithmeticSourceDescriptor

/-- The finitely many truth tables used by block addition.  The parameters are
ordinary numeric fields, rather than functions or circuit subtrees. -/
inductive Table where
  | zero (bit : Nat)
  | generate (column : Nat)
  | propagate (column : Nat)
  | output (column bit : Nat) (carry : Bool)
  deriving DecidableEq, Repr

@[simp] def firstColumn : Table → Nat
  | .zero _ => 0
  | .generate j => j
  | .propagate j => j
  | .output j _ _ => j + 1

@[simp] def secondColumn : Table → Nat
  | .zero _ => 0
  | .generate j => j - 1
  | .propagate j => j - 1
  | .output j _ _ => j

@[simp] def tableValue (base : Nat) : Table → Nat → Nat → Bool
  | .zero bit, s, _ => (s % base).testBit bit
  | .generate _, s, prev => decide (base ≤ s % base + prev / base)
  | .propagate _, s, prev => decide (s % base + prev / base = base - 1)
  | .output _ bit carry, s, prev => (blockOutput base s prev carry).testBit bit

/-- Closed source states for a multiplication port.  Every constructor carries
only bounded arithmetic data used by a local-address query. -/
inductive Node (k : Nat) where
  | select (column bit : Nat)
  | selectBranch (column bit : Nat) (carry : Bool)
  | negCarry (column : Nat)
  | carry (column : Nat)
  | carryTerm (column witness : Nat)
  | truth1 (table : Table)
  | truth2 (table : Table)
  | truth2Inner (table : Table) (first : Nat)
  | pair (table : Table) (first second : Nat)
  | eq (column value : Nat)
  | negUpper (column value : Nat)
  | weighted (column cutoff : Nat)
  | feed (source : Nat)
  | rawInput (index : Nat)
  | constant (value : Bool)
  deriving DecidableEq, Repr

abbrev base (k : Nat) := 2 ^ bitSlots k
abbrev sourceCount (k : Nat) := sourceWidth k
abbrev small (k : Nat) := smallBound (base k)

/-- Pure numeric root decoding of an output port. -/
def root (k : Nat) (q : Fin (outputWidth k)) : Node k :=
  let p : Fin (columnSlots k + 1) × Fin (bitSlots k) := finProdFinEquiv.symm q
  match p.1.val with
  | 0 => .truth1 (.zero p.2.val)
  | j + 1 => .select j p.2.val

def weight (k column : Nat) : Fin (sourceWidth k) → Nat :=
  columnWeight (rowSlots k) (columnSlots k) (bitSlots k) column

/-- Interpretation is used only in the correctness proof.  The descriptor
itself contains no `ThresholdCircuit` value. -/
noncomputable def realize {k : Nat} : Node k → ThresholdCircuit (columnSlots k)
  | .select j bit => subst (feed k) (paddedOutputSucc (base k) (base k) (weight k) j bit)
  | .selectBranch j bit carry =>
      subst (feed k) (and2 (if carry then paddedCarry (base k) (base k) (weight k) j
        else .neg (paddedCarry (base k) (base k) (weight k) j))
        (paddedTruthTable2 (base k) (weight k (j + 1)) (weight k j) (small k) (small k)
          (tableValue (base k) (.output j bit carry))))
  | .negCarry j => .neg (subst (feed k) (paddedCarry (base k) (base k) (weight k) j))
  | .carry j => subst (feed k) (paddedCarry (base k) (base k) (weight k) j)
  | .carryTerm j i =>
      if hi : i < j then subst (feed k)
        (paddedCarryTerm (base k) (base k) (weight k) j ⟨i, hi⟩)
      else .const false
  | .truth1 table =>
      subst (feed k) (paddedTruthTable1 (base k) (weight k (firstColumn table))
        (small k) (fun s => tableValue (base k) table s 0))
  | .truth2 table =>
      subst (feed k) (paddedTruthTable2 (base k) (weight k (firstColumn table))
        (weight k (secondColumn table)) (small k) (small k) (tableValue (base k) table))
  | .truth2Inner table first =>
      subst (feed k) (orMany fun second : Fin (small k + 1) =>
        if tableValue (base k) table first second then
          and2 (paddedWeightedEq (base k) (weight k (firstColumn table)) first)
            (paddedWeightedEq (base k) (weight k (secondColumn table)) second)
        else .const false)
  | .pair table first second =>
      if tableValue (base k) table first second then
        subst (feed k) (and2
          (paddedWeightedEq (base k) (weight k (firstColumn table)) first)
          (paddedWeightedEq (base k) (weight k (secondColumn table)) second))
      else .const false
  | .eq column value => subst (feed k) (paddedWeightedEq (base k) (weight k column) value)
  | .negUpper column value =>
      .neg (subst (feed k) (paddedWeightedThreshold (base k) (weight k column) (value + 1)))
  | .weighted column cutoff =>
      subst (feed k) (paddedWeightedThreshold (base k) (weight k column) cutoff)
  | .feed source =>
      if h : source < sourceWidth k then feed k ⟨source, h⟩ else .const false
  | .rawInput index =>
      if h : index < columnSlots k then .input ⟨index, h⟩ else .const false
  | .constant value => .const value

/-- Exact output-source root transport. -/
theorem realize_root (k : Nat) (q : Fin (outputWidth k)) :
    realize (root k q) = uniformBit k q := by
  unfold root
  generalize hp : finProdFinEquiv.symm q = p
  cases hj : p.1.val with
  | zero =>
      simp only [hj, realize, uniformBit, paddedRowsOutputBitAt, paddedOutputBit,
        paddedOutputZero, firstColumn, tableValue, weight]
      rw [hp, hj]
  | succ j =>
      simp only [hj, realize, uniformBit, paddedRowsOutputBitAt, paddedOutputBit, weight]
      rw [hp]
      simp [hj]
      rfl


/-- Closed selection predicate for a flattened partial-product feed address. -/
def feedSelected (k source : Nat) : Bool :=
  decide (((source % (columnSlots k * bitSlots k)) / bitSlots k) * bitSlots k +
      ((source % (columnSlots k * bitSlots k)) % bitSlots k) =
    (source / (columnSlots k * bitSlots k)) / operandWidth k +
      (source / (columnSlots k * bitSlots k)) % operandWidth k)

def leftInput (k source : Nat) : Nat :=
  (source / (columnSlots k * bitSlots k)) / operandWidth k

def rightInput (k source : Nat) : Nat :=
  operandWidth k + (source / (columnSlots k * bitSlots k)) % operandWidth k

theorem leftInput_eq_position (k source : Nat) (hs : source < sourceWidth k) :
    leftInput k source =
      (finProdFinEquiv.symm (position (m := rowSlots k) (t := columnSlots k)
        (b := bitSlots k) ⟨source, hs⟩).1).1.val := by
  rfl

 theorem rightInput_eq_position (k source : Nat) (hs : source < sourceWidth k) :
    rightInput k source = operandWidth k +
      (finProdFinEquiv.symm (position (m := rowSlots k) (t := columnSlots k)
        (b := bitSlots k) ⟨source, hs⟩).1).2.val := by
  rfl


/-- Numeric arity.  It is executable using comparisons, addition and
multiplication on the address fields. -/
@[simp] def arity {k : Nat} : Node k → Nat
  | .select _ _ => 2
  | .selectBranch _ _ _ => 2
  | .negCarry _ => 1
  | .carry j => j
  | .carryTerm j i => if i < j then j + 1 else 0
  | .truth1 _ => small k + 1
  | .truth2 _ => small k + 1
  | .truth2Inner _ _ => small k + 1
  | .pair table first second => if tableValue (base k) table first second then 2 else 0
  | .eq _ _ => 2
  | .negUpper _ _ => 1
  | .weighted _ _ => sourceWidth k * base k
  | .feed source => if source < sourceWidth k ∧ feedSelected k source then 2 else 0
  | .rawInput _ => 0
  | .constant _ => 0

/-- Numeric cutoff for every state. -/
@[simp] def cutoff {k : Nat} : Node k → Nat
  | .select _ _ => 1
  | .selectBranch _ _ _ => 2
  | .carry _ => 1
  | .carryTerm j i => if i < j then j + 1 else 0
  | .truth1 _ => 1
  | .truth2 _ => 1
  | .truth2Inner _ _ => 1
  | .pair table first second => if tableValue (base k) table first second then 2 else 0
  | .eq _ _ => 2
  | .weighted _ c => c
  | .feed source => if source < sourceWidth k ∧ feedSelected k source then 2 else 0
  | _ => 0

/-- Pure source-node kind, computed without inspecting a circuit. -/
@[simp] def nodeTag {k : Nat} : Node k → ArithmeticSourceDescriptor.Tag
  | .select _ _ => .threshold
  | .selectBranch _ _ _ => .threshold
  | .negCarry _ => .negation
  | .carry _ => .threshold
  | .carryTerm j i => if i < j then .threshold else .constant
  | .truth1 _ => .threshold
  | .truth2 _ => .threshold
  | .truth2Inner _ _ => .threshold
  | .pair table first second =>
      if tableValue (base k) table first second then .threshold else .constant
  | .eq _ _ => .threshold
  | .negUpper _ _ => .negation
  | .weighted _ _ => .threshold
  | .feed source =>
      if source < sourceWidth k ∧ feedSelected k source then .threshold else .constant
  | .rawInput index => if index < columnSlots k then .input else .constant
  | .constant _ => .constant

/-- Pure child transition. Invalid child numbers are rejected. -/
def child? {k : Nat} : Node k → Nat → Option (Node k)
  | .select j bit, i => if i = 0 then some (.selectBranch j bit false)
      else if i = 1 then some (.selectBranch j bit true) else none
  | .selectBranch j bit carry, i => if i = 0 then
      some (if carry then .carry j else .negCarry j)
      else if i = 1 then some (.truth2 (.output j bit carry)) else none
  | .negCarry j, i => if i = 0 then some (.carry j) else none
  | .carry j, i => if i < j then some (.carryTerm j i) else none
  | .carryTerm j witness, slot => if witness < j ∧ slot < j + 1 then
      if slot = 0 then some (.truth2 (.generate (witness + 1)))
      else if witness + 1 < slot then some (.truth2 (.propagate slot))
      else some (.constant true) else none
  | .truth1 table, value => if value < small k + 1 then
      if tableValue (base k) table value 0 then
        some (.eq (firstColumn table) value) else some (.constant false) else none
  | .truth2 table, first => if first < small k + 1 then
      some (.truth2Inner table first) else none
  | .truth2Inner table first, second => if second < small k + 1 then
      if tableValue (base k) table first second then some (.pair table first second)
      else some (.constant false) else none
  | .pair table first second, i =>
      if tableValue (base k) table first second then
        if i = 0 then some (.eq (firstColumn table) first)
        else if i = 1 then some (.eq (secondColumn table) second) else none
      else none
  | .eq column value, i => if i = 0 then some (.weighted column value)
      else if i = 1 then some (.negUpper column value) else none
  | .negUpper column value, i => if i = 0 then some (.weighted column (value + 1)) else none
  | .weighted column _, slot => if hs : slot < sourceWidth k * base k then
      let p : Fin (sourceWidth k) × Fin (base k) := finProdFinEquiv.symm ⟨slot, hs⟩
      if p.2.val < weight k column p.1 then some (.feed p.1.val)
      else some (.constant false)
    else none
  | .feed source, i =>
      if source < sourceWidth k ∧ feedSelected k source then
        if i = 0 then some (.rawInput (leftInput k source))
        else if i = 1 then some (.rawInput (rightInput k source)) else none
      else none
  | _, _ => none



/-- The closed feed predicate agrees with the original partial-product test. -/
theorem feedSelected_iff (k source : Nat) (hs : source < sourceWidth k) :
    feedSelected k source = true ↔
      let p := position (m := rowSlots k) (t := columnSlots k) (b := bitSlots k) ⟨source, hs⟩
      (finProdFinEquiv p.2).val =
        (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val := by
  rw [feedSelected, decide_eq_true_eq]
  exact (feed_selected_flat_iff k ⟨source, hs⟩).symm

/-- Weighted-source transitions use only quotient/remainder and the explicit
column-weight predicate. -/
theorem child_weighted_eq (k column cutoff slot : Nat)
    (hs : slot < sourceWidth k * base k) :
    child? (.weighted column cutoff : Node k) slot =
      let p : Fin (sourceWidth k) × Fin (base k) := finProdFinEquiv.symm ⟨slot, hs⟩
      if p.2.val < weight k column p.1 then some (.feed p.1.val)
      else some (.constant false) := by
  simp [child?, hs]

/-- The two numeric fields of the rectangular replication address. -/
theorem weighted_source_index (k column cutoff slot : Nat)
    (hs : slot < sourceWidth k * base k) :
    let p : Fin (sourceWidth k) × Fin (base k) := finProdFinEquiv.symm ⟨slot, hs⟩
    p.1.val = slot / base k ∧ p.2.val = slot % base k := by
  simp [finProdFinEquiv]



theorem arity_realize {k : Nat} (u : Node k) :
    ArithmeticSourceDescriptor.arity (realize u) = arity u := by
  cases u with
  | feed source =>
      by_cases hs : source < sourceWidth k
      · let addr : Fin (sourceWidth k) := ⟨source, hs⟩
        let p := position addr
        by_cases hf : feedSelected k source = true
        · have ho : (finProdFinEquiv p.2).val =
              (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val := by
            exact (feedSelected_iff k source hs).mp hf
          rw [show realize (.feed source : Node k) = feed k addr by simp [realize, hs, addr]]
          simp [feed, addr, p, ho, arity, hs, hf, ThresholdCircuit.and2,
            ThresholdCircuit.andMany, ArithmeticSourceDescriptor.arity]
        · have ho : ¬((finProdFinEquiv p.2).val =
              (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val) := by
            intro h
            exact hf ((feedSelected_iff k source hs).mpr (by simpa [p, addr] using h))
          have hfeed : feed k addr = .const false := by
            simp only [feed]
            rw [if_neg]
            simpa [p, addr] using ho
          rw [show realize (.feed source : Node k) = feed k addr by simp [realize, hs, addr], hfeed]
          simp [arity, hs, hf, ArithmeticSourceDescriptor.arity]
      · rw [show realize (.feed source : Node k) = .const false by simp [realize, hs]]
        simp [arity, hs, ArithmeticSourceDescriptor.arity]
  | rawInput index =>
      by_cases h : index < columnSlots k <;>
        simp [realize, arity, h, ArithmeticSourceDescriptor.arity]
  | carryTerm j i =>
      by_cases h : i < j
      · simp only [realize, h, dif_pos, paddedCarryTerm, ThresholdCircuit.andMany,
          ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity, arity, if_pos]
      · rw [show realize (.carryTerm j i : Node k) = .const false by simp [realize, h]]
        simp [arity, h, ArithmeticSourceDescriptor.arity]
  | pair table first second =>
      by_cases h : tableValue (base k) table first second = true
      · simp only [realize, h, if_true]
        simp [arity, paddedWeightedEq, ThresholdCircuit.and2,
          ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
        cases table <;> simp_all [tableValue, base]
      · have hf : tableValue (base k) table first second = false := Bool.eq_false_iff.mpr h
        simp only [realize, hf, if_false]
        simp [arity, ArithmeticSourceDescriptor.arity]
        cases table <;> simp_all [tableValue, base]
  | select j bit => simp [realize, arity, paddedOutputSucc, paddedSelect,
      ThresholdCircuit.or2, ThresholdCircuit.orMany, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | selectBranch j bit c => cases c <;> simp [realize, arity, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | negCarry j => simp [realize, arity, ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | carry j => simp [realize, arity, paddedCarry, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | truth1 table => simp [realize, arity, paddedTruthTable1, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | truth2 table => simp [realize, arity, paddedTruthTable2, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | truth2Inner table first => simp [realize, arity, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | eq column value => simp [realize, arity, paddedWeightedEq, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]
  | negUpper column value => simp [realize, arity, ThresholdCircuit.subst,
      paddedWeightedThreshold, ArithmeticSourceDescriptor.arity]
  | weighted column value => simp [realize, arity, ThresholdCircuit.subst,
      paddedWeightedThreshold, ArithmeticSourceDescriptor.arity]
  | constant b => simp [realize, arity, ArithmeticSourceDescriptor.arity]



theorem cutoff_realize {k : Nat} (u : Node k) :
    ArithmeticSourceDescriptor.cutoff (realize u) = cutoff u := by
  cases u with
  | feed source =>
      by_cases hs : source < sourceWidth k
      · let addr : Fin (sourceWidth k) := ⟨source, hs⟩
        let p := position addr
        by_cases hf : feedSelected k source = true
        · have ho : (finProdFinEquiv p.2).val =
              (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val := by
            exact (feedSelected_iff k source hs).mp hf
          rw [show realize (.feed source : Node k) = feed k addr by simp [realize, hs, addr]]
          simp [feed, addr, p, ho, cutoff, hs, hf, ThresholdCircuit.and2,
            ThresholdCircuit.andMany, ArithmeticSourceDescriptor.cutoff]
        · have ho : ¬((finProdFinEquiv p.2).val =
              (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val) := by
            intro h
            exact hf ((feedSelected_iff k source hs).mpr (by simpa [p, addr] using h))
          have hfeed : feed k addr = .const false := by
            simp only [feed]
            rw [if_neg]
            simpa [p, addr] using ho
          rw [show realize (.feed source : Node k) = feed k addr by simp [realize, hs, addr], hfeed]
          simp [cutoff, hs, hf, ArithmeticSourceDescriptor.cutoff]
      · rw [show realize (.feed source : Node k) = .const false by simp [realize, hs]]
        simp [cutoff, hs, ArithmeticSourceDescriptor.cutoff]
  | rawInput index =>
      by_cases h : index < columnSlots k <;>
        simp [realize, cutoff, h, ArithmeticSourceDescriptor.cutoff]
  | carryTerm j i =>
      by_cases h : i < j
      · simp only [realize, h, dif_pos, paddedCarryTerm, ThresholdCircuit.andMany,
          ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff, cutoff, if_pos]
      · rw [show realize (.carryTerm j i : Node k) = .const false by simp [realize, h]]
        simp [cutoff, h, ArithmeticSourceDescriptor.cutoff]
  | pair table first second =>
      by_cases h : tableValue (base k) table first second = true
      · simp only [realize, h, if_true]
        simp [cutoff, paddedWeightedEq, ThresholdCircuit.and2,
          ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
        cases table <;> simp_all [tableValue, base]
      · have hf : tableValue (base k) table first second = false := Bool.eq_false_iff.mpr h
        simp only [realize, hf, if_false]
        simp [cutoff, ArithmeticSourceDescriptor.cutoff]
        cases table <;> simp_all [tableValue, base]
  | select j bit => simp [realize, cutoff, paddedOutputSucc, paddedSelect,
      ThresholdCircuit.or2, ThresholdCircuit.orMany, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | selectBranch j bit c => cases c <;> simp [realize, cutoff, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | negCarry j => simp [realize, cutoff, ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | carry j => simp [realize, cutoff, paddedCarry, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | truth1 table => simp [realize, cutoff, paddedTruthTable1, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | truth2 table => simp [realize, cutoff, paddedTruthTable2, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | truth2Inner table first => simp [realize, cutoff, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | eq column value => simp [realize, cutoff, paddedWeightedEq, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.cutoff]
  | negUpper column value => simp [realize, cutoff, ThresholdCircuit.subst,
      paddedWeightedThreshold, ArithmeticSourceDescriptor.cutoff]
  | weighted column value => simp [realize, cutoff, ThresholdCircuit.subst,
      paddedWeightedThreshold, ArithmeticSourceDescriptor.cutoff]
  | constant b => simp [realize, cutoff, ArithmeticSourceDescriptor.cutoff]



theorem tag_realize {k : Nat} (u : Node k) :
    ArithmeticSourceDescriptor.tag (realize u) = nodeTag u := by
  cases u with
  | feed source =>
      by_cases hs : source < sourceWidth k
      · let addr : Fin (sourceWidth k) := ⟨source, hs⟩
        let p := position addr
        by_cases hf : feedSelected k source = true
        · have ho : (finProdFinEquiv p.2).val =
              (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val := by
            exact (feedSelected_iff k source hs).mp hf
          rw [show realize (.feed source : Node k) = feed k addr by simp [realize, hs, addr]]
          simp [feed, addr, p, ho, nodeTag, hs, hf, ThresholdCircuit.and2,
            ThresholdCircuit.andMany, ArithmeticSourceDescriptor.tag]
        · have ho : ¬((finProdFinEquiv p.2).val =
              (finProdFinEquiv.symm p.1).1.val + (finProdFinEquiv.symm p.1).2.val) := by
            intro h
            exact hf ((feedSelected_iff k source hs).mpr (by simpa [p, addr] using h))
          have hfeed : feed k addr = .const false := by
            simp only [feed]
            rw [if_neg]
            simpa [p, addr] using ho
          rw [show realize (.feed source : Node k) = feed k addr by simp [realize, hs, addr], hfeed]
          simp [nodeTag, hs, hf, ArithmeticSourceDescriptor.tag]
      · rw [show realize (.feed source : Node k) = .const false by simp [realize, hs]]
        simp [nodeTag, hs, ArithmeticSourceDescriptor.tag]
  | rawInput index =>
      by_cases h : index < columnSlots k <;>
        simp [realize, nodeTag, h, ArithmeticSourceDescriptor.tag]
  | carryTerm j i =>
      by_cases h : i < j
      · simp only [realize, h, dif_pos, paddedCarryTerm, ThresholdCircuit.andMany,
          ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag, nodeTag, if_pos]
      · rw [show realize (.carryTerm j i : Node k) = .const false by simp [realize, h]]
        simp [nodeTag, h, ArithmeticSourceDescriptor.tag]
  | pair table first second =>
      by_cases h : tableValue (base k) table first second = true
      · simp only [realize, h, if_true]
        simp [nodeTag, paddedWeightedEq, ThresholdCircuit.and2,
          ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
        cases table <;> simp_all [tableValue, base]
      · have hf : tableValue (base k) table first second = false := Bool.eq_false_iff.mpr h
        simp only [realize, hf, if_false]
        simp [nodeTag, ArithmeticSourceDescriptor.tag]
        cases table <;> simp_all [tableValue, base]
  | select j bit => simp [realize, nodeTag, paddedOutputSucc, paddedSelect,
      ThresholdCircuit.or2, ThresholdCircuit.orMany, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | selectBranch j bit c => cases c <;> simp [realize, nodeTag, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | negCarry j => simp [realize, nodeTag, ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | carry j => simp [realize, nodeTag, paddedCarry, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | truth1 table => simp [realize, nodeTag, paddedTruthTable1, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | truth2 table => simp [realize, nodeTag, paddedTruthTable2, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | truth2Inner table first => simp [realize, nodeTag, ThresholdCircuit.orMany,
      ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | eq column value => simp [realize, nodeTag, paddedWeightedEq, ThresholdCircuit.and2,
      ThresholdCircuit.andMany, ThresholdCircuit.subst, ArithmeticSourceDescriptor.tag]
  | negUpper column value => simp [realize, nodeTag, ThresholdCircuit.subst,
      paddedWeightedThreshold, ArithmeticSourceDescriptor.tag]
  | weighted column value => simp [realize, nodeTag, ThresholdCircuit.subst,
      paddedWeightedThreshold, ArithmeticSourceDescriptor.tag]
  | constant b => simp [realize, nodeTag, ArithmeticSourceDescriptor.tag]



/-- A successful numeric transition is always inside the reported arity. -/
theorem child?_some_lt {k i : Nat} {u v : Node k} (h : child? u i = some v) :
    i < arity u := by
  cases u <;> simp only [child?] at h <;>
    repeat' first | split at h | rename_i _ <;> simp_all [arity] <;> omega






/-- Transport a child address across an equality of source circuits. -/
theorem child_congr {n : Nat} {C D : ThresholdCircuit n} (h : C = D)
    (i : Fin (ArithmeticSourceDescriptor.arity C)) :
    ArithmeticSourceDescriptor.child C i =
      ArithmeticSourceDescriptor.child D
        ⟨i.val, by simpa [h] using i.isLt⟩ := by
  subst D
  congr


/-- Every successful pure numeric transition is the corresponding actual source child. -/
theorem child?_realize {k i : Nat} {u v : Node k} (h : child? u i = some v) :
    ArithmeticSourceDescriptor.child (realize u)
      ⟨i, by rw [arity_realize]; exact child?_some_lt h⟩ = realize v := by
  cases u with
  | select j bit =>
      simp only [child?] at h
      by_cases h0 : i = 0
      · rw [if_pos h0] at h
        subst i
        cases h
        rfl
      · rw [if_neg h0] at h
        by_cases h1 : i = 1
        · rw [if_pos h1] at h
          subst i
          cases h
          rfl
        · rw [if_neg h1] at h
          cases h
  | selectBranch j bit c =>
      cases c <;> simp only [child?] at h
      all_goals
        by_cases h0 : i = 0
        · rw [if_pos h0] at h
          subst i
          cases h
          rfl
        · rw [if_neg h0] at h
          by_cases h1 : i = 1
          · rw [if_pos h1] at h
            subst i
            cases h
            rfl
          · rw [if_neg h1] at h
            cases h
  | negCarry j =>
      simp only [child?] at h
      by_cases h0 : i = 0
      · rw [if_pos h0] at h
        subst i
        cases h
        rfl
      · rw [if_neg h0] at h
        cases h
  | carry j =>
      simp only [child?] at h
      by_cases hi : i < j
      · rw [if_pos hi] at h
        cases h
        let idx : Fin (ArithmeticSourceDescriptor.arity (realize (.carry j : Node k))) :=
          ⟨i, by rw [arity_realize]; simpa [arity] using hi⟩
        have hn : realize (.carry j : Node k) =
            ThresholdCircuit.subst (feed k) (paddedCarry (base k) (base k) (weight k) j) := rfl
        calc
          ArithmeticSourceDescriptor.child (realize (.carry j : Node k)) idx =
              ArithmeticSourceDescriptor.child
                (ThresholdCircuit.subst (feed k) (paddedCarry (base k) (base k) (weight k) j))
                ⟨i, by simp [paddedCarry, ThresholdCircuit.orMany,
                  ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity, hi]⟩ :=
            child_congr hn idx
          _ = realize (.carryTerm j i : Node k) := by
            have hn2 : realize (.carryTerm j i : Node k) =
                ThresholdCircuit.subst (feed k)
                  (paddedCarryTerm (base k) (base k) (weight k) j ⟨i, hi⟩) := by
              simp [realize, hi]
            rw [hn2]
            simp only [paddedCarry, ThresholdCircuit.orMany, ThresholdCircuit.subst,
              ArithmeticSourceDescriptor.child]
            congr
      · rw [if_neg hi] at h
        cases h
  | carryTerm j w =>
      simp only [child?] at h
      by_cases hw : w < j
      · by_cases hi : i < j + 1
        · rw [if_pos (And.intro hw hi)] at h
          let idx : Fin (ArithmeticSourceDescriptor.arity (realize (.carryTerm j w : Node k))) :=
            ⟨i, by rw [arity_realize]; simp [arity, hw, hi]⟩
          have hn : realize (.carryTerm j w : Node k) =
              ThresholdCircuit.subst (feed k)
                (paddedCarryTerm (base k) (base k) (weight k) j ⟨w, hw⟩) := by
            simp [realize, hw]
          by_cases h0 : i = 0
          · rw [if_pos h0] at h
            cases h
            calc
              ArithmeticSourceDescriptor.child (realize (.carryTerm j w : Node k)) idx =
                  ArithmeticSourceDescriptor.child
                    (ThresholdCircuit.subst (feed k)
                      (paddedCarryTerm (base k) (base k) (weight k) j ⟨w, hw⟩))
                    ⟨i, by simp [paddedCarryTerm, ThresholdCircuit.andMany,
                      ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity, hi]⟩ :=
                child_congr hn idx
              _ = realize (.truth2 (.generate (w + 1)) : Node k) := by
                simp only [paddedCarryTerm, ThresholdCircuit.andMany,
                  ThresholdCircuit.subst, ArithmeticSourceDescriptor.child]
                rw [if_pos h0]
                rfl
          · rw [if_neg h0] at h
            by_cases hlt : w + 1 < i
            · rw [if_pos hlt] at h
              cases h
              calc
                ArithmeticSourceDescriptor.child (realize (.carryTerm j w : Node k)) idx =
                    ArithmeticSourceDescriptor.child
                      (ThresholdCircuit.subst (feed k)
                        (paddedCarryTerm (base k) (base k) (weight k) j ⟨w, hw⟩))
                      ⟨i, by simp [paddedCarryTerm, ThresholdCircuit.andMany,
                        ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity, hi]⟩ :=
                  child_congr hn idx
                _ = realize (.truth2 (.propagate i) : Node k) := by
                  simp only [paddedCarryTerm, ThresholdCircuit.andMany,
                    ThresholdCircuit.subst, ArithmeticSourceDescriptor.child]
                  rw [if_neg h0, if_pos hlt]
                  rfl
            · rw [if_neg hlt] at h
              cases h
              calc
                ArithmeticSourceDescriptor.child (realize (.carryTerm j w : Node k)) idx =
                    ArithmeticSourceDescriptor.child
                      (ThresholdCircuit.subst (feed k)
                        (paddedCarryTerm (base k) (base k) (weight k) j ⟨w, hw⟩))
                      ⟨i, by simp [paddedCarryTerm, ThresholdCircuit.andMany,
                        ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity, hi]⟩ :=
                  child_congr hn idx
                _ = realize (.constant true : Node k) := by
                  simp only [paddedCarryTerm, ThresholdCircuit.andMany,
                    ThresholdCircuit.subst, ArithmeticSourceDescriptor.child]
                  rw [if_neg h0, if_neg hlt]
                  rfl
        · rw [if_neg (fun hw' => hi hw'.2)] at h
          cases h
      · rw [if_neg (fun hw' => hw hw'.1)] at h
        cases h
  | truth1 table =>
      simp only [child?] at h
      by_cases hi : i < small k + 1
      · rw [if_pos hi] at h
        by_cases ht : tableValue (base k) table i 0 = true
        · rw [if_pos ht] at h
          cases h
          simp only [realize, paddedTruthTable1, ThresholdCircuit.orMany,
            ThresholdCircuit.subst, ArithmeticSourceDescriptor.child]
          simp only [ht, if_true]
        · rw [if_neg ht] at h
          cases h
          have hf : tableValue (base k) table i 0 = false := Bool.eq_false_iff.mpr ht
          simp only [realize, paddedTruthTable1, ThresholdCircuit.orMany,
            ThresholdCircuit.subst, ArithmeticSourceDescriptor.child]
          change ThresholdCircuit.subst (feed k)
            (if tableValue (base k) table i 0 = true then _ else .const false) = .const false
          rw [hf]
          rfl
      · rw [if_neg hi] at h
        cases h
  | truth2 table =>
      have hi : i < small k + 1 := by simpa [arity] using child?_some_lt h
      simp only [child?, if_pos hi, Option.some.injEq] at h
      subst v
      simp only [realize, paddedTruthTable2, ThresholdCircuit.orMany,
        ThresholdCircuit.subst, ArithmeticSourceDescriptor.child]
  | truth2Inner table first =>
      have hi : i < small k + 1 := by simpa [arity] using child?_some_lt h
      simp only [child?, if_pos hi] at h
      by_cases ht : tableValue (base k) table first i = true
      · rw [if_pos ht] at h
        simp only [Option.some.injEq] at h
        subst v
        simp only [realize, ThresholdCircuit.orMany, ThresholdCircuit.subst,
          ArithmeticSourceDescriptor.child]
        simp only [ht, if_true]
      · rw [if_neg ht] at h
        simp only [Option.some.injEq] at h
        subst v
        have hf : tableValue (base k) table first i = false := Bool.eq_false_iff.mpr ht
        simp only [realize, ThresholdCircuit.orMany, ThresholdCircuit.subst,
          ArithmeticSourceDescriptor.child]
        change ThresholdCircuit.subst (feed k)
          (if tableValue (base k) table first i = true then _ else .const false) = .const false
        rw [hf]
        rfl
  | pair table first second =>
      have hil := child?_some_lt h
      simp only [child?] at h
      by_cases ht : tableValue (base k) table first second = true
      · rw [if_pos ht] at h
        let idx : Fin (ArithmeticSourceDescriptor.arity (realize (.pair table first second : Node k))) :=
          ⟨i, by rw [arity_realize]; simpa [arity, ht] using hil⟩
        have hn : realize (.pair table first second : Node k) =
            ThresholdCircuit.subst (feed k) (ThresholdCircuit.and2
              (paddedWeightedEq (base k) (weight k (firstColumn table)) first)
              (paddedWeightedEq (base k) (weight k (secondColumn table)) second)) := by
          simp only [realize, ht, if_true]
        by_cases h0 : i = 0
        · rw [if_pos h0] at h
          cases h
          calc
            ArithmeticSourceDescriptor.child (realize (.pair table first second : Node k)) idx =
                ArithmeticSourceDescriptor.child
                  (ThresholdCircuit.subst (feed k) (ThresholdCircuit.and2
                    (paddedWeightedEq (base k) (weight k (firstColumn table)) first)
                    (paddedWeightedEq (base k) (weight k (secondColumn table)) second)))
                  ⟨i, by simp [ThresholdCircuit.and2, ThresholdCircuit.andMany,
                    ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]; omega⟩ := child_congr hn idx
            _ = realize (.eq (firstColumn table) first : Node k) := by
              subst i
              rfl
        · rw [if_neg h0] at h
          by_cases h1 : i = 1
          · rw [if_pos h1] at h
            cases h
            calc
              ArithmeticSourceDescriptor.child (realize (.pair table first second : Node k)) idx =
                  ArithmeticSourceDescriptor.child
                    (ThresholdCircuit.subst (feed k) (ThresholdCircuit.and2
                      (paddedWeightedEq (base k) (weight k (firstColumn table)) first)
                      (paddedWeightedEq (base k) (weight k (secondColumn table)) second)))
                    ⟨i, by simp [ThresholdCircuit.and2, ThresholdCircuit.andMany,
                      ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]; omega⟩ := child_congr hn idx
              _ = realize (.eq (secondColumn table) second : Node k) := by
                subst i
                rfl
          · rw [if_neg h1] at h
            cases h
      · rw [if_neg ht] at h
        cases h
  | eq column value =>
      have hil := child?_some_lt h
      simp only [child?] at h
      let idx : Fin (ArithmeticSourceDescriptor.arity (realize (.eq column value : Node k))) :=
        ⟨i, by rw [arity_realize]; simpa [arity] using hil⟩
      have hn : realize (.eq column value : Node k) =
          ThresholdCircuit.subst (feed k) (paddedWeightedEq (base k) (weight k column) value) := rfl
      by_cases h0 : i = 0
      · rw [if_pos h0] at h
        cases h
        calc
          ArithmeticSourceDescriptor.child (realize (.eq column value : Node k)) idx =
              ArithmeticSourceDescriptor.child
                (ThresholdCircuit.subst (feed k) (paddedWeightedEq (base k) (weight k column) value))
                ⟨i, by simp [paddedWeightedEq, ThresholdCircuit.and2, ThresholdCircuit.andMany,
                  ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]; omega⟩ := child_congr hn idx
          _ = realize (.weighted column value : Node k) := by
            subst i
            rfl
      · rw [if_neg h0] at h
        by_cases h1 : i = 1
        · rw [if_pos h1] at h
          cases h
          calc
            ArithmeticSourceDescriptor.child (realize (.eq column value : Node k)) idx =
                ArithmeticSourceDescriptor.child
                  (ThresholdCircuit.subst (feed k) (paddedWeightedEq (base k) (weight k column) value))
                  ⟨i, by simp [paddedWeightedEq, ThresholdCircuit.and2, ThresholdCircuit.andMany,
                    ThresholdCircuit.subst, ArithmeticSourceDescriptor.arity]; omega⟩ := child_congr hn idx
            _ = realize (.negUpper column value : Node k) := by
              subst i
              rfl
        · rw [if_neg h1] at h
          cases h
  | negUpper column value =>
      simp only [child?] at h
      by_cases h0 : i = 0
      · rw [if_pos h0] at h
        simp only [Option.some.injEq] at h
        subst i; subst v
        simp only [realize, paddedWeightedThreshold, ThresholdCircuit.subst,
          ArithmeticSourceDescriptor.child]
      · rw [if_neg h0] at h
        cases h
  | weighted column value =>
      have hil := child?_some_lt h
      simp only [child?] at h
      split at h
      next hs =>
        let idx : Fin (ArithmeticSourceDescriptor.arity (realize (.weighted column value : Node k))) :=
          ⟨i, by rw [arity_realize]; simpa [arity] using hil⟩
        have hn : realize (.weighted column value : Node k) =
            ThresholdCircuit.subst (feed k)
              (paddedWeightedThreshold (base k) (weight k column) value) := rfl
        let p : Fin (sourceWidth k) × Fin (base k) := finProdFinEquiv.symm ⟨i, hs⟩
        by_cases hc : p.2.val < weight k column p.1
        · rw [if_pos hc] at h
          cases h
          calc
            ArithmeticSourceDescriptor.child (realize (.weighted column value : Node k)) idx =
                ArithmeticSourceDescriptor.child
                  (ThresholdCircuit.subst (feed k)
                    (paddedWeightedThreshold (base k) (weight k column) value))
                  ⟨i, by simp [paddedWeightedThreshold, ThresholdCircuit.subst,
                    ArithmeticSourceDescriptor.arity]; exact hs⟩ := child_congr hn idx
            _ = realize (.feed p.1.val : Node k) := by
              simp only [paddedWeightedThreshold, ThresholdCircuit.subst,
                ArithmeticSourceDescriptor.child, paddedChild]
              change ThresholdCircuit.subst (feed k)
                (if p.2.val < weight k column p.1 then .input p.1 else .const false) = _
              rw [if_pos hc]
              simp only [ThresholdCircuit.subst, realize]
              rw [dif_pos p.1.isLt]
        · rw [if_neg hc] at h
          cases h
          calc
            ArithmeticSourceDescriptor.child (realize (.weighted column value : Node k)) idx =
                ArithmeticSourceDescriptor.child
                  (ThresholdCircuit.subst (feed k)
                    (paddedWeightedThreshold (base k) (weight k column) value))
                  ⟨i, by simp [paddedWeightedThreshold, ThresholdCircuit.subst,
                    ArithmeticSourceDescriptor.arity]; exact hs⟩ := child_congr hn idx
            _ = realize (.constant false : Node k) := by
              simp only [paddedWeightedThreshold, ThresholdCircuit.subst,
                ArithmeticSourceDescriptor.child, paddedChild]
              change ThresholdCircuit.subst (feed k)
                (if p.2.val < weight k column p.1 then .input p.1 else .const false) = .const false
              rw [if_neg hc]
              rfl
      next hs => cases h
  | feed source =>
      have hil := child?_some_lt h
      simp only [child?] at h
      by_cases hg : source < sourceWidth k ∧ feedSelected k source = true
      · rw [if_pos hg] at h
        rcases hg with ⟨hs, hsel⟩
        let addr : Fin (sourceWidth k) := ⟨source, hs⟩
        let pos := position (m := rowSlots k) (t := columnSlots k) (b := bitSlots k) addr
        let row : Fin (operandWidth k) × Fin (operandWidth k) := finProdFinEquiv.symm pos.1
        let left : Fin (columnSlots k) :=
          Fin.cast (columnSlots_eq k).symm (row.1.castAdd (operandWidth k))
        let right : Fin (columnSlots k) :=
          Fin.cast (columnSlots_eq k).symm (row.2.natAdd (operandWidth k))
        have hselected : (finProdFinEquiv pos.2).val = row.1.val + row.2.val := by
          simpa [addr, pos, row] using (feedSelected_iff k source hs).mp hsel
        have hn : realize (.feed source : Node k) =
            ThresholdCircuit.and2 (.input left) (.input right) := by
          simp only [realize]
          rw [dif_pos hs]
          simp only [feed]
          rw [if_pos hselected]
        let idx : Fin (ArithmeticSourceDescriptor.arity (realize (.feed source : Node k))) :=
          ⟨i, by rw [arity_realize]; simpa [arity, hs, hsel] using hil⟩
        have hleft : left.val = leftInput k source := by
          change row.1.val = leftInput k source
          simpa [row, pos, addr] using (leftInput_eq_position k source hs).symm
        have hright : right.val = rightInput k source := by
          change operandWidth k + row.2.val = rightInput k source
          simpa [row, pos, addr] using (rightInput_eq_position k source hs).symm
        have hlb : leftInput k source < columnSlots k := by
          rw [← hleft]
          exact left.isLt
        have hrb : rightInput k source < columnSlots k := by
          rw [← hright]
          exact right.isLt
        by_cases h0 : i = 0
        · rw [if_pos h0] at h
          cases h
          calc
            ArithmeticSourceDescriptor.child (realize (.feed source : Node k)) idx =
                ArithmeticSourceDescriptor.child
                  (ThresholdCircuit.and2 (.input left) (.input right))
                  ⟨i, by simp [ThresholdCircuit.and2, ThresholdCircuit.andMany,
                    ArithmeticSourceDescriptor.arity]; omega⟩ := child_congr hn idx
            _ = realize (.rawInput (leftInput k source) : Node k) := by
              subst i
              simp only [ThresholdCircuit.and2, ThresholdCircuit.andMany,
                ArithmeticSourceDescriptor.child, realize]
              rw [dif_pos hlb]
              congr
        · rw [if_neg h0] at h
          by_cases h1 : i = 1
          · rw [if_pos h1] at h
            cases h
            calc
              ArithmeticSourceDescriptor.child (realize (.feed source : Node k)) idx =
                  ArithmeticSourceDescriptor.child
                    (ThresholdCircuit.and2 (.input left) (.input right))
                    ⟨i, by simp [ThresholdCircuit.and2, ThresholdCircuit.andMany,
                      ArithmeticSourceDescriptor.arity]; omega⟩ := child_congr hn idx
              _ = realize (.rawInput (rightInput k source) : Node k) := by
                subst i
                simp only [ThresholdCircuit.and2, ThresholdCircuit.andMany,
                  ArithmeticSourceDescriptor.child, realize]
                rw [dif_pos hrb]
                congr
          · rw [if_neg h1] at h
            cases h
      · rw [if_neg hg] at h
        cases h
  | rawInput index =>
      simp only [child?] at h
      cases h
  | constant b =>
      simp only [child?] at h
      cases h


/-- Follow a list of ordinary numeric child slots in the closed descriptor. -/
def descendant? {k : Nat} : Node k → List Nat → Option (Node k)
  | u, [] => some u
  | u, i :: rest => child? u i >>= fun v => descendant? v rest

@[simp] theorem descendant?_nil {k : Nat} (u : Node k) :
    descendant? u [] = some u := rfl

/-- A successful closed numeric descent follows exactly the interpreted source
circuit.  This is the global path form of `child?_realize`. -/
theorem descendant?_realize {k : Nat} {u v : Node k} {path : List Nat}
    (h : descendant? u path = some v) :
    ArithmeticSourceDescriptor.subtree (realize u) path = some (realize v) := by
  induction path generalizing u v with
  | nil =>
      simp only [descendant?] at h
      cases h
      rfl
  | cons i rest ih =>
      simp only [descendant?] at h
      cases hc : child? u i with
      | none => simp [hc] at h
      | some w =>
          simp only [hc, Option.bind_some] at h
          simp only [ArithmeticSourceDescriptor.subtree]
          have hi := child?_some_lt hc
          rw [dif_pos (by rw [arity_realize]; exact hi)]
          rw [child?_realize hc]
          exact ih h

/-- Numeric descent from a decoded output port reaches precisely the
corresponding subtree of the multiplication source bit. -/
theorem root_descendant_realize {k : Nat} {q : Fin (outputWidth k)}
    {v : Node k} {path : List Nat} (h : descendant? (root k q) path = some v) :
    ArithmeticSourceDescriptor.subtree (uniformBit k q) path = some (realize v) := by
  rw [← realize_root]
  exact descendant?_realize h


end RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric
