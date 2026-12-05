module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitNumericDescriptor
public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section

/-! Canonical tape-level encodings used by the finite multiplication query
program. Constructor payloads are natural-number fields; neither a circuit nor
a function-valued child table occurs in a code. -/

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication

inductive NodeTag where
  | select | selectBranch | negCarry | carry | carryTerm
  | truth1 | truth2 | truth2Inner | pair | eq | negUpper | weighted
  | feed | rawInput | constant
  deriving DecidableEq, Repr

instance : Fintype NodeTag where
  elems := {.select, .selectBranch, .negCarry, .carry, .carryTerm,
    .truth1, .truth2, .truth2Inner, .pair, .eq, .negUpper, .weighted,
    .feed, .rawInput, .constant}
  complete x := by cases x <;> simp

inductive TableTag where
  | zero | generate | propagate | output
  deriving DecidableEq, Repr

instance : Fintype TableTag where
  elems := {.zero, .generate, .propagate, .output}
  complete x := by cases x <;> simp

structure TableCode where
  tag : TableTag
  first : Nat
  second : Nat
  flag : Bool
  deriving DecidableEq, Repr

/-- Uniform tape record. `tableTag` is ignored outside table-bearing nodes and
unused numeric fields have canonical value zero. -/
structure NodeCode where
  tag : NodeTag
  tableTag : TableTag
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  flag : Bool
  deriving DecidableEq, Repr

def encodeTable : Table → TableCode
  | .zero bit => ⟨.zero, bit, 0, false⟩
  | .generate column => ⟨.generate, column, 0, false⟩
  | .propagate column => ⟨.propagate, column, 0, false⟩
  | .output column bit carry => ⟨.output, column, bit, carry⟩

def decodeTable : TableCode → Table
  | ⟨.zero, bit, _, _⟩ => .zero bit
  | ⟨.generate, column, _, _⟩ => .generate column
  | ⟨.propagate, column, _, _⟩ => .propagate column
  | ⟨.output, column, bit, carry⟩ => .output column bit carry

@[simp] theorem decodeTable_encodeTable (table : Table) :
    decodeTable (encodeTable table) = table := by
  cases table <;> rfl

def encodeNode {k : Nat} : Node k → NodeCode
  | .select column bit => ⟨.select, .zero, column, bit, 0, 0, false⟩
  | .selectBranch column bit carry =>
      ⟨.selectBranch, .zero, column, bit, 0, 0, carry⟩
  | .negCarry column => ⟨.negCarry, .zero, column, 0, 0, 0, false⟩
  | .carry column => ⟨.carry, .zero, column, 0, 0, 0, false⟩
  | .carryTerm column witness =>
      ⟨.carryTerm, .zero, column, witness, 0, 0, false⟩
  | .truth1 table =>
      let t := encodeTable table
      ⟨.truth1, t.tag, t.first, t.second, 0, 0, t.flag⟩
  | .truth2 table =>
      let t := encodeTable table
      ⟨.truth2, t.tag, t.first, t.second, 0, 0, t.flag⟩
  | .truth2Inner table value =>
      let t := encodeTable table
      ⟨.truth2Inner, t.tag, t.first, t.second, value, 0, t.flag⟩
  | .pair table first second =>
      let t := encodeTable table
      ⟨.pair, t.tag, t.first, t.second, first, second, t.flag⟩
  | .eq column value => ⟨.eq, .zero, column, value, 0, 0, false⟩
  | .negUpper column value => ⟨.negUpper, .zero, column, value, 0, 0, false⟩
  | .weighted column cutoff => ⟨.weighted, .zero, column, cutoff, 0, 0, false⟩
  | .feed source => ⟨.feed, .zero, source, 0, 0, 0, false⟩
  | .rawInput index => ⟨.rawInput, .zero, index, 0, 0, 0, false⟩
  | .constant value => ⟨.constant, .zero, 0, 0, 0, 0, value⟩

def codedTable (code : NodeCode) : Table :=
  decodeTable ⟨code.tableTag, code.first, code.second, code.flag⟩

def decodeNode (k : Nat) (code : NodeCode) : Node k :=
  match code.tag with
  | .select => .select code.first code.second
  | .selectBranch => .selectBranch code.first code.second code.flag
  | .negCarry => .negCarry code.first
  | .carry => .carry code.first
  | .carryTerm => .carryTerm code.first code.second
  | .truth1 => .truth1 (codedTable code)
  | .truth2 => .truth2 (codedTable code)
  | .truth2Inner => .truth2Inner (codedTable code) code.third
  | .pair => .pair (codedTable code) code.third code.fourth
  | .eq => .eq code.first code.second
  | .negUpper => .negUpper code.first code.second
  | .weighted => .weighted code.first code.second
  | .feed => .feed code.first
  | .rawInput => .rawInput code.first
  | .constant => .constant code.flag

@[simp] theorem decodeNode_encodeNode {k : Nat} (node : Node k) :
    decodeNode k (encodeNode node) = node := by
  cases node <;> try rfl
  case truth1 table => cases table <;> rfl
  case truth2 table => cases table <;> rfl
  case truth2Inner table value => cases table <;> rfl
  case pair table first second => cases table <;> rfl

/-- Twelve child slots suffice for the fixed-depth source. `length` selects the
live prefix and padding has a unique representation. -/
structure PathCode where
  length : Fin 13
  slot : Fin 12 → Nat
  padded : ∀ i, length.val ≤ i.val → slot i = 0

def PathCode.toList (path : PathCode) : List Nat :=
  (List.ofFn path.slot).take path.length.val

@[simp] theorem PathCode.toList_length (path : PathCode) :
    path.toList.length = path.length.val := by
  simp [PathCode.toList, Nat.min_eq_left (Nat.le_of_lt_succ path.length.isLt)]

structure SourceAddress (k : Nat) where
  output : Fin (outputWidth k)
  path : PathCode

def SourceAddress.node? {k : Nat} (address : SourceAddress k) : Option (Node k) :=
  descendant? (root k address.output) address.path.toList

/-- Fourteen canonical self-delimiting numeric fields: output, live length,
and twelve path slots. -/
def SourceAddress.encoding {k : Nat} (address : SourceAddress k) : List Bool :=
  LocalQuery.encodeField address.output.val ++
    LocalQuery.encodeField address.path.length.val ++
    (List.ofFn fun i : Fin 12 => LocalQuery.encodeField (address.path.slot i)).flatten

/-- Finite program phases. Unbounded values live only on Boolean tapes. -/
inductive Control where
  | parse | root | descend0 | descend1 | descend2 | descend3 | descend4 | descend5
  | descend6 | descend7 | descend8 | descend9 | descend10 | descend11
  | kind | cutoff | output | edgeParent | edgeChild | accept | reject
  deriving DecidableEq, Repr

instance : Fintype Control where
  elems := {.parse, .root, .descend0, .descend1, .descend2, .descend3,
    .descend4, .descend5, .descend6, .descend7, .descend8, .descend9,
    .descend10, .descend11, .kind, .cutoff, .output, .edgeParent, .edgeChild,
    .accept, .reject}
  complete x := by cases x <;> simp

theorem sourceAddress_realize {k : Nat} (address : SourceAddress k) (v : Node k)
    (h : address.node? = some v) :
    ArithmeticSourceDescriptor.subtree (uniformBit k address.output)
      address.path.toList = some (realize v) :=
  root_descendant_realize h

end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery
