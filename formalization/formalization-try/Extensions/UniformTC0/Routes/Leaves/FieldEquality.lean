module

public import Extensions.UniformTC0.Routes.Arithmetic.ComparisonDepth
public import Extensions.UniformTC0.Routes.Formula.Blocks
public import Extensions.UniformTC0.Routes.Formula.Depth
public import Extensions.UniformTC0.Routes.Formula.Structure
public import Extensions.UniformTC0.Routes.Totalization.InputMap

@[expose] public section

/-!
# Explicit equality leaves for fixed-width bit fields

Each bit is checked by the already explicit one-bit comparison block.  The
block output is its equality gate, rather than the comparator's final less-than
gate.  Equal-width blocks are then placed at the arithmetic address
`i * 9 + q`, followed by one unbounded AND gate.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.FieldEquality

open Model Model.IndexedCircuit
open Arithmetic.UnsignedComparison
open Formula Formula.GateBlock
open Totalization

noncomputable section

/-- The two input ports of bit `i` in two adjacent width-`w` fields. -/
def bitPorts (w : Nat) (i : Fin w) : Fin 2 → Fin (w + w)
  | ⟨0, _⟩ => ⟨i.val, by omega⟩
  | ⟨1, _⟩ => ⟨w + i.val, by omega⟩

/-- The explicit one-bit comparator, observed at its equality gate. -/
abbrev oneBitBase : IndexedCircuit 2 where
  gateCount := (Arithmetic.UnsignedComparison.circuit 1).gateCount
  kind := (Arithmetic.UnsignedComparison.circuit 1).kind
  edge := (Arithmetic.UnsignedComparison.circuit 1).edge
  output := equalIndex 1 ⟨0, by omega⟩
  edge_lt := (Arithmetic.UnsignedComparison.circuit 1).edge_lt

@[simp] theorem oneBitBase_gateCount : oneBitBase.gateCount = 9 := rfl

@[simp] theorem oneBitBase_wellFormed : oneBitBase.WellFormed := by
  change (Arithmetic.UnsignedComparison.circuit 1).WellFormed
  exact circuit_wellFormed 1

theorem oneBitBase_depthAtMost : oneBitBase.DepthAtMost 5 := by
  have transport : ∀ {length : Nat} {parent child : Fin 9},
      oneBitBase.EdgePath length parent child →
        (Arithmetic.UnsignedComparison.circuit 1).EdgePath length parent child := by
    intro length
    induction length with
    | zero =>
        intro parent child path
        have heq := RV.Extensions.UniformTC0.Routes.Composition.edgePath_zero_eq _ path
        subst child
        exact .nil _
    | succ length ih =>
        intro parent child path
        obtain ⟨middle, hedge, rest⟩ :=
          RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
        exact .cons hedge (ih rest)
  intro parent child path
  exact circuit_depthAtMost 1 parent child (transport path)

@[simp] theorem oneBitBase_evaluation_output (input : Fin 2 → Bool) :
    oneBitBase.evaluation input oneBitBase.output = true ↔ input 0 = input 1 := by
  change (Arithmetic.UnsignedComparison.circuit 1).evaluation input
      (equalIndex 1 ⟨0, by omega⟩) = true ↔ input 0 = input 1
  simpa using eval_equal 1 input ⟨0, by omega⟩

/-- Equality of one selected pair, with both source addresses explicit. -/
abbrev bitCircuit (w : Nat) (i : Fin w) : IndexedCircuit (w + w) :=
  mapInputs (bitPorts w i) oneBitBase

@[simp] theorem bitCircuit_gateCount (w : Nat) (i : Fin w) :
    (bitCircuit w i).gateCount = 9 := rfl

@[simp] theorem bitCircuit_wellFormed (w : Nat) (i : Fin w) :
    (bitCircuit w i).WellFormed :=
  mapInputs_wellFormed (bitPorts w i) oneBitBase oneBitBase_wellFormed

theorem bitCircuit_depthAtMost (w : Nat) (i : Fin w) :
    (bitCircuit w i).DepthAtMost 5 :=
  mapInputs_depth (bitPorts w i) oneBitBase 5 oneBitBase_depthAtMost

@[simp] theorem bitCircuit_evaluation_output (w : Nat) (i : Fin w)
    (input : Fin (w + w) → Bool) :
    (bitCircuit w i).evaluation input (bitCircuit w i).output = true ↔
      input ⟨i.val, by omega⟩ = input ⟨w + i.val, by omega⟩ := by
  rw [mapInputs_evaluation]
  simpa [bitPorts] using oneBitBase_evaluation_output (fun q => input (bitPorts w i q))

/-- A definitionally nine-gate block for bit `i`. -/
abbrev bitBlock (w : Nat) (i : Fin w) : GateBlock (w + w) 9 :=
  GateBlock.ofCircuit (bitCircuit w i)

/-- Two adjacent width-`w` fields are equal iff every one-bit equality block
accepts.  Gate `i*9+q` is local gate `q`; gate `9*w` is the AND root. -/
abbrev circuit (w : Nat) : IndexedCircuit (w + w) :=
  (parallelThreshold w (by omega) (bitBlock w) w).toCircuit

@[simp] theorem circuit_gateCount (w : Nat) : (circuit w).gateCount = 9 * w + 1 := by
  simp [circuit, Nat.mul_comm]

@[simp] theorem circuit_wellFormed (w : Nat) : (circuit w).WellFormed := by
  apply parallelThreshold_wellFormed
  · intro i
    exact bitCircuit_wellFormed w i
  · omega

theorem circuit_depthAtMost (w : Nat) : (circuit w).DepthAtMost 6 := by
  simpa using parallelThreshold_depthAtMost w (by omega) (bitBlock w) w 5
    (bitCircuit_depthAtMost w)

/-- A threshold at the cardinality of a Boolean field accepts exactly when
all field bits are true. -/
theorem sum_bool_all {w : Nat} (v : Fin w → Bool) :
    (w ≤ ∑ i : Fin w, if v i then (1 : Nat) else 0) ↔ ∀ i, v i = true := by
  simp only [Finset.sum_boole]
  let s : Finset (Fin w) := Finset.univ
  change w ≤ (s.filter fun i => v i = true).card ↔ _
  constructor
  · intro h i
    have hle := Finset.card_filter_le s (fun i => v i = true)
    have hs : s.card = w := by simp [s]
    have heq : (s.filter fun i => v i = true).card = s.card := by omega
    exact (Finset.card_filter_eq_iff.mp heq) i (by simp [s])
  · intro h
    rw [Finset.card_filter_eq_iff.mpr (fun i _ => h i)]
    simp [s]

@[simp] theorem accepts_iff (w : Nat) (input : Fin (w + w) → Bool) :
    (circuit w).Accepts input ↔
      ∀ i : Fin w, input ⟨i.val, by omega⟩ = input ⟨w + i.val, by omega⟩ := by
  rw [accepts_parallelThreshold_iff]
  rw [sum_bool_all]
  constructor
  · intro h i
    exact (bitCircuit_evaluation_output w i input).mp (h i)
  · intro h i
    exact (bitCircuit_evaluation_output w i input).mpr (h i)

/-- Equality of any two explicitly selected width-`w` fields in an ambient
input.  The graph is unchanged; only its input labels are relabelled. -/
abbrev fieldAt {N w : Nat} (left right : Fin w → Fin N) : IndexedCircuit N :=
  mapInputs (fun q : Fin (w + w) =>
    if h : q.val < w then left ⟨q.val, h⟩
    else right ⟨q.val - w, by omega⟩) (circuit w)

@[simp] theorem at_wellFormed {N w : Nat} (left right : Fin w → Fin N) :
    (fieldAt left right).WellFormed :=
  mapInputs_wellFormed _ (circuit w) (circuit_wellFormed w)

theorem at_depthAtMost {N w : Nat} (left right : Fin w → Fin N) :
    (fieldAt left right).DepthAtMost 6 :=
  mapInputs_depth _ (circuit w) 6 (circuit_depthAtMost w)

@[simp] theorem at_gateCount {N w : Nat} (left right : Fin w → Fin N) :
    (fieldAt left right).gateCount = 9 * w + 1 := circuit_gateCount w

@[simp] theorem accepts_at_iff {N w : Nat} (left right : Fin w → Fin N)
    (input : Fin N → Bool) :
    (fieldAt left right).Accepts input ↔ ∀ i, input (left i) = input (right i) := by
  rw [mapInputs_accepts, accepts_iff]
  constructor <;> intro h i
  · simpa using h i
  · simpa using h i

end

end RV.Extensions.UniformTC0.Routes.Leaves.FieldEquality
