module

public import Extensions.UniformTC0.Model.IndexedCircuit
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# A timed direct-connection uniformity interface

Mathlib has a finite multitape Turing-machine model with step-counted
execution, but no random-access DLOGTIME class.  We therefore choose a precise
binary-query presentation: a local circuit query contains the input length and
gate numbers in binary, and a fixed finite TM must answer it in time linear in
the encoded query length.  A bridge to a particular random-access DLOGTIME
machine convention is a separate theorem and is not claimed here.

The definition below contains an actual timed machine witness.  In particular,
an arbitrary Lean function, a computability assertion, or an unrestricted
oracle is not accepted as evidence of uniformity.
-/

open Computability Turing

namespace RV.Extensions.UniformTC0.Model

/-- Atomic queries for the direct-connection representation.  Numeric
parameters outside a circuit's ranges receive the answer `false`. -/
inductive LocalQuery where
  | gateExists (inputLength gate : Nat)
  | isOutput (inputLength gate : Nat)
  | isInput (inputLength gate inputIndex : Nat)
  | isConst (inputLength gate : Nat) (value : Bool)
  | isNeg (inputLength gate : Nat)
  | isThreshold (inputLength gate cutoff : Nat)
  | edge (inputLength parent child : Nat)
deriving DecidableEq

namespace LocalQuery

/-- A self-delimiting binary natural-number field. -/
def encodeField (value : Nat) : List Bool :=
  let bits := Computability.encodeNat value
  List.replicate bits.length true ++ false :: bits

@[simp] theorem encodeField_length (value : Nat) :
    (encodeField value).length =
      2 * (Computability.encodeNat value).length + 1 := by
  simp [encodeField]
  omega

/-- Prefix tags are fixed and every numeric field is self-delimiting. -/
def encode : LocalQuery → List Bool
  | .gateExists n gate => [false, false, false] ++ encodeField n ++ encodeField gate
  | .isOutput n gate => [false, false, true] ++ encodeField n ++ encodeField gate
  | .isInput n gate input =>
      [false, true, false] ++ encodeField n ++ encodeField gate ++ encodeField input
  | .isConst n gate value =>
      [false, true, true, value] ++ encodeField n ++ encodeField gate
  | .isNeg n gate => [true, false, false] ++ encodeField n ++ encodeField gate
  | .isThreshold n gate cutoff =>
      [true, false, true] ++ encodeField n ++ encodeField gate ++ encodeField cutoff
  | .edge n parent child =>
      [true, true, false] ++ encodeField n ++ encodeField parent ++ encodeField child

/-- Largest binary width of a numeric field appearing in a query. -/
def maxFieldWidth : LocalQuery → Nat
  | .gateExists n gate | .isOutput n gate | .isConst n gate _ | .isNeg n gate =>
      max (Computability.encodeNat n).length (Computability.encodeNat gate).length
  | .isInput n gate parameter | .isThreshold n gate parameter | .edge n gate parameter =>
      max (Computability.encodeNat n).length
        (max (Computability.encodeNat gate).length
          (Computability.encodeNat parameter).length)

/-- Constant overhead plus at most three self-delimiting numeric fields. -/
theorem encode_length_le (query : LocalQuery) :
    query.encode.length ≤ 7 + 6 * query.maxFieldWidth := by
  cases query <;> simp [encode, maxFieldWidth, encodeField_length] <;> omega

end LocalQuery

/-- The direct-connection truth table of an indexed family. -/
def localAnswer (family : (n : Nat) → IndexedCircuit n) : LocalQuery → Bool
  | .gateExists n gate => decide (gate < (family n).gateCount)
  | .isOutput n gate =>
      decide (∃ h : gate < (family n).gateCount,
        (⟨gate, h⟩ : Fin (family n).gateCount) = (family n).output)
  | .isInput n gate input =>
      decide (∃ hg : gate < (family n).gateCount, ∃ hi : input < n,
        (family n).kind ⟨gate, hg⟩ = .input ⟨input, hi⟩)
  | .isConst n gate value =>
      decide (∃ h : gate < (family n).gateCount,
        (family n).kind ⟨gate, h⟩ = .const value)
  | .isNeg n gate =>
      decide (∃ h : gate < (family n).gateCount,
        (family n).kind ⟨gate, h⟩ = .neg)
  | .isThreshold n gate cutoff =>
      decide (∃ h : gate < (family n).gateCount,
        (family n).kind ⟨gate, h⟩ = .threshold cutoff)
  | .edge n parent child =>
      decide (∃ hp : parent < (family n).gateCount,
        ∃ hc : child < (family n).gateCount,
          (family n).edge ⟨parent, hp⟩ ⟨child, hc⟩ = true)

/-- A fixed finite TM computes `function` in time linear in the length of its
self-delimiting binary query. -/
def ComputableInLinearQueryTime {α : Type}
    (encoding : α → List Bool) (function : α → Bool) : Prop :=
  ∃ machine : TM2ComputableInTime encoding Computability.encodeBool function,
    ∃ coefficient : Nat, 0 < coefficient ∧
      ∀ length, machine.time length ≤ coefficient * (length + 1)

/-- Timed binary direct-connection uniformity for an indexed circuit family. -/
def IsBinaryDirectConnectionUniform
    (family : (n : Nat) → IndexedCircuit n) : Prop :=
  ComputableInLinearQueryTime LocalQuery.encode (localAnswer family)

/-- Fixed-language TC0 with the timed binary direct-connection convention
documented above.  Relating this predicate to a separately formalized
random-access DLOGTIME definition remains an explicit bridge obligation. -/
def InBinaryDirectConnectionUniformTC0 (L : List Bool → Prop) : Prop :=
  ∃ family : (n : Nat) → IndexedCircuit n,
    IsBinaryDirectConnectionUniform family ∧
    ∃ depth exponent coefficient : Nat, 0 < coefficient ∧
      (∀ n, (family n).WellFormed) ∧
      (∀ n, (family n).DepthAtMost depth) ∧
      (∀ n, (family n).gateCount ≤ coefficient * (n + 1) ^ exponent) ∧
      ∀ n (input : Fin n → Bool),
        (family n).Accepts input ↔ L (List.ofFn input)

/-- Forgetting the timed local-query machine leaves the indexed nonuniform
TC0 statement. -/
theorem InBinaryDirectConnectionUniformTC0.toIndexedNonuniform
    {L : List Bool → Prop} (h : InBinaryDirectConnectionUniformTC0 L) :
    InIndexedNonuniformTC0 L := by
  rcases h with ⟨family, _, depth, exponent, coefficient, hcoefficient,
    hwellFormed, hdepth, hsize, hcorrect⟩
  exact ⟨family, depth, exponent, coefficient, hcoefficient,
    hwellFormed, hdepth, hsize, hcorrect⟩

end RV.Extensions.UniformTC0.Model
