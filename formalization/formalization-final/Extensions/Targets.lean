module

public import Proof

@[expose] public section

/-!
# Precise semantic and complexity targets

These definitions specify propositions, not axioms or admitted theorems.
The semantic targets are proved in `Extensions.RQC.Collapse`; the TC0 target
remains open. No value of `ExternalAdomCollapse` is assumed by either target.

The semantic existence targets do not formalize the manuscript's stronger
claim of an algorithm producing the collapsed formula. An effective syntax
encoding and a computable compiler with correctness would be additional work.

The complexity target below explicitly means NONUNIFORM TC⁰: polynomial-size,
constant-depth, unweighted threshold circuit families on binary strings.
Uniform circuit generation is an additional obligation, not hidden in this
predicate. The input is a concrete self-delimiting binary encoding of rational
traces and supplied free-variable values. Denominators need not be reduced.
A parser with TC0 bounds for this exact encoding is an obligation, not a
consequence of the word "binary" or of sequential decoding correctness.
-/
namespace RV.Extensions

/-- Semantic active-domain collapse for arbitrary open FO formulas. -/
def FOCollapseStatement (σ : Vocabulary) : Prop :=
  ∀ (V : Type) (ψ : FOFormula σ V),
    ∃ χ : FOFormula σ V, OnlyAdom χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        FOFormula.sat M 0 ν ψ ↔ FOFormula.sat M 0 ν χ

/-- Remove one real existential from an active-domain-only formula.
This semantic contract is proved in `Extensions.RQC.Collapse`; it does not
assert an executable elimination algorithm. -/
def RealExistsEliminationStatement (σ : Vocabulary) : Prop :=
  ∀ (V : Type) (ψ : FOFormula σ (Option V)), OnlyAdom ψ →
    ∃ χ : FOFormula σ V, OnlyAdom χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        FOFormula.sat M 0 ν (.ex ψ) ↔ FOFormula.sat M 0 ν χ

/-- The final semantic translation, without an external-collapse premise.
The target formula is chosen before the trace, valuation, and timestamp. -/
def FinalCoreStatement (σ : Vocabulary) : Prop :=
  ∀ (V : Type) (φ : MFOLTL σ V),
    ∃ χ : FOFormula σ (Option V), OnlyAdom χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ) (t : ℝ), t ∈ M.times →
        (TemporalFormula.sat M t ν φ.val ↔
          FOFormula.sat M 0 (extend ν t) χ)

/-- Rational inputs use an integer numerator and a positive binary denominator.
No lowest-terms requirement, and hence no hidden gcd test, is imposed. -/
structure BinaryRat where
  numerator : Int
  denominator : Nat
  positive : 0 < denominator

def BinaryRat.value (q : BinaryRat) : ℚ :=
  (q.numerator : ℚ) / q.denominator

/-- Length-prefixed little-endian binary; the prefix length is unary in the
BIT length, not in the numeric value. Zero has empty payload. -/
def encodeNat (n : Nat) : List Bool :=
  List.replicate n.bits.length true ++ false :: n.bits

def BinaryRat.encode (q : BinaryRat) : List Bool :=
  [decide (q.numerator < 0)] ++ encodeNat q.numerator.natAbs ++
    encodeNat q.denominator

/-- Concrete finite rational input. Repeated facts are permitted; timestamps
must denote distinct rationals. The query time is a position of the trace. -/
structure RationalInput (σ : Vocabulary) (n : Nat) where
  length : Nat
  nonempty : 0 < length
  time : Fin length → BinaryRat
  time_injective : Function.Injective (fun i => (time i).value)
  snapshot : Fin length → (r : σ.Rel) → List (Fin (σ.arity r) → BinaryRat)
  query : Fin length
  valuation : Fin n → BinaryRat

noncomputable def RationalInput.toEvent {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) : EventSequence σ := by
  classical
  exact {
    times := Finset.univ.image (fun i => ((x.time i).value : ℝ))
    nonempty := ⟨((x.time ⟨0, x.nonempty⟩).value : ℝ),
      Finset.mem_image.mpr ⟨⟨0, x.nonempty⟩, Finset.mem_univ _, rfl⟩⟩
    snapshot := fun t r =>
      ((List.ofFn fun i : Fin x.length =>
        if ((x.time i).value : ℝ) = t then
          (x.snapshot i r).map (fun a j => ((a j).value : ℝ))
        else []).flatten).toFinset }

noncomputable def RationalInput.queryTime {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) : ℝ := (x.time x.query).value

noncomputable def RationalInput.realValuation {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) : Fin n → ℝ := fun i => (x.valuation i).value

/-- `order` is a fixed enumeration of the fixed vocabulary, not part of input.
Each list of relation facts is prefixed with its row count. Arity is fixed by σ.
Timestamp count, snapshots, query position and free valuation are all encoded. -/
def RationalInput.encode {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n) : List Bool :=
  encodeNat x.length ++
    (List.ofFn fun i : Fin x.length =>
      (x.time i).encode ++
        (List.ofFn fun j : Fin (Fintype.card σ.Rel) =>
          let r := order j
          encodeNat (x.snapshot i r).length ++
            ((x.snapshot i r).map fun a =>
              (List.ofFn fun k : Fin (σ.arity r) => (a k).encode).flatten).flatten
        ).flatten).flatten ++
    encodeNat x.query.val ++
    (List.ofFn fun i : Fin n => (x.valuation i).encode).flatten

/-- Total language: malformed strings reject. There is no truth bit, real
arithmetic oracle, or precomputed answer in this encoding. -/
def EvaluationLanguage {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : MFOLTL σ (Fin n))
    (bits : List Bool) : Prop :=
  ∃ x : RationalInput σ n, x.encode order = bits ∧
    TemporalFormula.sat x.toEvent x.queryTime x.realValuation φ.val

/-- Threshold FORMULAS (circuits without sharing). Constant-depth polynomial
size formulas are a concrete standard nonuniform TC⁰ model; gates have ordinary
Boolean semantics, not predicates over encoded traces. -/
inductive ThresholdCircuit (n : Nat) where
  | input : Fin n → ThresholdCircuit n
  | const : Bool → ThresholdCircuit n
  | neg : ThresholdCircuit n → ThresholdCircuit n
  | threshold (arity cutoff : Nat) (child : Fin arity → ThresholdCircuit n) :
      ThresholdCircuit n

namespace ThresholdCircuit

def eval {n : Nat} (input : Fin n → Bool) : ThresholdCircuit n → Bool
  | .input i => input i
  | .const b => b
  | .neg c => !(eval input c)
  | .threshold arity cutoff child =>
      decide (cutoff ≤ ∑ i : Fin arity, if eval input (child i) then 1 else 0)

def size {n : Nat} : ThresholdCircuit n → Nat
  | .input _ => 1
  | .const _ => 1
  | .neg c => 1 + size c
  | .threshold arity _ child => 1 + ∑ i : Fin arity, size (child i)

def depth {n : Nat} : ThresholdCircuit n → Nat
  | .input _ => 0
  | .const _ => 0
  | .neg c => 1 + depth c
  | .threshold _ _ child => 1 + Finset.univ.sup (fun i => depth (child i))

end ThresholdCircuit

/-- Constants d,k,c may depend on the fixed formula, but not on input length.
No restriction on how the family is generated is included: NONUNIFORM TC⁰. -/
def InNonuniformTC0 (L : List Bool → Prop) : Prop :=
  ∃ d k c : Nat, 0 < c ∧ ∀ n : Nat, ∃ C : ThresholdCircuit n,
    C.depth ≤ d ∧ C.size ≤ c * (n + 1) ^ k ∧
      ∀ x : Fin n → Bool, C.eval x = true ↔ L (List.ofFn x)

/-- Fixed-formula binary-rational data complexity, with a fixed schema/order. -/
def DataTC0Statement (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  ∀ (n : Nat) (φ : MFOLTL σ (Fin n)),
    InNonuniformTC0 (EvaluationLanguage order φ)

/-- Flattened FO evaluation on the SAME original binary input. -/
def FOEvaluationLanguage {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (bits : List Bool) : Prop :=
  ∃ x : RationalInput σ n, x.encode order = bits ∧
    FOFormula.sat x.toEvent 0 (extend x.realValuation x.queryTime) ψ

/-- Open circuit-construction obligation, including validity, parsing,
relation access and rational arithmetic. This proposition supplies no gates. -/
def AdomFODataTC0Statement (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  ∀ (n : Nat) (ψ : FOFormula σ (Option (Fin n))), OnlyAdom ψ →
    InNonuniformTC0 (FOEvaluationLanguage order ψ)

/-- The two unconditioned semantic/nonuniform-complexity goals together. -/
def FinalGoal (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  FinalCoreStatement σ ∧ DataTC0Statement σ order

end RV.Extensions
