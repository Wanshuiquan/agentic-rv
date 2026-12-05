module

public import Extensions.UniformTC0.Routes.Formula.DyadicStructuredFO

@[expose] public section

/-!
# Explicit source descriptors for real active-domain FO

The descriptor follows fixed formula syntax.  An active-domain quantifier has
exactly `capacity` children indexed by the physical occurrence slot number.
No finite-type equivalence or enumeration is used.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.RealSourceDescriptor

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit

universe u

/-- Source-node description with atomic circuits left as a parameter. -/
inductive Descriptor (Leaf : Type u) where
  | leaf : Leaf → Descriptor Leaf
  | const : Bool → Descriptor Leaf
  | neg : Descriptor Leaf → Descriptor Leaf
  | threshold (arity cutoff : Nat) (child : Fin arity → Descriptor Leaf) :
      Descriptor Leaf

/-- The information needed to answer a local node-kind query.  Children are
addressed separately by `childAt`, so this record contains no realized source
circuit. -/
inductive Head (Leaf : Type u) where
  | leaf : Leaf → Head Leaf
  | const : Bool → Head Leaf
  | neg : Head Leaf
  | threshold (arity cutoff : Nat) : Head Leaf

/-- Root descriptor, computable by one case split on fixed formula syntax. -/
def head {Leaf : Type u} : Descriptor Leaf → Head Leaf
  | .leaf a => .leaf a
  | .const b => .const b
  | .neg _ => .neg
  | .threshold arity cutoff _ => .threshold arity cutoff

/-- Numeric child selection.  The bounds test is the only decoding required
for a threshold child address. -/
def childAt {Leaf : Type u} : Descriptor Leaf → Nat → Option (Descriptor Leaf)
  | .leaf _, _ => none
  | .const _, _ => none
  | .neg body, i => if i = 0 then some body else none
  | .threshold arity _ child, i =>
      if h : i < arity then some (child ⟨i, h⟩) else none

/-- Follow an address slice from the formula root.  This exposes the exact
syntax-directed local navigation used by a direct-connection query. -/
def follow {Leaf : Type u} : List Nat → Descriptor Leaf → Option (Descriptor Leaf)
  | [], D => some D
  | i :: is, D => (childAt D i).bind (follow is)

@[simp] theorem childAt_neg_zero {Leaf : Type u} (body : Descriptor Leaf) :
    childAt (.neg body) 0 = some body := by
  simp [childAt]

@[simp] theorem childAt_threshold {Leaf : Type u} {arity cutoff : Nat}
    (child : Fin arity → Descriptor Leaf) (i : Fin arity) :
    childAt (.threshold arity cutoff child) i = some (child i) := by
  simp [childAt, i.isLt]

/-- Replace leaf descriptions by their concrete threshold circuits. -/
def realize {Leaf : Type u} {w : Nat} (leaf : Leaf → ThresholdCircuit w) :
    Descriptor Leaf → ThresholdCircuit w
  | .leaf a => leaf a
  | .const b => .const b
  | .neg body => .neg (realize leaf body)
  | .threshold arity cutoff child =>
      .threshold arity cutoff (fun i => realize leaf (child i))

/-- Explicit source recursion.  The environment contains only fixed physical
references.  At `exAdom`, child `i` assigns the bound variable to `slot i`. -/
noncomputable def describe {σ : Vocabulary} {Ref V : Type} {capacity : Nat}
    (slot : Fin capacity → Ref) :
    FOFormula σ V → (V → Ref) → Descriptor (IndexedAtom σ Ref capacity)
  | .atom a, ρ => .leaf (.arith (ArithAtom.rename ρ a))
  | .rel r z xs, ρ => .leaf (.rel r (ρ z) (fun i => ρ (xs i)))
  | .time x, ρ => .leaf (.time (ρ x))
  | .data x, ρ => .leaf (.data (ρ x))
  | .neg body, ρ => .neg (describe slot body ρ)
  | .conj left right, ρ =>
      .threshold 2 2 ![describe slot left ρ, describe slot right ρ]
  | .ex _, _ => .const false
  | .exAdom body, ρ =>
      .threshold capacity 1 (fun i =>
        .threshold 2 2 ![.leaf (.active i),
          describe slot body (FiniteExpansion.extendReference ρ (slot i))])

/-- Realizing the descriptor is exactly the established finite expansion
compiler. -/
theorem realize_describe {σ : Vocabulary} {Ref V : Type}
    {capacity w : Nat} (slot : Fin capacity → Ref)
    (leaf : IndexedAtom σ Ref capacity → ThresholdCircuit w)
    (φ : FOFormula σ V) (ρ : V → Ref) :
    realize leaf (describe slot φ ρ) =
      FiniteDomainFormula.compile leaf (FiniteExpansion.expand slot φ ρ) := by
  induction φ with
  | atom a => rfl
  | rel r z xs => rfl
  | time x => rfl
  | data x => rfl
  | neg body ih =>
      simp only [describe, realize, FiniteExpansion.expand,
        FiniteDomainFormula.compile]
      congr 1
      exact ih ρ
  | conj left right ihl ihr =>
      simp only [describe, realize, FiniteExpansion.expand, FiniteExpansion.andF,
        FiniteDomainFormula.compile, ThresholdCircuit.andMany]
      congr 1
      funext i
      fin_cases i
      · exact ihl ρ
      · exact ihr ρ
  | ex body => rfl
  | exAdom body ih =>
      simp only [describe, realize, FiniteExpansion.expand, FiniteExpansion.andF,
        FiniteDomainFormula.compile, ThresholdCircuit.orMany,
        ThresholdCircuit.andMany]
      congr 1
      funext i
      congr 1
      funext j
      fin_cases j
      · rfl
      · exact ih (FiniteExpansion.extendReference ρ (slot i))

/-- Descriptor evaluation has exact real source semantics under active-slot
coverage and correct concrete leaves. -/
theorem eval_realize_describe_iff_sat {σ : Vocabulary} {Ref V : Type}
    {capacity w : Nat} (slot : Fin capacity → Ref)
    (leaf : IndexedAtom σ Ref capacity → ThresholdCircuit w)
    (M : EventSequence σ) (value : Ref → ℝ) (active : Fin capacity → Prop)
    (hcover : FiniteExpansion.CoversActiveDomain M value slot active)
    (input : Fin w → Bool)
    (hleaf : ∀ a, (leaf a).eval input = true ↔
      IndexedAtom.Holds M value active a)
    (φ : FOFormula σ V) (hφ : OnlyAdom φ) (ρ : V → Ref) :
    (realize leaf (describe slot φ ρ)).eval input = true ↔
      FOFormula.sat M 0 (fun v => value (ρ v)) φ := by
  rw [realize_describe]
  rw [FiniteDomainFormula.eval_compile_iff
    (IndexedAtom.Holds M value active) leaf _ input hleaf]
  exact FiniteExpansion.expand_correct M value slot active hcover hφ ρ

/-- The concrete source tree used by normalized real FO is exactly this
syntax-directed descriptor with the existing arithmetic/database leaves. -/
theorem realize_concrete_eq_sourceTree {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    realize (structuredLeaf (σ := σ) (n := n) (N := N))
      (describe (occurrenceSlot (σ := σ) (n := n) (N := N)) ψ
        (environmentRef (σ := σ) (N := N))) =
      DyadicStructuredFO.sourceTree ψ hψ N := by
  rw [realize_describe]
  rfl

end RV.Extensions.UniformTC0.Routes.Formula.RealSourceDescriptor
