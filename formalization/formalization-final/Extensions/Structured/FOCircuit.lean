module

public import Extensions.Structured.FiniteExpansion
public import Extensions.Structured.RelationalLeaves

@[expose] public section

/-!
# Circuit integration for active-domain first-order formulas

This module isolates the final composition contract.  A leaf family need only
bound and implement atoms which actually occur in the fixed expanded formula;
unrelated arithmetic syntax may have arbitrarily large complexity.  The
finite-domain compiler then supplies the Boolean and bounded-quantifier
structure, with all constants chosen before the capacity and input.
-/

namespace RV.Extensions.Structured

open RV.Extensions
open FiniteDomainFormula
open FiniteExpansion

universe u

/-- An atom occurs at a leaf of an already-enumerated finite formula. -/
def AtomOccurs {Atom : Type u} (a : Atom) : FiniteDomainFormula Atom → Prop
  | .atom b => a = b
  | .const _ => False
  | .neg φ => AtomOccurs a φ
  | .any _ body => ∃ i, AtomOccurs a (body i)
  | .all _ body => ∃ i, AtomOccurs a (body i)

/-- Correctness of finite-formula compilation only needs correctness of leaves
which occur in that formula. -/
theorem eval_compile_iff_of_occurs {Atom : Type u} {m : Nat}
    (truth : Atom → Prop) (leaf : Atom → ThresholdCircuit m)
    (φ : FiniteDomainFormula Atom) (x : Fin m → Bool)
    (hleaf : ∀ a, AtomOccurs a φ →
      ((leaf a).eval x = true ↔ truth a)) :
    (FiniteDomainFormula.compile leaf φ).eval x = true ↔
      FiniteDomainFormula.Holds truth φ := by
  induction φ with
  | atom a =>
      exact hleaf a rfl
  | const b =>
      cases b <;> simp [FiniteDomainFormula.compile,
        FiniteDomainFormula.Holds, ThresholdCircuit.eval]
  | neg φ ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.Holds,
        ThresholdCircuit.eval, Bool.not_eq_true_eq_eq_false]
      rw [← Bool.not_eq_true]
      exact not_congr (ih (fun a ha => hleaf a ha))
  | any arity body ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.Holds,
        ThresholdCircuit.eval_orMany]
      apply exists_congr
      intro i
      exact ih i (fun a ha => hleaf a ⟨i, ha⟩)
  | all arity body ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.Holds,
        ThresholdCircuit.eval_andMany]
      apply forall_congr'
      intro i
      exact ih i (fun a ha => hleaf a ⟨i, ha⟩)

/-- The usual depth bound, with the atomic premise restricted to occurring
leaves. -/
theorem depth_compile_le_of_occurs {Atom : Type u} {m : Nat}
    (leaf : Atom → ThresholdCircuit m) (φ : FiniteDomainFormula Atom)
    (d : Nat) (hleaf : ∀ a, AtomOccurs a φ → (leaf a).depth ≤ d) :
    (FiniteDomainFormula.compile leaf φ).depth ≤
      FiniteDomainFormula.logicalDepth φ + d := by
  induction φ with
  | atom a => simpa [FiniteDomainFormula.compile,
      FiniteDomainFormula.logicalDepth] using hleaf a rfl
  | const b => simp [FiniteDomainFormula.compile,
      FiniteDomainFormula.logicalDepth, ThresholdCircuit.depth]
  | neg φ ih =>
      simpa [FiniteDomainFormula.compile, FiniteDomainFormula.logicalDepth,
        ThresholdCircuit.depth, Nat.add_assoc] using
          Nat.add_le_add_left (ih (fun a ha => hleaf a ha)) 1
  | any arity body ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.logicalDepth,
        ThresholdCircuit.depth_orMany]
      have hs :
          Finset.univ.sup
              (fun i => (FiniteDomainFormula.compile leaf (body i)).depth) ≤
            Finset.univ.sup
              (fun i => FiniteDomainFormula.logicalDepth (body i)) + d := by
        refine Finset.sup_le ?_
        intro i hi
        exact (ih i (fun a ha => hleaf a ⟨i, ha⟩)).trans
          (Nat.add_le_add_right
            (Finset.le_sup
              (f := fun j => FiniteDomainFormula.logicalDepth (body j)) hi) d)
      simpa [Nat.add_assoc] using Nat.add_le_add_left hs 1
  | all arity body ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.logicalDepth,
        ThresholdCircuit.depth_andMany]
      have hs :
          Finset.univ.sup
              (fun i => (FiniteDomainFormula.compile leaf (body i)).depth) ≤
            Finset.univ.sup
              (fun i => FiniteDomainFormula.logicalDepth (body i)) + d := by
        refine Finset.sup_le ?_
        intro i hi
        exact (ih i (fun a ha => hleaf a ⟨i, ha⟩)).trans
          (Nat.add_le_add_right
            (Finset.le_sup
              (f := fun j => FiniteDomainFormula.logicalDepth (body j)) hi) d)
      simpa [Nat.add_assoc] using Nat.add_le_add_left hs 1

/-- The usual multiplicative size bound, restricted to occurring leaves. -/
theorem size_compile_le_of_occurs {Atom : Type u} {m : Nat}
    (leaf : Atom → ThresholdCircuit m) (φ : FiniteDomainFormula Atom)
    (B : Nat) (hB : 1 ≤ B)
    (hleaf : ∀ a, AtomOccurs a φ → (leaf a).size ≤ B) :
    (FiniteDomainFormula.compile leaf φ).size ≤
      FiniteDomainFormula.sizeBudget φ * B := by
  induction φ with
  | atom a => simpa [FiniteDomainFormula.compile,
      FiniteDomainFormula.sizeBudget] using hleaf a rfl
  | const b => simpa [FiniteDomainFormula.compile,
      FiniteDomainFormula.sizeBudget, ThresholdCircuit.size] using hB
  | neg φ ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.sizeBudget,
        ThresholdCircuit.size]
      calc
        1 + (FiniteDomainFormula.compile leaf φ).size ≤
            B + FiniteDomainFormula.sizeBudget φ * B :=
          Nat.add_le_add hB (ih (fun a ha => hleaf a ha))
        _ = (1 + FiniteDomainFormula.sizeBudget φ) * B := by
          simp [Nat.add_mul]
  | any arity body ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.sizeBudget,
        ThresholdCircuit.size_orMany]
      have hs :
          (∑ i, (FiniteDomainFormula.compile leaf (body i)).size) ≤
            ∑ i, FiniteDomainFormula.sizeBudget (body i) * B :=
        Finset.sum_le_sum fun i _ => ih i (fun a ha => hleaf a ⟨i, ha⟩)
      calc
        1 + ∑ i, (FiniteDomainFormula.compile leaf (body i)).size ≤
            B + ∑ i, FiniteDomainFormula.sizeBudget (body i) * B :=
          Nat.add_le_add hB hs
        _ = (1 + ∑ i, FiniteDomainFormula.sizeBudget (body i)) * B := by
          simp [Nat.add_mul, Finset.sum_mul]
  | all arity body ih =>
      simp only [FiniteDomainFormula.compile, FiniteDomainFormula.sizeBudget,
        ThresholdCircuit.size_andMany]
      have hs :
          (∑ i, (FiniteDomainFormula.compile leaf (body i)).size) ≤
            ∑ i, FiniteDomainFormula.sizeBudget (body i) * B :=
        Finset.sum_le_sum fun i _ => ih i (fun a ha => hleaf a ⟨i, ha⟩)
      calc
        1 + ∑ i, (FiniteDomainFormula.compile leaf (body i)).size ≤
            B + ∑ i, FiniteDomainFormula.sizeBudget (body i) * B :=
          Nat.add_le_add hB hs
        _ = (1 + ∑ i, FiniteDomainFormula.sizeBudget (body i)) * B := by
          simp [Nat.add_mul, Finset.sum_mul]

/-- The fixed finite expansion used for one active-domain FO formula. -/
noncomputable def expandedFO {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (N : Nat) :
    FiniteDomainFormula
      (IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N)) :=
  FiniteExpansion.expand (occurrenceSlot (σ := σ) (n := n) (N := N)) ψ
    (environmentRef (σ := σ) (N := N))

/-- Exact contract needed from the arithmetic and relational leaf compilers for
one fixed source formula.  Bounds are polynomial in the actual serialized bit
count and uniform over capacities, but only atoms occurring in the expansion
must satisfy them. -/
structure FOLeafFamily {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) where
  leaf : ∀ N,
    IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N) →
      StructuredCircuit σ n N
  depthBound : Nat
  sizeExponent : Nat
  sizeCoefficient : Nat
  sizeCoefficient_pos : 0 < sizeCoefficient
  depth_le : ∀ N a, AtomOccurs a (expandedFO ψ N) →
    (leaf N a).depth ≤ depthBound
  size_le : ∀ N a, AtomOccurs a (expandedFO ψ N) →
    (leaf N a).size ≤ sizeCoefficient *
      (Fintype.card (Wire σ n N) + 1) ^ sizeExponent
  correct : ∀ N (x : FixedInput σ n N) (h : x.Valid) a,
    AtomOccurs a (expandedFO ψ N) →
      ((leaf N a).eval x.wireBits = true ↔
        IndexedAtom.Holds (x.toEvent h) x.refValue
          (occurrenceSlotActive x) a)

/-- Each occurrence injects into the sign wire of its physical numeric cell. -/
def occurrenceWire {σ : Vocabulary} {n N : Nat} :
    Occurrence σ N → Wire σ n N
  | .inl i => .inr (.inl (.inl i, .inl ()))
  | .inr p => .inr (.inl (.inr (.inl p), .inl ()))

theorem occurrenceWire_injective {σ : Vocabulary} {n N : Nat} :
    Function.Injective (@occurrenceWire σ n N) := by
  intro a b h
  cases a <;> cases b <;> simp_all [occurrenceWire]

theorem occurrenceCapacity_le_wireCard (σ : Vocabulary) (n N : Nat) :
    occurrenceCapacity σ N ≤ Fintype.card (Wire σ n N) := by
  exact Fintype.card_le_of_injective occurrenceWire occurrenceWire_injective

/-- Compile the finite expansion using its supplied leaf family. -/
noncomputable def compileFO {σ : Vocabulary} {n : Nat}
    {ψ : FOFormula σ (Option (Fin n))} (F : FOLeafFamily ψ) (N : Nat) :
    StructuredCircuit σ n N :=
  FiniteDomainFormula.compile (F.leaf N) (expandedFO ψ N)

theorem eval_compileFO {σ : Vocabulary} {n N : Nat}
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    (F : FOLeafFamily ψ) (x : FixedInput σ n N) (h : x.Valid) :
    (compileFO F N).eval x.wireBits = true ↔
      FOFormula.sat (x.toEvent h) 0
        (extend x.realValuation x.queryTime) ψ := by
  unfold compileFO
  rw [eval_compile_iff_of_occurs
    (IndexedAtom.Holds (x.toEvent h) x.refValue (occurrenceSlotActive x))]
  · simpa only [expandedFO, FixedInput.refValue_environmentRef] using
      (FiniteExpansion.expand_correct (x.toEvent h) x.refValue
        (occurrenceSlot (σ := σ) (n := n) (N := N))
        (occurrenceSlotActive x) (x.coversActiveDomain h) hψ
        (environmentRef (σ := σ) (N := N)))
  · intro a ha
    exact F.correct N x h a ha

/-- A leaf family for every fixed active-domain formula discharges the complete
structured active-domain FO circuit obligation. -/
theorem structuredAdomFO_of_leafFamilies
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (families : ∀ (n : Nat) (ψ : FOFormula σ (Option (Fin n))),
      OnlyAdom ψ → FOLeafFamily ψ) :
    StructuredAdomFODataTC0Statement σ order := by
  intro n ψ hψ
  let F := families n ψ hψ
  let e := FiniteExpansion.expansionDepth ψ + 1
  let c := 4 ^ e * F.sizeCoefficient
  refine ⟨FiniteExpansion.expansionDepth ψ + F.depthBound,
    e + F.sizeExponent, c, ?_, ?_⟩
  · exact Nat.mul_pos (pow_pos (by omega) e) F.sizeCoefficient_pos
  · intro N
    refine ⟨compileFO F N, ?_, ?_, ?_⟩
    · exact (depth_compile_le_of_occurs (F.leaf N) (expandedFO ψ N)
          F.depthBound (F.depth_le N)).trans
        (Nat.add_le_add_right
          (FiniteExpansion.logicalDepth_expand_le
            (occurrenceSlot (σ := σ) (n := n) (N := N)) hψ
            (environmentRef (σ := σ) (N := N))) F.depthBound)
    · let W := Fintype.card (Wire σ n N)
      let O := occurrenceCapacity σ N
      let B := F.sizeCoefficient * (W + 1) ^ F.sizeExponent
      have hB : 1 ≤ B := by
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.ne_of_gt F.sizeCoefficient_pos)
            (pow_ne_zero _ (by omega)))
      have hformula :
          FiniteDomainFormula.sizeBudget (expandedFO ψ N) ≤
            (O + 4) ^ e := by
        exact FiniteExpansion.sizeBudget_expand_le
          (occurrenceSlot (σ := σ) (n := n) (N := N)) hψ
          (environmentRef (σ := σ) (N := N))
      have hOW : O ≤ W := occurrenceCapacity_le_wireCard σ n N
      have hbase : O + 4 ≤ 4 * (W + 1) := by omega
      calc
        (compileFO F N).size ≤
            FiniteDomainFormula.sizeBudget (expandedFO ψ N) * B :=
          size_compile_le_of_occurs (F.leaf N) (expandedFO ψ N) B hB
            (F.size_le N)
        _ ≤ (O + 4) ^ e * B := Nat.mul_le_mul_right B hformula
        _ ≤ (4 * (W + 1)) ^ e * B :=
          Nat.mul_le_mul_right B (Nat.pow_le_pow_left hbase e)
        _ = c * (W + 1) ^ (e + F.sizeExponent) := by
          simp only [B, c, Nat.mul_pow, pow_add]
          ring
    · intro x hx
      change (compileFO F N).eval x.wireBits = true ↔ _
      exact eval_compileFO hψ F x hx

end RV.Extensions.Structured
