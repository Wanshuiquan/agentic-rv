module

public import Extensions.UniformTC0.LIA.Occurrences
public import Extensions.UniformTC0.Totalization
public import Extensions.Structured.FOCircuit

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured

noncomputable section

def integerEnvironmentRef {σ : Vocabulary} {n N : Nat} : Fin n → RatCell σ n N :=
  fun v => .inr (.inr v)

def expandedFO {σ : Vocabulary} {n : Nat}
    (ψ : EmbeddedFormula σ (Fin n)) (N : Nat) :=
  FiniteExpansion.expand (occurrenceCellSlot (σ := σ) (n := n) (N := N)) ψ
    (integerEnvironmentRef (σ := σ) (n := n) (N := N))

/-- Exact contract needed from the arithmetic and relational leaf compilers for
one fixed source formula.  Bounds are polynomial in the actual serialized bit
count and uniform over capacities, but only atoms occurring in the expansion
must satisfy them. -/
structure FOLeafFamily {σ : Vocabulary} {n : Nat}
    (ψ : EmbeddedFormula σ (Fin n)) where
  leaf : ∀ N,
    IndexedAtom σ (RatCell σ n N) (occurrenceCapacity σ N) →
      ThresholdCircuit (Fintype.card (Wire σ n N))
  depthBound : Nat
  sizeExponent : Nat
  sizeCoefficient : Nat
  sizeCoefficient_pos : 0 < sizeCoefficient
  depth_le : ∀ N a, AtomOccurs a (expandedFO ψ N) →
    (leaf N a).depth ≤ depthBound
  size_le : ∀ N a, AtomOccurs a (expandedFO ψ N) →
    (leaf N a).size ≤ sizeCoefficient *
      (Fintype.card (Wire σ n N) + 1) ^ sizeExponent
  correct : ∀ N (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x) a,
    AtomOccurs a (expandedFO ψ N) →
      ((leaf N a).eval x.wireBits = true ↔
        IndexedAtom.Holds (IntegerInput.toIntDatabase x) (fun c => (x.cell c).numerator)
          (occurrenceSlotActive x) a)

/-- Compile the finite expansion using its supplied leaf family. -/
noncomputable def compileFO {σ : Vocabulary} {n : Nat}
    {ψ : EmbeddedFormula σ (Fin n)} (F : FOLeafFamily ψ) (N : Nat) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  FiniteDomainFormula.compile (F.leaf N) (expandedFO ψ N)

theorem eval_compileFO {σ : Vocabulary} {n N : Nat}
    {ψ : EmbeddedFormula σ (Fin n)} (hψ : EmbeddedFormula.OnlyAdom ψ)
    (F : FOLeafFamily ψ) (x : FixedInput σ n N) (h : IntegerInput.IntegerValid x) :
    (compileFO F N).eval x.wireBits = true ↔
      EmbeddedFormula.sat (IntegerInput.toIntDatabase x) (IntegerInput.intValuation x) ψ := by
  unfold compileFO
  rw [eval_compile_iff_of_occurs
    (IndexedAtom.Holds (IntegerInput.toIntDatabase x) (fun c => (x.cell c).numerator) (occurrenceSlotActive x))]
  · unfold IntegerInput.intValuation
    simpa only [expandedFO, integerEnvironmentRef, FixedInput.cell] using
      (FiniteExpansion.expand_correct (IntegerInput.toIntDatabase x) (fun c => (x.cell c).numerator)
        (occurrenceCellSlot (σ := σ) (n := n) (N := N))
        (occurrenceSlotActive x) (coversIntegerActiveDomain x) hψ
        (integerEnvironmentRef (σ := σ) (N := N)))
  · intro a ha
    exact F.correct N x h a ha

/-- A leaf family for every fixed active-domain formula discharges the complete
structured active-domain FO circuit obligation. -/
theorem promiseFamily_of_leafFamily {σ : Vocabulary} {n : Nat}
    (ψ : EmbeddedFormula σ (Fin n)) (hψ : ψ.OnlyAdom)
    (F : FOLeafFamily ψ) :
    PromiseFamilyTC0 (fun N (x : FixedInput σ n N) => x.wireBits)
      (fun _ x => IntegerInput.IntegerValid x)
      (fun _ x => EmbeddedFormula.sat (IntegerInput.toIntDatabase x)
        (IntegerInput.intValuation x) ψ) := by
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
            (occurrenceCellSlot (σ := σ) (n := n) (N := N)) hψ
            (integerEnvironmentRef (σ := σ) (N := N))) F.depthBound)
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
          (occurrenceCellSlot (σ := σ) (n := n) (N := N)) hψ
          (integerEnvironmentRef (σ := σ) (N := N))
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

end
end RV.Extensions.UniformTC0.LIA
