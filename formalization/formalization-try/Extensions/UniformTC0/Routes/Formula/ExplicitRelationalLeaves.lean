module

public import Extensions.UniformTC0.Routes.Formula.ExplicitOccurrenceSlots
public import Extensions.Structured.Completion

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.ExplicitRelationalLeaves

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit
open ExplicitOccurrenceSlots

noncomputable section

/-- Data activity excludes the time prefix and rejects padded arguments. -/
def dataActive {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) : Fin (slotCount σ N) → Prop := fun s =>
  if h : s.val < N then False
  else
    let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    if ha : p.2.2.2.val < σ.arity r then
      x.timeActive p.2.1 = true ∧ x.rowActive p.2.1 r p.2.2.1 = true
    else False

/-- Circuit counterpart of `dataActive`, using only decoded masks. -/
def dataActiveCircuit {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Fin (slotCount σ N)) : StructuredCircuit σ n N :=
  if h : s.val < N then .const false
  else
    let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    if ha : p.2.2.2.val < σ.arity r then
      and2 (timeMaskCircuit p.2.1) (rowMaskCircuit r p.2.1 p.2.2.1)
    else .const false

@[simp] theorem eval_dataActiveCircuit {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (s : Fin (slotCount σ N)) :
    (dataActiveCircuit (n := n) order s).eval x.wireBits = true ↔
      dataActive order x s := by
  by_cases h : s.val < N
  · simp [dataActiveCircuit, dataActive, h, ThresholdCircuit.eval]
  · let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    by_cases ha : p.2.2.2.val < σ.arity r
    · simp [dataActiveCircuit, dataActive, h, p, r, ha, timeMaskCircuit,
        rowMaskCircuit, FixedInput.wireValue]
    · simp [dataActiveCircuit, dataActive, h, p, r, ha,
        ThresholdCircuit.eval]

@[simp] theorem dataActive_dataSlot {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (p : DataCoordinate σ N)
    (ha : p.2.2.2.val < σ.arity (order p.1)) :
    dataActive order x (dataSlot p) ↔
      x.timeActive p.2.1 = true ∧
        x.rowActive p.2.1 (order p.1) p.2.2.1 = true := by
  unfold dataActive
  rw [dif_neg (by simp [dataSlot])]
  rw [unrankData_dataSlot]
  rw [dif_pos ha]

/-- Exact data-domain characterization by arithmetic slots. -/
theorem mem_dataDomain_iff {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (hx : x.Valid) (z : ℝ) :
    z ∈ (x.toEvent hx).dataDomain ↔
      ∃ s : Fin (slotCount σ N), dataActive order x s ∧
        x.refValue (slotRef (n := n) order s) = z := by
  rw [mem_dataDomain]
  constructor
  · rintro ⟨t, ht, r, a, haFact, k, hk⟩
    obtain ⟨i, hi, hit, j, hj, hrow⟩ :=
      (FixedInput.mem_facts_iff x t r a).mp haFact
    let ri : Fin (Fintype.card σ.Rel) := order.symm r
    have hr : order ri = r := order.apply_symm_apply r
    let k' : Fin (σ.arity (order ri)) :=
      cast (congrArg (fun r => Fin (σ.arity r)) hr.symm) k
    let ai : Fin (Layout.argumentSlots σ) := Layout.argumentIndex k'
    let p : DataCoordinate σ N := (ri, (i, (j, ai)))
    have harg : ai.val < σ.arity (order ri) := by
      change k'.val < σ.arity (order ri)
      exact k'.isLt
    refine ⟨dataSlot p, ?_, ?_⟩
    · apply (dataActive_dataSlot order x p harg).2
      simpa [p, hr] using And.intro hi hj
    · rw [slotRef_dataSlot order p harg]
      change ((x.row i (order ri) j ⟨ai.val, harg⟩).value : ℝ) = z
      have hkk : (⟨ai.val, harg⟩ : Fin (σ.arity (order ri))) = k' := by
        apply Fin.ext
        rfl
      rw [hkk]
      have hsnd : k' ≍ k := by
        dsimp [k']
        exact cast_heq (congrArg (fun r => Fin (σ.arity r)) hr.symm) k
      have hpair : (⟨order ri, k'⟩ : Σ r, Fin (σ.arity r)) = ⟨r, k⟩ :=
        Sigma.ext hr hsnd
      calc
        ((x.row i (order ri) j k').value : ℝ) =
            ((x.row i r j k).value : ℝ) := by
          exact congrArg
            (fun q : Σ r, Fin (σ.arity r) => ((x.row i q.1 j q.2).value : ℝ))
            hpair
        _ = a k := (congrFun hrow k).symm
        _ = z := hk
  · rintro ⟨s, hs, hz⟩
    by_cases htime : s.val < N
    · simp [dataActive, htime] at hs
    · let p := unrankData s (Nat.le_of_not_gt htime)
      let r := order p.1
      by_cases harg : p.2.2.2.val < σ.arity r
      · have hs' : x.timeActive p.2.1 = true ∧
            x.rowActive p.2.1 r p.2.2.1 = true := by
          simpa [dataActive, htime, p, r, harg] using hs
        refine ⟨(x.time p.2.1).value,
          (FixedInput.mem_times_iff x _).mpr ⟨p.2.1, hs'.1, rfl⟩,
          r, (fun l => ((x.row p.2.1 r p.2.2.1 l).value : ℝ)), ?_,
          ⟨p.2.2.2.val, harg⟩, ?_⟩
        · exact (FixedInput.mem_facts_iff x _ r _).mpr
            ⟨p.2.1, hs'.1, rfl, p.2.2.1, hs'.2, rfl⟩
        · simpa [slotRef, htime, p, r, harg] using hz
      · simp [dataActive, htime, p, r, harg] at hs

/-- Explicit data leaf over the arithmetic slot layout. -/
def dataLeaf
    {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (q : ValueRef σ n N) : StructuredCircuit σ n N :=
  orMany (fun s : Fin (slotCount σ N) =>
    and2 (dataActiveCircuit order s) (eqC (slotRef order s) q))

@[simp] theorem eval_dataLeaf
    {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (heq : RationalEqualitySpec eqC) (x : FixedInput σ n N) (hx : x.Valid)
    (q : ValueRef σ n N) :
    (dataLeaf order eqC q).eval x.wireBits = true ↔
      x.refValue q ∈ (x.toEvent hx).dataDomain := by
  rw [mem_dataDomain_iff order x hx (x.refValue q)]
  simp [dataLeaf, heq x hx]

/-- Time and relation leaves were already rectangular `Fin N` loops; these
names make the enumeration-free interface explicit. -/
abbrev timeLeaf := @Structured.timeLeaf
abbrev relationLeaf := @Structured.relationLeaf

theorem depth_dataActiveCircuit_le {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Fin (slotCount σ N)) :
    (dataActiveCircuit (n := n) order s).depth ≤ 1 := by
  by_cases h : s.val < N
  · simp [dataActiveCircuit, h, ThresholdCircuit.depth]
  · let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    by_cases ha : p.2.2.2.val < σ.arity r
    · simp only [dataActiveCircuit, h, ↓reduceDIte, p, r, ha]
      exact (depth_and2_le _ _).trans (by rfl)
    · simp [dataActiveCircuit, h, p, r, ha, ThresholdCircuit.depth]

theorem size_dataActiveCircuit_le {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Fin (slotCount σ N)) :
    (dataActiveCircuit (n := n) order s).size ≤ 3 := by
  by_cases h : s.val < N
  · simp [dataActiveCircuit, h, ThresholdCircuit.size]
  · let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    by_cases ha : p.2.2.2.val < σ.arity r
    · simp [dataActiveCircuit, h, p, r, ha, timeMaskCircuit, rowMaskCircuit,
        inputWire, ThresholdCircuit.size]
    · simp [dataActiveCircuit, h, p, r, ha, ThresholdCircuit.size]

theorem depth_dataLeaf_le
    {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (deq : Nat) (heq : ∀ a b, (eqC a b).depth ≤ deq)
    (q : ValueRef σ n N) :
    (dataLeaf order eqC q).depth ≤ deq + 3 := by
  rw [dataLeaf, depth_orMany]
  have hs : Finset.univ.sup (fun s : Fin (slotCount σ N) =>
      (and2 (dataActiveCircuit order s) (eqC (slotRef order s) q)).depth) ≤
        deq + 2 := by
    refine Finset.sup_le ?_
    intro s _
    exact (depth_and2_le _ _).trans (by
      have ha := depth_dataActiveCircuit_le (n := n) order s
      have he := heq (slotRef order s) q
      omega)
  omega

theorem size_dataLeaf_le
    {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (Beq : Nat) (heq : ∀ a b, (eqC a b).size ≤ Beq)
    (q : ValueRef σ n N) :
    (dataLeaf order eqC q).size ≤
      1 + slotCount σ N * (Beq + 4) := by
  rw [dataLeaf, size_orMany]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _s : Fin (slotCount σ N), (Beq + 4) := by
      apply Finset.sum_le_sum
      intro s _
      simp only [size_and2]
      have ha := size_dataActiveCircuit_le (n := n) order s
      have he := heq (slotRef order s) q
      omega
    _ = slotCount σ N * (Beq + 4) := by simp

/-- Formula-independent explicit data-leaf size budget. -/
def dataLeafSizeBudget (σ : Vocabulary) (N : Nat) : Nat :=
  1 + slotCount σ N * (rationalEqualitySize N + 4)

theorem dataLeafSizeBudget_poly (σ : Vocabulary) :
    Arithmetic.PolyBound (dataLeafSizeBudget σ) := by
  unfold dataLeafSizeBudget
  exact Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 1)
    (Arithmetic.PolyBound.mul (slotCount_poly σ)
      (Arithmetic.PolyBound.add rationalEqualitySize_poly
        (Arithmetic.PolyBound.const 4)))

end
end RV.Extensions.UniformTC0.Routes.Formula.ExplicitRelationalLeaves
