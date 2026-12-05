module

public import Extensions.UniformTC0.Routes.Formula.RealSourceDescriptor
public import Extensions.UniformTC0.Layout.Bridge

@[expose] public section

/-!
# Arithmetic active-domain occurrence slots

The old `Structured.occurrenceSlot` obtains a `Fin` enumeration from
`Fintype.equivFin`.  This layout instead uses a time prefix followed by the
explicit rectangular product
`relation × time × row × padded-argument`.  Its decoder is only comparison,
subtraction, quotient and remainder (through `finProdFinEquiv`).
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.ExplicitOccurrenceSlots

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.UniformTC0

/-- Padded number of active-domain candidates. -/
def slotCount (σ : Vocabulary) (N : Nat) : Nat :=
  N + Fintype.card σ.Rel * (N * (N * Layout.argumentSlots σ))

/-- The explicit padded slot count is polynomial in physical capacity. -/
theorem slotCount_poly (σ : Vocabulary) :
    Arithmetic.PolyBound (slotCount σ) := by
  change Arithmetic.PolyBound (fun N =>
    N + Fintype.card σ.Rel * (N * (N * Layout.argumentSlots σ)))
  exact Arithmetic.PolyBound.add Arithmetic.PolyBound.id
      (Arithmetic.PolyBound.mul
        (Arithmetic.PolyBound.const (Fintype.card σ.Rel))
        (Arithmetic.PolyBound.mul Arithmetic.PolyBound.id
          (Arithmetic.PolyBound.mul Arithmetic.PolyBound.id
            (Arithmetic.PolyBound.const (Layout.argumentSlots σ)))))

/-- Explicit product coordinate in the data suffix. -/
abbrev DataCoordinate (σ : Vocabulary) (N : Nat) :=
  Fin (Fintype.card σ.Rel) ×
    (Fin N × (Fin N × Fin (Layout.argumentSlots σ)))

/-- The nested product is flattened by explicit multiplication/division. -/
def dataEquiv {σ : Vocabulary} {N : Nat} :
    DataCoordinate σ N ≃
      Fin (Fintype.card σ.Rel * (N * (N * Layout.argumentSlots σ))) :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  ).trans finProdFinEquiv

/-- Rank a data coordinate in the suffix. -/
def rankData {σ : Vocabulary} {N : Nat} (p : DataCoordinate σ N) :
    Fin (Fintype.card σ.Rel * (N * (N * Layout.argumentSlots σ))) :=
  dataEquiv p

/-- Time-prefix injection. -/
def timeSlot {σ : Vocabulary} {N : Nat} (i : Fin N) : Fin (slotCount σ N) :=
  ⟨i, i.isLt.trans_le (Nat.le_add_right _ _)⟩

/-- Data-suffix injection. -/
def dataSlot {σ : Vocabulary} {N : Nat} (p : DataCoordinate σ N) :
    Fin (slotCount σ N) :=
  ⟨N + (rankData p).val, by
    simp only [slotCount]
    exact Nat.add_lt_add_left (rankData p).isLt N⟩

/-- Decode a suffix index by explicit product quotient/remainder. -/
def unrankData {σ : Vocabulary} {N : Nat}
    (i : Fin (slotCount σ N)) (h : N ≤ i.val) : DataCoordinate σ N :=
  let q : Fin (Fintype.card σ.Rel * (N * (N * Layout.argumentSlots σ))) :=
    ⟨i.val - N, by
      have hi := i.isLt
      simp only [slotCount] at hi
      omega⟩
  dataEquiv.symm q

@[simp] theorem unrankData_dataSlot {σ : Vocabulary} {N : Nat}
    (p : DataCoordinate σ N) :
    unrankData (dataSlot p) (by simp [dataSlot]) = p := by
  simp [unrankData, dataSlot, rankData]

/-- A padded coordinate either denotes its row argument, or (when the
argument coordinate is padding) a harmless timestamp reference from the same
product tuple.  Padding is separately declared inactive below. -/
def slotRef {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Fin (slotCount σ N) → ValueRef σ n N := fun i =>
  if h : i.val < N then
    occurrenceRef (.inl ⟨i.val, h⟩)
  else
    let p := unrankData i (Nat.le_of_not_gt h)
    let r := order p.1
    if ha : p.2.2.2.val < σ.arity r then
      occurrenceRef (.inr ⟨r, p.2.1, p.2.2.1, ⟨p.2.2.2.val, ha⟩⟩)
    else
      occurrenceRef (.inl p.2.1)

/-- Input-dependent activity.  Padded argument coordinates are false. -/
def slotActive {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) : Fin (slotCount σ N) → Prop := fun i =>
  if h : i.val < N then x.timeActive ⟨i.val, h⟩ = true
  else
    let p := unrankData i (Nat.le_of_not_gt h)
    let r := order p.1
    if ha : p.2.2.2.val < σ.arity r then
      x.timeActive p.2.1 = true ∧ x.rowActive p.2.1 r p.2.2.1 = true
    else False

@[simp] theorem slotRef_timeSlot {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Fin N) :
    slotRef (n := n) order (timeSlot i) = occurrenceRef (.inl i) := by
  simp [slotRef, timeSlot]

@[simp] theorem slotActive_timeSlot {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (i : Fin N) :
    slotActive order x (timeSlot i) ↔ x.timeActive i = true := by
  simp [slotActive, timeSlot]

@[simp] theorem slotRef_dataSlot {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (p : DataCoordinate σ N)
    (ha : p.2.2.2.val < σ.arity (order p.1)) :
    slotRef (n := n) order (dataSlot p) =
      occurrenceRef (.inr ⟨order p.1, p.2.1, p.2.2.1,
        ⟨p.2.2.2.val, ha⟩⟩) := by
  unfold slotRef
  rw [dif_neg (by simp [dataSlot])]
  rw [unrankData_dataSlot]
  rw [dif_pos ha]

@[simp] theorem slotActive_dataSlot {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (p : DataCoordinate σ N)
    (ha : p.2.2.2.val < σ.arity (order p.1)) :
    slotActive order x (dataSlot p) ↔
      x.timeActive p.2.1 = true ∧
        x.rowActive p.2.1 (order p.1) p.2.2.1 = true := by
  unfold slotActive
  rw [dif_neg (by simp [dataSlot])]
  rw [unrankData_dataSlot]
  rw [dif_pos ha]

/-- The arithmetic padded slots cover exactly the decoded real active domain. -/
theorem coversActiveDomain {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (hx : x.Valid) :
    FiniteExpansion.CoversActiveDomain (x.toEvent hx) x.refValue
      (slotRef (n := n) order) (slotActive order x) := by
  intro z
  rw [FixedInput.mem_toEvent_activeDomain_iff x hx z]
  constructor
  · rintro ⟨o, ho, hz⟩
    cases o with
    | inl i =>
        exact ⟨timeSlot i, by simpa using ho, by simpa using hz⟩
    | inr q =>
        obtain ⟨r, i, j, a⟩ := q
        let ri : Fin (Fintype.card σ.Rel) := order.symm r
        have hr : order ri = r := order.apply_symm_apply r
        let a' : Fin (σ.arity (order ri)) :=
          cast (congrArg (fun r => Fin (σ.arity r)) hr.symm) a
        let ai : Fin (Layout.argumentSlots σ) := Layout.argumentIndex a'
        let p : DataCoordinate σ N := (ri, (i, (j, ai)))
        have ha : ai.val < σ.arity (order ri) := by
          change a'.val < σ.arity (order ri)
          exact a'.isLt
        refine ⟨dataSlot p, ?_, ?_⟩
        · apply (slotActive_dataSlot order x p ha).2
          simpa [p, hr] using ho
        · rw [slotRef_dataSlot order p ha]
          change ((x.row i (order ri) j ⟨ai.val, ha⟩).value : ℝ) = z
          have haa : (⟨ai.val, ha⟩ : Fin (σ.arity (order ri))) = a' := by
            apply Fin.ext
            rfl
          rw [haa]
          have hsnd : a' ≍ a := by
            dsimp [a']
            exact cast_heq
              (congrArg (fun r => Fin (σ.arity r)) hr.symm) a
          have hpair : (⟨order ri, a'⟩ : Σ r, Fin (σ.arity r)) = ⟨r, a⟩ :=
            Sigma.ext hr hsnd
          calc
            ((x.row i (order ri) j a').value : ℝ) =
                ((x.row i r j a).value : ℝ) := by
              exact congrArg
                (fun q : Σ r, Fin (σ.arity r) => ((x.row i q.1 j q.2).value : ℝ))
                hpair
            _ = z := hz
  · rintro ⟨i, hi, hz⟩
    by_cases htime : i.val < N
    · refine ⟨.inl ⟨i.val, htime⟩, ?_, ?_⟩
      · simpa [slotActive, htime] using hi
      · simpa [slotRef, htime] using hz
    · let p := unrankData i (Nat.le_of_not_gt htime)
      let r := order p.1
      by_cases ha : p.2.2.2.val < σ.arity r
      · refine ⟨.inr ⟨r, p.2.1, p.2.2.1, ⟨p.2.2.2.val, ha⟩⟩, ?_, ?_⟩
        · simpa [slotActive, htime, p, r, ha] using hi
        · simpa [slotRef, htime, p, r, ha] using hz
      · simp [slotActive, htime, p, r, ha] at hi

/-- The syntax-directed descriptor instantiated with arithmetic slots has exact
real FO semantics.  The remaining boundary is solely the concrete circuit for
each arithmetic/database leaf. -/
theorem eval_descriptor_iff_sat {σ : Vocabulary} {n N w : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (leaf : IndexedAtom σ (ValueRef σ n N) (slotCount σ N) →
      ThresholdCircuit w)
    (x : FixedInput σ n N) (hx : x.Valid) (input : Fin w → Bool)
    (hleaf : ∀ a, (leaf a).eval input = true ↔
      IndexedAtom.Holds (x.toEvent hx) x.refValue (slotActive order x) a)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    (RealSourceDescriptor.realize leaf
      (RealSourceDescriptor.describe (slotRef (n := n) order) ψ
        (environmentRef (σ := σ) (N := N)))).eval input = true ↔
      FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) ψ := by
  rw [RealSourceDescriptor.eval_realize_describe_iff_sat
    (slotRef (n := n) order) leaf (x.toEvent hx) x.refValue
    (slotActive order x) (coversActiveDomain order x hx) input hleaf ψ hψ
    (environmentRef (σ := σ) (N := N))]
  have henv :
      (fun v => x.refValue (environmentRef (σ := σ) (N := N) v)) =
        extend x.realValuation x.queryTime := by
    funext v
    exact FixedInput.refValue_environmentRef x v
  rw [henv]

end RV.Extensions.UniformTC0.Routes.Formula.ExplicitOccurrenceSlots
