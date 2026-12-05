module

public import Extensions.Structured.Occurrences
public import Extensions.Structured.Targets

@[expose] public section

/-!
# Concrete database leaves for the structured encoding

Time, data, relation, and occurrence-activity atoms are compiled by fixed
masked ORs over the padded layout.  Rational-value equality is the sole numeric
primitive supplied to this module.  Arithmetic atoms remain a separate leaf
compiler.
-/

namespace RV.Extensions.Structured

open RV.Extensions ThresholdCircuit

abbrev StructuredCircuit (σ : Vocabulary) (n N : Nat) :=
  ThresholdCircuit (Fintype.card (Wire σ n N))

/-- Semantic contract for a family of rational-value equality circuits. -/
def RationalEqualitySpec {σ : Vocabulary} {n N : Nat}
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N) : Prop :=
  ∀ (x : FixedInput σ n N) (h : x.Valid) (a b : ValueRef σ n N),
    (eqC a b).eval x.wireBits = true ↔ x.refValue a = x.refValue b

noncomputable def timeMaskCircuit {σ : Vocabulary} {n N : Nat} (i : Fin N) :
    StructuredCircuit σ n N :=
  inputWire (.inl i)

noncomputable def rowMaskCircuit {σ : Vocabulary} {n N : Nat}
    (r : σ.Rel) (i j : Fin N) : StructuredCircuit σ n N :=
  inputWire (.inr (.inr (.inl ⟨r, i, j⟩)))

/-- Circuit for the exact activity predicate used by finite expansion. -/
noncomputable def occurrenceActiveCircuit {σ : Vocabulary} {n N : Nat}
    (s : Fin (occurrenceCapacity σ N)) : StructuredCircuit σ n N :=
  match (Fintype.equivFin (Occurrence σ N)).symm s with
  | .inl i => timeMaskCircuit i
  | .inr ⟨r, i, j, _k⟩ => and2 (timeMaskCircuit i) (rowMaskCircuit r i j)

@[simp] theorem eval_occurrenceActiveCircuit {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) (s : Fin (occurrenceCapacity σ N)) :
    (occurrenceActiveCircuit (σ := σ) (n := n) s).eval x.wireBits = true ↔
      occurrenceSlotActive x s := by
  generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o
  cases o with
  | inl i =>
      simp [occurrenceActiveCircuit, occurrenceSlotActive, ho,
        timeMaskCircuit, FixedInput.wireValue]
  | inr p =>
      obtain ⟨r, i, j, k⟩ := p
      simp [occurrenceActiveCircuit, occurrenceSlotActive, ho,
        timeMaskCircuit, rowMaskCircuit, FixedInput.wireValue]

/-- A row-coordinate occurrence is active data; timestamp occurrences are not
part of the data domain. -/
def dataOccurrenceActive (x : FixedInput σ n N) : Occurrence σ N → Prop
  | .inl _ => False
  | .inr ⟨r, i, j, _k⟩ =>
      x.timeActive i = true ∧ x.rowActive i r j = true

noncomputable def dataSlotActive (x : FixedInput σ n N)
    (s : Fin (occurrenceCapacity σ N)) : Prop :=
  dataOccurrenceActive x ((Fintype.equivFin (Occurrence σ N)).symm s)

noncomputable def dataActiveCircuit {σ : Vocabulary} {n N : Nat}
    (s : Fin (occurrenceCapacity σ N)) : StructuredCircuit σ n N :=
  match (Fintype.equivFin (Occurrence σ N)).symm s with
  | .inl _ => .const false
  | .inr ⟨r, i, j, _k⟩ => and2 (timeMaskCircuit i) (rowMaskCircuit r i j)

@[simp] theorem eval_dataActiveCircuit {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) (s : Fin (occurrenceCapacity σ N)) :
    (dataActiveCircuit (σ := σ) (n := n) s).eval x.wireBits = true ↔
      dataSlotActive x s := by
  generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o
  cases o with
  | inl i =>
      simp [dataActiveCircuit, dataSlotActive, dataOccurrenceActive, ho,
        ThresholdCircuit.eval]
  | inr p =>
      obtain ⟨r, i, j, k⟩ := p
      simp [dataActiveCircuit, dataSlotActive, dataOccurrenceActive, ho,
        timeMaskCircuit, rowMaskCircuit, FixedInput.wireValue]

namespace FixedInput

variable {σ : Vocabulary} {n N : Nat}

@[simp] theorem refValue_mem_times_iff (x : FixedInput σ n N) (h : x.Valid)
    (q : ValueRef σ n N) :
    x.refValue q ∈ (x.toEvent h).times ↔
      ∃ i : Fin N, x.timeActive i = true ∧
        x.refValue (occurrenceRef (n := n) (Sum.inl i)) = x.refValue q := by
  change x.refValue q ∈ x.times ↔ _
  simpa using mem_times_iff x (x.refValue q)

@[simp] theorem refValue_mem_dataDomain_iff
    (x : FixedInput σ n N) (h : x.Valid) (q : ValueRef σ n N) :
    x.refValue q ∈ (x.toEvent h).dataDomain ↔
      ∃ s : Fin (occurrenceCapacity σ N),
        dataSlotActive x s ∧ x.refValue (occurrenceSlot s) = x.refValue q := by
  constructor
  · rw [mem_dataDomain]
    rintro ⟨t, ht, r, a, ha, k, hk⟩
    obtain ⟨i, hi, hit, j, hj, hrow⟩ := (mem_facts_iff x t r a).mp ha
    let o : Occurrence σ N := .inr ⟨r, i, j, k⟩
    let s : Fin (occurrenceCapacity σ N) := Fintype.equivFin (Occurrence σ N) o
    refine ⟨s, ?_, ?_⟩
    · simpa [s, o, dataSlotActive, dataOccurrenceActive] using And.intro hi hj
    · have hslot : occurrenceSlot s = occurrenceRef (n := n) o := by
        simp [occurrenceSlot, s]
      rw [hslot]
      calc
        x.refValue (occurrenceRef o) = ((x.row i r j k).value : ℝ) := by
          simp [o]
        _ = a k := (congrFun hrow k).symm
        _ = x.refValue q := hk
  · rintro ⟨s, hs, heq⟩
    generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o at hs heq
    cases o with
    | inl i => simp [dataSlotActive, dataOccurrenceActive, ho] at hs
    | inr p =>
        obtain ⟨r, i, j, k⟩ := p
        simp only [dataSlotActive, ho, dataOccurrenceActive] at hs
        rw [mem_dataDomain]
        refine ⟨(x.time i).value, (mem_times_iff x _).mpr ⟨i, hs.1, rfl⟩,
          r, (fun l => ((x.row i r j l).value : ℝ)), ?_, k, ?_⟩
        · exact (mem_facts_iff x _ r _).mpr
            ⟨i, hs.1, rfl, j, hs.2, rfl⟩
        · simpa [occurrenceSlot, ho] using heq

@[simp] theorem holds_refValue_iff (x : FixedInput σ n N) (h : x.Valid)
    (r : σ.Rel) (z : ValueRef σ n N)
    (xs : Fin (σ.arity r) → ValueRef σ n N) :
    RV.Holds (x.toEvent h) (x.refValue z) r (fun k => x.refValue (xs k)) ↔
      ∃ i : Fin N, x.timeActive i = true ∧
        x.refValue (occurrenceRef (n := n) (Sum.inl i)) = x.refValue z ∧
        ∃ j : Fin N, x.rowActive i r j = true ∧
          ∀ k, x.refValue
            (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩)) =
              x.refValue (xs k) := by
  constructor
  · rintro ⟨ht, ha⟩
    obtain ⟨i, hi, hit, j, hj, hrow⟩ :=
      (mem_facts_iff x (x.refValue z) r _).mp ha
    refine ⟨i, hi, ?_, j, hj, ?_⟩
    · simpa using hit
    · intro k
      simpa using (congrFun hrow k).symm
  · rintro ⟨i, hi, hit, j, hj, hrow⟩
    refine ⟨(mem_times_iff x _).mpr ⟨i, hi, by simpa using hit⟩, ?_⟩
    apply (mem_facts_iff x _ r _).mpr
    refine ⟨i, hi, by simpa using hit, j, hj, ?_⟩
    funext k
    simpa using (hrow k).symm

end FixedInput

/-- Time predicate: some active timestamp cell has equal rational value. -/
noncomputable def timeLeaf
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (q : ValueRef σ n N) : StructuredCircuit σ n N :=
  orMany (fun i : Fin N => and2 (timeMaskCircuit i)
    (eqC (occurrenceRef (n := n) (Sum.inl i)) q))

/-- Data predicate: some active row coordinate has equal rational value. -/
noncomputable def dataLeaf
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (q : ValueRef σ n N) : StructuredCircuit σ n N :=
  orMany (fun s : Fin (occurrenceCapacity σ N) =>
    and2 (dataActiveCircuit s) (eqC (occurrenceSlot s) q))

/-- Flattened relation predicate using explicit time and row masks. -/
noncomputable def relationLeaf
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (r : σ.Rel) (z : ValueRef σ n N)
    (xs : Fin (σ.arity r) → ValueRef σ n N) : StructuredCircuit σ n N :=
  orMany (fun i : Fin N => and2 (timeMaskCircuit i)
    (and2 (eqC (occurrenceRef (n := n) (Sum.inl i)) z)
      (orMany (fun j : Fin N => and2 (rowMaskCircuit r i j)
        (andMany (fun k => eqC
          (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩)) (xs k)))))))

@[simp] theorem eval_timeLeaf
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (heq : RationalEqualitySpec eqC) (x : FixedInput σ n N) (h : x.Valid)
    (q : ValueRef σ n N) :
    (timeLeaf eqC q).eval x.wireBits = true ↔
      x.refValue q ∈ (x.toEvent h).times := by
  rw [x.refValue_mem_times_iff h q]
  simp [timeLeaf, timeMaskCircuit, FixedInput.wireValue, heq x h]

@[simp] theorem eval_dataLeaf
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (heq : RationalEqualitySpec eqC) (x : FixedInput σ n N) (h : x.Valid)
    (q : ValueRef σ n N) :
    (dataLeaf eqC q).eval x.wireBits = true ↔
      x.refValue q ∈ (x.toEvent h).dataDomain := by
  rw [x.refValue_mem_dataDomain_iff h q]
  simp [dataLeaf, heq x h]

@[simp] theorem eval_relationLeaf
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (heq : RationalEqualitySpec eqC) (x : FixedInput σ n N) (h : x.Valid)
    (r : σ.Rel) (z : ValueRef σ n N)
    (xs : Fin (σ.arity r) → ValueRef σ n N) :
    (relationLeaf eqC r z xs).eval x.wireBits = true ↔
      RV.Holds (x.toEvent h) (x.refValue z) r (fun k => x.refValue (xs k)) := by
  rw [x.holds_refValue_iff h r z xs]
  simp [relationLeaf, timeMaskCircuit, rowMaskCircuit,
    FixedInput.wireValue, heq x h, and_assoc]

/-! ## Uniform circuit bounds -/

theorem depth_occurrenceActiveCircuit_le {σ : Vocabulary} {n N : Nat}
    (s : Fin (occurrenceCapacity σ N)) :
    (occurrenceActiveCircuit (σ := σ) (n := n) s).depth ≤ 1 := by
  generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o
  cases o with
  | inl i => simp [occurrenceActiveCircuit, ho, timeMaskCircuit,
      inputWire, ThresholdCircuit.depth]
  | inr p =>
      obtain ⟨r, i, j, k⟩ := p
      simp only [occurrenceActiveCircuit, ho]
      change (and2 (timeMaskCircuit i) (rowMaskCircuit r i j)).depth ≤ 1
      exact (depth_and2_le _ _).trans (by
        have ht : (timeMaskCircuit (σ := σ) (n := n) i).depth = 0 := rfl
        have hr : (rowMaskCircuit (σ := σ) (n := n) r i j).depth = 0 := rfl
        rw [ht, hr]
        omega)

theorem size_occurrenceActiveCircuit_le {σ : Vocabulary} {n N : Nat}
    (s : Fin (occurrenceCapacity σ N)) :
    (occurrenceActiveCircuit (σ := σ) (n := n) s).size ≤ 3 := by
  generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o
  cases o with
  | inl i => simp [occurrenceActiveCircuit, ho, timeMaskCircuit,
      inputWire, ThresholdCircuit.size]
  | inr p =>
      obtain ⟨r, i, j, k⟩ := p
      simp [occurrenceActiveCircuit, ho, timeMaskCircuit, rowMaskCircuit,
        inputWire, ThresholdCircuit.size]

theorem depth_dataActiveCircuit_le {σ : Vocabulary} {n N : Nat}
    (s : Fin (occurrenceCapacity σ N)) :
    (dataActiveCircuit (σ := σ) (n := n) s).depth ≤ 1 := by
  generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o
  cases o with
  | inl i => simp [dataActiveCircuit, ho, ThresholdCircuit.depth]
  | inr p =>
      obtain ⟨r, i, j, k⟩ := p
      simp only [dataActiveCircuit, ho]
      change (and2 (timeMaskCircuit i) (rowMaskCircuit r i j)).depth ≤ 1
      exact (depth_and2_le _ _).trans (by
        have ht : (timeMaskCircuit (σ := σ) (n := n) i).depth = 0 := rfl
        have hr : (rowMaskCircuit (σ := σ) (n := n) r i j).depth = 0 := rfl
        rw [ht, hr]
        omega)

theorem size_dataActiveCircuit_le {σ : Vocabulary} {n N : Nat}
    (s : Fin (occurrenceCapacity σ N)) :
    (dataActiveCircuit (σ := σ) (n := n) s).size ≤ 3 := by
  generalize ho : (Fintype.equivFin (Occurrence σ N)).symm s = o
  cases o with
  | inl i => simp [dataActiveCircuit, ho, ThresholdCircuit.size]
  | inr p =>
      obtain ⟨r, i, j, k⟩ := p
      simp [dataActiveCircuit, ho, timeMaskCircuit, rowMaskCircuit,
        inputWire, ThresholdCircuit.size]

theorem depth_timeLeaf_le
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (deq : Nat) (heq : ∀ a b, (eqC a b).depth ≤ deq)
    (q : ValueRef σ n N) :
    (timeLeaf eqC q).depth ≤ deq + 2 := by
  rw [timeLeaf, depth_orMany]
  have hs : Finset.univ.sup (fun i : Fin N =>
      (and2 (timeMaskCircuit i)
        (eqC (occurrenceRef (n := n) (Sum.inl i)) q)).depth) ≤ deq + 1 := by
    refine Finset.sup_le ?_
    intro i _
    exact (depth_and2_le _ _).trans (by
      have h := heq (occurrenceRef (n := n) (Sum.inl i)) q
      simp only [timeMaskCircuit, inputWire, ThresholdCircuit.depth]
      omega)
  omega

theorem size_timeLeaf_le
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (Beq : Nat) (heq : ∀ a b, (eqC a b).size ≤ Beq)
    (q : ValueRef σ n N) :
    (timeLeaf eqC q).size ≤ 1 + N * (Beq + 2) := by
  rw [timeLeaf, size_orMany]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin N, (Beq + 2) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [size_and2, timeMaskCircuit, inputWire, ThresholdCircuit.size]
      have h := heq (occurrenceRef (n := n) (Sum.inl i)) q
      omega
    _ = N * (Beq + 2) := by simp

theorem depth_dataLeaf_le
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (deq : Nat) (heq : ∀ a b, (eqC a b).depth ≤ deq)
    (q : ValueRef σ n N) :
    (dataLeaf eqC q).depth ≤ deq + 3 := by
  rw [dataLeaf, depth_orMany]
  have hs : Finset.univ.sup (fun s : Fin (occurrenceCapacity σ N) =>
      (and2 (dataActiveCircuit s) (eqC (occurrenceSlot s) q)).depth) ≤
        deq + 2 := by
    refine Finset.sup_le ?_
    intro s _
    exact (depth_and2_le _ _).trans (by
      have ha := depth_dataActiveCircuit_le (σ := σ) (n := n) s
      have he := heq (occurrenceSlot s) q
      omega)
  omega

theorem size_dataLeaf_le
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (Beq : Nat) (heq : ∀ a b, (eqC a b).size ≤ Beq)
    (q : ValueRef σ n N) :
    (dataLeaf eqC q).size ≤
      1 + occurrenceCapacity σ N * (Beq + 4) := by
  rw [dataLeaf, size_orMany]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _s : Fin (occurrenceCapacity σ N), (Beq + 4) := by
      apply Finset.sum_le_sum
      intro s _
      simp only [size_and2]
      have ha := size_dataActiveCircuit_le (σ := σ) (n := n) s
      have he := heq (occurrenceSlot s) q
      omega
    _ = occurrenceCapacity σ N * (Beq + 4) := by simp

theorem depth_relationLeaf_le
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (deq : Nat) (heq : ∀ a b, (eqC a b).depth ≤ deq)
    (r : σ.Rel) (z : ValueRef σ n N)
    (xs : Fin (σ.arity r) → ValueRef σ n N) :
    (relationLeaf eqC r z xs).depth ≤ deq + 6 := by
  rw [relationLeaf, depth_orMany]
  have hs : Finset.univ.sup (fun i : Fin N =>
      (and2 (timeMaskCircuit i)
        (and2 (eqC (occurrenceRef (n := n) (Sum.inl i)) z)
          (orMany (fun j : Fin N => and2 (rowMaskCircuit r i j)
            (andMany (fun k => eqC
              (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩))
              (xs k))))))).depth) ≤ deq + 5 := by
    refine Finset.sup_le ?_
    intro i _
    have htuple : ∀ j : Fin N,
        (andMany (fun k => eqC
          (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩)) (xs k))).depth ≤
          deq + 1 := by
      intro j
      rw [depth_andMany]
      have hk : Finset.univ.sup (fun k =>
          (eqC (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩))
            (xs k)).depth) ≤ deq :=
        Finset.sup_le (fun k _ => heq _ _)
      omega
    have hrows :
        (orMany (fun j : Fin N => and2 (rowMaskCircuit r i j)
          (andMany (fun k => eqC
            (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩))
            (xs k))))).depth ≤ deq + 3 := by
      rw [depth_orMany]
      have hj : Finset.univ.sup (fun j : Fin N =>
          (and2 (rowMaskCircuit r i j)
            (andMany (fun k => eqC
              (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩))
              (xs k)))).depth) ≤ deq + 2 := by
        refine Finset.sup_le ?_
        intro j _
        exact (depth_and2_le _ _).trans (by
          have ht := htuple j
          have hr : (rowMaskCircuit (σ := σ) (n := n) r i j).depth = 0 := rfl
          rw [hr]
          omega)
      omega
    have he := heq (occurrenceRef (n := n) (Sum.inl i)) z
    have hinner :
        (and2 (eqC (occurrenceRef (n := n) (Sum.inl i)) z)
          (orMany (fun j : Fin N => and2 (rowMaskCircuit r i j)
            (andMany (fun k => eqC
              (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩))
              (xs k)))))).depth ≤ deq + 4 :=
      (depth_and2_le _ _).trans (by omega)
    exact (depth_and2_le _ _).trans (by
      have ht : (timeMaskCircuit (σ := σ) (n := n) i).depth = 0 := rfl
      rw [ht]
      omega)
  omega

theorem size_relationLeaf_le
    (eqC : ValueRef σ n N → ValueRef σ n N → StructuredCircuit σ n N)
    (Beq : Nat) (heq : ∀ a b, (eqC a b).size ≤ Beq)
    (r : σ.Rel) (z : ValueRef σ n N)
    (xs : Fin (σ.arity r) → ValueRef σ n N) :
    (relationLeaf eqC r z xs).size ≤
      1 + N * (4 + Beq + N * (3 + σ.arity r * Beq)) := by
  rw [relationLeaf, size_orMany]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin N, (4 + Beq + N * (3 + σ.arity r * Beq)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [size_and2]
      have htime : (timeMaskCircuit (σ := σ) (n := n) i).size = 1 := rfl
      have he := heq (occurrenceRef (n := n) (Sum.inl i)) z
      have hrows :
          (orMany (fun j : Fin N => and2 (rowMaskCircuit r i j)
            (andMany (fun k => eqC
              (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩))
              (xs k))))).size ≤
            1 + N * (3 + σ.arity r * Beq) := by
        rw [size_orMany]
        apply Nat.add_le_add_left
        calc
          _ ≤ ∑ _j : Fin N, (3 + σ.arity r * Beq) := by
            apply Finset.sum_le_sum
            intro j _
            rw [size_and2, size_andMany]
            have hrow : (rowMaskCircuit (σ := σ) (n := n) r i j).size = 1 := rfl
            have htuple :
                ∑ k, (eqC
                  (occurrenceRef (n := n) (Sum.inr ⟨r, i, j, k⟩))
                  (xs k)).size ≤ σ.arity r * Beq := by
              calc
                _ ≤ ∑ _k : Fin (σ.arity r), Beq := by
                  apply Finset.sum_le_sum
                  intro k _
                  exact heq _ _
                _ = σ.arity r * Beq := by simp
            omega
          _ = N * (3 + σ.arity r * Beq) := by simp
      omega
    _ = N * (4 + Beq + N * (3 + σ.arity r * Beq)) := by simp

end RV.Extensions.Structured
