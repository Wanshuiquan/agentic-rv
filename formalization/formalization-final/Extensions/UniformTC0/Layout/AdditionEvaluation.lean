module

public import Extensions.UniformTC0.Layout.AdditionCircuit
public import Extensions.UniformTC0.Layout.AdditionArithmetic

@[expose] public section

namespace RV.Extensions.UniformTC0.Layout.AdditionSpec

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

noncomputable section

/-- The arithmetic rank, transported only across the circuit's definitional gate-count equality. -/
def gateIndex {a b : Nat} (g : Gate a b) : Fin (circuit a b).gateCount :=
  Fin.cast (circuit_gateCount a b).symm (rank g)

@[simp] theorem gateIndex_val {a b : Nat} (g : Gate a b) :
    (gateIndex g).val = (rank g).val := rfl

@[simp] theorem unrank_gateIndex {a b : Nat} (g : Gate a b) :
    unrank (Fin.cast (circuit_gateCount a b) (gateIndex g)) = g := by
  simp [gateIndex]

@[simp] theorem circuit_edge_gateIndex_iff {a b : Nat} (parent child : Gate a b) :
    (circuit a b).edge (gateIndex parent) (gateIndex child) = true ↔
      Connected ⟨parent, child⟩ := by
  simpa [gateIndex, circuit] using
    (circuit_edge_eq_true_iff a b (rank parent) (rank child))

@[simp] theorem circuit_kind_gateIndex {a b : Nat} (g : Gate a b) :
    (circuit a b).kind (gateIndex g) = gateKind a b g := by
  simp [circuit, gateIndex]

@[simp] theorem connected_generate (a b : Nat) (j : Fin (columns a b))
    (child : Gate a b) :
    Connected ⟨generateGate a b j, child⟩ ↔
      child = leftGate a b j ∨ child = rightGate a b j := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    parityGate, outputGate, mkGate]

@[simp] theorem connected_propagate (a b : Nat) (j : Fin (columns a b))
    (child : Gate a b) :
    Connected ⟨propagateGate a b j, child⟩ ↔
      child = leftGate a b j ∨ child = rightGate a b j := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    parityGate, outputGate, mkGate]

@[simp] theorem connected_negLeft (a b : Nat) (j : Fin (columns a b))
    (child : Gate a b) :
    Connected ⟨negLeftGate a b j, child⟩ ↔ child = leftGate a b j := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    negLeftGate, parityGate, outputGate, mkGate]

@[simp] theorem connected_negRight (a b : Nat) (j : Fin (columns a b))
    (child : Gate a b) :
    Connected ⟨negRightGate a b j, child⟩ ↔ child = rightGate a b j := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    negRightGate, parityGate, outputGate, mkGate]

@[simp] theorem connected_negCarry (a b : Nat) (j : Fin (columns a b))
    (child : Gate a b) :
    Connected ⟨negCarryGate a b j, child⟩ ↔ child = carryGate a b j := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    negCarryGate, parityGate, outputGate, mkGate]

@[simp] theorem connected_interval (a b : Nat) (j i : Fin (columns a b))
    (hij : i.val < j.val) (child : Gate a b) :
    Connected ⟨intervalGate a b j i, child⟩ ↔
      child = generateGate a b i ∨
        ∃ h : Fin (columns a b), i.val < h.val ∧ h.val < j.val ∧
          child = propagateGate a b h := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    parityGate, outputGate, mkGate, hij]
  intro _
  exact hij

@[simp] theorem connected_carry (a b : Nat) (j : Fin (columns a b))
    (child : Gate a b) :
    Connected ⟨carryGate a b j, child⟩ ↔
      ∃ i : Fin (columns a b), i.val < j.val ∧ child = intervalGate a b j i := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    parityGate, outputGate, mkGate]

@[simp] theorem connected_output (a b : Nat) (j : Fin (columns a b))
    (child : Gate a b) :
    Connected ⟨outputGate a b j, child⟩ ↔
      ∃ v : Fin 4, child = parityGate a b j v := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    parityGate, outputGate, mkGate]

@[simp] theorem connected_parity (a b : Nat) (j : Fin (columns a b))
    (v : Fin 4) (child : Gate a b) :
    Connected ⟨parityGate a b j v, child⟩ ↔
      ∃ slot : Fin 3,
        child = literalGate a b j slot ((oddMask v).testBit slot.val) := by
  simp [Connected, generateGate, propagateGate, intervalGate, carryGate,
    parityGate, outputGate, mkGate]

@[simp] theorem edge_generate_iff (a b : Nat) (j : Fin (columns a b))
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (generateGate a b j)) child = true ↔
      child = gateIndex (leftGate a b j) ∨ child = gateIndex (rightGate a b j) := by
  classical
  simp [circuit, gateIndex, connected_generate]
  constructor
  · rintro (h | h)
    · left; rw [← rank_unrank child]; exact congrArg rank h
    · right; rw [← rank_unrank child]; exact congrArg rank h
  · rintro (rfl | rfl) <;> simp

@[simp] theorem edge_negLeft_iff (a b : Nat) (j : Fin (columns a b))
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (negLeftGate a b j)) child = true ↔
      child = gateIndex (leftGate a b j) := by
  classical
  simp [circuit, gateIndex, connected_negLeft]
  constructor
  · intro h
    rw [← rank_unrank child]
    exact congrArg rank h
  · rintro rfl
    simp

@[simp] theorem edge_negRight_iff (a b : Nat) (j : Fin (columns a b))
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (negRightGate a b j)) child = true ↔
      child = gateIndex (rightGate a b j) := by
  classical
  simp [circuit, gateIndex, connected_negRight]
  constructor
  · intro h; rw [← rank_unrank child]; exact congrArg rank h
  · rintro rfl; simp

@[simp] theorem edge_negCarry_iff (a b : Nat) (j : Fin (columns a b))
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (negCarryGate a b j)) child = true ↔
      child = gateIndex (carryGate a b j) := by
  classical
  simp [circuit, gateIndex, connected_negCarry]
  constructor
  · intro h; rw [← rank_unrank child]; exact congrArg rank h
  · rintro rfl; simp

@[simp] theorem edge_interval_iff (a b : Nat) (j i : Fin (columns a b))
    (hij : i.val < j.val) (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (intervalGate a b j i)) child = true ↔
      child = gateIndex (generateGate a b i) ∨
        ∃ h : Fin (columns a b), i.val < h.val ∧ h.val < j.val ∧
          child = gateIndex (propagateGate a b h) := by
  classical
  simp [circuit, gateIndex, connected_interval, hij]
  constructor
  · rintro (hc | ⟨h,hih,hhj,hc⟩)
    · left; rw [← rank_unrank child]; exact congrArg rank hc
    · right; refine ⟨h,hih,hhj,?_⟩
      rw [← rank_unrank child]; exact congrArg rank hc
  · rintro (rfl | ⟨h,hih,hhj,rfl⟩)
    · simp
    · exact Or.inr ⟨h,hih,hhj,by simp⟩

@[simp] theorem edge_carry_iff (a b : Nat) (j : Fin (columns a b))
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (carryGate a b j)) child = true ↔
      ∃ i : Fin (columns a b), i.val < j.val ∧ child = gateIndex (intervalGate a b j i) := by
  classical
  simp [circuit, gateIndex, connected_carry]
  constructor
  · rintro ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    rw [← rank_unrank child]
    exact congrArg rank hc
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp⟩

@[simp] theorem edge_output_iff (a b : Nat) (j : Fin (columns a b))
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (outputGate a b j)) child = true ↔
      ∃ v : Fin 4, child = gateIndex (parityGate a b j v) := by
  classical
  simp [circuit, gateIndex, connected_output]
  constructor
  · rintro ⟨v, hc⟩
    refine ⟨v, ?_⟩
    rw [← rank_unrank child]
    exact congrArg rank hc
  · rintro ⟨v, rfl⟩
    exact ⟨v, by simp⟩

@[simp] theorem edge_parity_iff (a b : Nat) (j : Fin (columns a b))
    (v : Fin 4) (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (parityGate a b j v)) child = true ↔
      ∃ slot : Fin 3,
        child = gateIndex
          (literalGate a b j slot ((oddMask v).testBit slot.val)) := by
  classical
  simp [circuit, gateIndex, connected_parity]
  constructor
  · rintro ⟨slot, hc⟩
    refine ⟨slot, ?_⟩
    rw [← rank_unrank child]
    exact congrArg rank hc
  · rintro ⟨slot, rfl⟩
    exact ⟨slot, by simp⟩

@[simp] theorem edge_propagate_iff (a b : Nat) (j : Fin (columns a b))
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (propagateGate a b j)) child = true ↔
      child = gateIndex (leftGate a b j) ∨ child = gateIndex (rightGate a b j) := by
  classical
  simp [circuit, gateIndex, connected_propagate]
  constructor
  · rintro (h | h)
    · left; rw [← rank_unrank child]; exact congrArg rank h
    · right; rw [← rank_unrank child]; exact congrArg rank h
  · rintro (rfl | rfl) <;> simp

theorem one_le_trueFanIn_iff {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate : Fin C.gateCount) :
    1 ≤ C.trueFanIn valuation gate ↔
      ∃ child, C.edge gate child = true ∧ valuation child = true := by
  classical
  unfold IndexedCircuit.trueFanIn
  constructor
  · intro h
    have hp : 0 < ∑ child : Fin C.gateCount,
        if C.edge gate child && valuation child then 1 else 0 := by omega
    change 0 < Finset.univ.sum (fun child =>
      if C.edge gate child && valuation child then 1 else 0) at hp
    obtain ⟨child, _, hc⟩ := (Finset.sum_pos_iff.mp hp)
    cases he : C.edge gate child <;> cases hv : valuation child <;>
      simp [he, hv] at hc
    exact ⟨child, he, hv⟩
  · rintro ⟨child, he, hv⟩
    have hp : 0 < Finset.univ.sum (fun q =>
        if C.edge gate q && valuation q then 1 else 0) :=
      Finset.sum_pos_iff.mpr ⟨child, Finset.mem_univ _, by simp [he, hv]⟩
    omega

/-- A two-child local connection has exactly the expected Boolean fan-in. -/
theorem trueFanIn_two {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate left right : Fin C.gateCount)
    (hne : left ≠ right)
    (hedge : ∀ child, C.edge gate child = true ↔ child = left ∨ child = right) :
    C.trueFanIn valuation gate =
      (if valuation left then 1 else 0) + (if valuation right then 1 else 0) := by
  classical
  unfold IndexedCircuit.trueFanIn
  simp only [Finset.sum_boole]
  have hfilter :
      Finset.univ.filter (fun child => (C.edge gate child && valuation child) = true) =
        ({left, right} : Finset (Fin C.gateCount)).filter (fun child => valuation child = true) := by
    ext child
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [Bool.and_eq_true, hedge child]
  rw [hfilter]
  by_cases hl : valuation left = true
  · by_cases hr : valuation right = true
    · have hf : ({left, right} : Finset (Fin C.gateCount)).filter
          (fun child => valuation child = true) = {left, right} := by
        apply Finset.filter_eq_self.mpr
        intro child hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> assumption
      rw [hf]
      simp [hne, hl, hr]
    · have hf : ({left, right} : Finset (Fin C.gateCount)).filter
          (fun child => valuation child = true) = {left} := by
        ext child
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, hv⟩
          rcases hc with rfl | rfl
          · rfl
          · exact (hr hv).elim
        · intro hc
          subst child
          exact ⟨Or.inl rfl, hl⟩
      rw [hf]
      simp [hl, hr]
  · by_cases hr : valuation right = true
    · have hf : ({left, right} : Finset (Fin C.gateCount)).filter
          (fun child => valuation child = true) = {right} := by
        ext child
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, hv⟩
          rcases hc with rfl | rfl
          · exact (hl hv).elim
          · rfl
        · intro hc
          subst child
          exact ⟨Or.inr rfl, hr⟩
      rw [hf]
      simp [hl, hr]
    · have hf : ({left, right} : Finset (Fin C.gateCount)).filter
          (fun child => valuation child = true) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro child hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> assumption
      rw [hf]
      simp [hl, hr]

/-- A one-child local connection has fan-in equal to that child's indicator. -/
theorem trueFanIn_one {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate child : Fin C.gateCount)
    (hedge : ∀ other, C.edge gate other = true ↔ other = child) :
    C.trueFanIn valuation gate = if valuation child then 1 else 0 := by
  classical
  unfold IndexedCircuit.trueFanIn
  simp only [Finset.sum_boole]
  have hfilter :
      Finset.univ.filter (fun other => (C.edge gate other && valuation other) = true) =
        ({child} : Finset (Fin C.gateCount)).filter (fun other => valuation other = true) := by
    ext other
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [Bool.and_eq_true, hedge other]
  rw [hfilter]
  by_cases hc : valuation child = true
  · have hf : ({child} : Finset (Fin C.gateCount)).filter
        (fun other => valuation other = true) = {child} := by
      apply Finset.filter_eq_self.mpr
      intro other hmem
      simp only [Finset.mem_singleton] at hmem
      subst other
      exact hc
    rw [hf]
    simp [hc]
  · have hf : ({child} : Finset (Fin C.gateCount)).filter
        (fun other => valuation other = true) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro other hmem
      simp only [Finset.mem_singleton] at hmem
      subst other
      simpa using hc
    rw [hf]
    simp [hc]

/-- If the children are exactly a finite set, reaching that set's cardinality
means that every child in the set evaluates to true. -/
theorem full_trueFanIn_iff {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate : Fin C.gateCount)
    (children : Finset (Fin C.gateCount))
    (hedge : ∀ child, C.edge gate child = true ↔ child ∈ children) :
    children.card ≤ C.trueFanIn valuation gate ↔
      ∀ child ∈ children, valuation child = true := by
  classical
  unfold IndexedCircuit.trueFanIn
  simp only [Finset.sum_boole]
  have hfilter :
      Finset.univ.filter (fun child => (C.edge gate child && valuation child) = true) =
        children.filter (fun child => valuation child = true) := by
    ext child
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    rw [hedge child]
  rw [hfilter]
  change children.card ≤ (children.filter (fun child => valuation child = true)).card ↔ _
  have hle := Finset.card_filter_le (s := children)
    (p := fun child => valuation child = true)
  constructor
  · intro h child hchild
    have heq : (children.filter (fun q => valuation q = true)).card = children.card :=
      Nat.le_antisymm hle h
    exact (Finset.card_filter_eq_iff.mp heq) child hchild
  · intro hall
    rw [Finset.card_filter_eq_iff.mpr hall]

def parityChildren (a b : Nat) (j : Fin (columns a b)) (v : Fin 4) :
    Finset (Fin (circuit a b).gateCount) :=
  Finset.univ.image (fun slot : Fin 3 =>
    gateIndex (literalGate a b j slot ((oddMask v).testBit slot.val)))

theorem gateIndex_injective {a b : Nat} : Function.Injective (@gateIndex a b) := by
  intro g h heq
  have hv := congrArg (Fin.cast (circuit_gateCount a b)) heq
  simp only [gateIndex, Fin.cast_cast, Fin.cast_eq_self] at hv
  exact gateEquiv.injective hv

theorem literalGate_index_injective (a b : Nat) (j : Fin (columns a b))
    (positive : Fin 3 → Bool) :
    Function.Injective (fun slot : Fin 3 =>
      gateIndex (literalGate a b j slot (positive slot))) := by
  intro x y hxy
  have hg := gateIndex_injective hxy
  fin_cases x <;> fin_cases y
  all_goals try rfl
  all_goals
    have ht := congrArg (fun g : Gate a b => g.tag.val) hg
    simp only [literalGate] at ht
    split at ht <;> split at ht <;>
      simp [leftGate, rightGate, carryGate, negLeftGate, negRightGate,
        negCarryGate, mkGate] at ht <;> norm_num at *


theorem parityChildren_card (a b : Nat) (j : Fin (columns a b)) (v : Fin 4) :
    (parityChildren a b j v).card = 3 := by
  classical
  unfold parityChildren
  rw [Finset.card_image_of_injective]
  · simp
  · exact literalGate_index_injective a b j
      (fun slot => (oddMask v).testBit slot.val)

@[simp] theorem edge_parity_mem_children (a b : Nat)
    (j : Fin (columns a b)) (v : Fin 4)
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (parityGate a b j v)) child = true ↔
      child ∈ parityChildren a b j v := by
  classical
  rw [edge_parity_iff]
  simp only [parityChildren, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨slot, rfl⟩
    exact ⟨slot, rfl⟩
  · rintro ⟨slot, hslot⟩
    exact ⟨slot, hslot.symm⟩

/-- A parity minterm is true exactly when its three selected literals are true. -/
theorem eval_parityGate_true_iff (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) (v : Fin 4) :
    (circuit a b).evaluation input (gateIndex (parityGate a b j v)) = true ↔
      ∀ slot : Fin 3,
        (circuit a b).evaluation input (gateIndex
          (literalGate a b j slot ((oddMask v).testBit slot.val))) = true := by
  have heq := (circuit a b).evaluation_isEvaluation input
    (gateIndex (parityGate a b j v))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, parityGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (parityGate a b j v)) =
    decide (3 ≤ (circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (parityGate a b j v))) at heq
  rw [heq, decide_eq_true_eq]
  have hthreshold :
      3 ≤ (circuit a b).trueFanIn ((circuit a b).evaluation input)
          (gateIndex (parityGate a b j v)) ↔
        ∀ child ∈ parityChildren a b j v,
          (circuit a b).evaluation input child = true := by
    rw [← parityChildren_card a b j v]
    exact full_trueFanIn_iff (circuit a b) _ _ (parityChildren a b j v)
      (edge_parity_mem_children a b j v)
  rw [hthreshold]
  constructor
  · intro hall slot
    apply hall
    exact Finset.mem_image.mpr ⟨slot, Finset.mem_univ _, rfl⟩
  · intro hall child hchild
    obtain ⟨slot, _, rfl⟩ := Finset.mem_image.mp hchild
    exact hall slot

/-- Changing only the selected output column leaves every gate value unchanged. -/
theorem circuitAt_evaluation_eq (a b : Nat) (j : Fin (columns a b))
    (input : Fin (a+b) → Bool) :
    (circuitAt a b j).evaluation input = (circuit a b).evaluation input := by
  rfl

@[simp] theorem circuitAt_output_evaluation (a b : Nat) (j : Fin (columns a b))
    (input : Fin (a+b) → Bool) :
    (circuitAt a b j).evaluation input (circuitAt a b j).output =
      (circuit a b).evaluation input (gateIndex (outputGate a b j)) := by
  rw [circuitAt_evaluation_eq]
  rfl

@[simp] theorem eval_leftGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (leftGate a b j)) =
      if h : j.val < a then input ((⟨j.val,h⟩ : Fin a).castAdd b) else false := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (leftGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  by_cases h : j.val < a
  · simpa [gateKind, leftGate, mkGate, h] using heq
  · simpa [gateKind, leftGate, mkGate, h] using heq

@[simp] theorem eval_rightGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (rightGate a b j)) =
      if h : j.val < b then input ((⟨j.val,h⟩ : Fin b).natAdd a) else false := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (rightGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  by_cases h : j.val < b
  · simpa [gateKind, rightGate, mkGate, h] using heq
  · simpa [gateKind, rightGate, mkGate, h] using heq

/-- The actual tag-2 threshold gate evaluates as conjunction. -/
theorem eval_generateGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (generateGate a b j)) =
      ((circuit a b).evaluation input (gateIndex (leftGate a b j)) &&
       (circuit a b).evaluation input (gateIndex (rightGate a b j))) := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (generateGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, generateGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (generateGate a b j)) =
    decide (2 ≤ (circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (generateGate a b j))) at heq
  apply Bool.eq_iff_iff.mpr
  rw [heq, decide_eq_true_eq, Bool.and_eq_true]
  have hfan := trueFanIn_two (circuit a b) ((circuit a b).evaluation input)
    (gateIndex (generateGate a b j)) (gateIndex (leftGate a b j))
    (gateIndex (rightGate a b j)) (by
      intro h
      have hv := congrArg Fin.val h
      simp [gateIndex, rank_val, leftGate, rightGate, mkGate] at hv
      have hc := columns_pos a b
      omega)
    (edge_generate_iff a b j)
  rw [hfan]
  cases hl : (circuit a b).evaluation input (gateIndex (leftGate a b j)) <;>
    cases hr : (circuit a b).evaluation input (gateIndex (rightGate a b j)) <;>
    simp [hl, hr]

/-- The actual tag-6 gate is Boolean negation of the padded left bit. -/
theorem eval_negLeftGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (negLeftGate a b j)) =
      !(circuit a b).evaluation input (gateIndex (leftGate a b j)) := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (negLeftGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, negLeftGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (negLeftGate a b j)) =
    decide ((circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (negLeftGate a b j)) = 0) at heq
  apply Bool.eq_iff_iff.mpr
  rw [heq, decide_eq_true_eq]
  have hfan := trueFanIn_one (circuit a b) ((circuit a b).evaluation input)
    (gateIndex (negLeftGate a b j)) (gateIndex (leftGate a b j))
    (edge_negLeft_iff a b j)
  rw [hfan]
  cases h : (circuit a b).evaluation input (gateIndex (leftGate a b j)) <;> simp [h]

theorem eval_negRightGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (negRightGate a b j)) =
      !(circuit a b).evaluation input (gateIndex (rightGate a b j)) := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (negRightGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, negRightGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (negRightGate a b j)) =
    decide ((circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (negRightGate a b j)) = 0) at heq
  apply Bool.eq_iff_iff.mpr
  rw [heq, decide_eq_true_eq]
  rw [trueFanIn_one (circuit a b) _ _ _ (edge_negRight_iff a b j)]
  cases h : (circuit a b).evaluation input (gateIndex (rightGate a b j)) <;> simp [h]

theorem eval_negCarryGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (negCarryGate a b j)) =
      !(circuit a b).evaluation input (gateIndex (carryGate a b j)) := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (negCarryGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, negCarryGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (negCarryGate a b j)) =
    decide ((circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (negCarryGate a b j)) = 0) at heq
  apply Bool.eq_iff_iff.mpr
  rw [heq, decide_eq_true_eq]
  rw [trueFanIn_one (circuit a b) _ _ _ (edge_negCarry_iff a b j)]
  cases h : (circuit a b).evaluation input (gateIndex (carryGate a b j)) <;> simp [h]

def intervalChildren (a b : Nat) (j i : Fin (columns a b)) :
    Finset (Fin (circuit a b).gateCount) :=
  insert (gateIndex (generateGate a b i))
    ((Finset.Ioo i j).image (fun h => gateIndex (propagateGate a b h)))

theorem intervalChildren_card (a b : Nat) (j i : Fin (columns a b))
    (hij : i.val < j.val) :
    (intervalChildren a b j i).card = j.val - i.val := by
  classical
  have hprop : Function.Injective
      (fun h : Fin (columns a b) => gateIndex (propagateGate a b h)) := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    simp [gateIndex, rank_val, propagateGate, mkGate] at hv
    exact Fin.eq_of_val_eq (by omega)
  have hgen : ∀ h : Fin (columns a b),
      gateIndex (generateGate a b i) ≠ gateIndex (propagateGate a b h) := by
    intro h heq
    have hv := congrArg Fin.val heq
    simp [gateIndex, rank_val, generateGate, propagateGate, mkGate] at hv
    have hc := columns_pos a b
    omega
  have hgen_not_mem : gateIndex (generateGate a b i) ∉
      (Finset.Ioo i j).image (fun h => gateIndex (propagateGate a b h)) := by
    intro hmem
    obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem
    exact hgen h hh.symm
  rw [intervalChildren, Finset.card_insert_of_notMem hgen_not_mem,
    Finset.card_image_of_injective _ hprop]
  simp only [Fin.card_Ioo]
  omega

@[simp] theorem edge_interval_mem_children (a b : Nat)
    (j i : Fin (columns a b)) (hij : i.val < j.val)
    (child : Fin (circuit a b).gateCount) :
    (circuit a b).edge (gateIndex (intervalGate a b j i)) child = true ↔
      child ∈ intervalChildren a b j i := by
  classical
  rw [edge_interval_iff a b j i hij]
  simp only [intervalChildren, Finset.mem_insert, Finset.mem_image,
    Finset.mem_Ioo]
  constructor
  · rintro (rfl | ⟨h, hih, hhj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, ⟨hih, hhj⟩, rfl⟩
  · rintro (rfl | ⟨h, ⟨hih, hhj⟩, heq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, hih, hhj, heq.symm⟩

/-- A tag-4 interval gate is true exactly when its generate bit and every
strictly intermediate propagate bit are true. -/
theorem eval_intervalGate_true_iff (a b : Nat) (input : Fin (a+b) → Bool)
    (j i : Fin (columns a b)) (hij : i.val < j.val) :
    (circuit a b).evaluation input (gateIndex (intervalGate a b j i)) = true ↔
      (circuit a b).evaluation input (gateIndex (generateGate a b i)) = true ∧
      ∀ h : Fin (columns a b), i.val < h.val → h.val < j.val →
        (circuit a b).evaluation input (gateIndex (propagateGate a b h)) = true := by
  have heq := (circuit a b).evaluation_isEvaluation input
    (gateIndex (intervalGate a b j i))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, intervalGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (intervalGate a b j i)) =
    decide (j.val - i.val ≤ (circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (intervalGate a b j i))) at heq
  rw [heq, decide_eq_true_eq, ← intervalChildren_card a b j i hij,
    full_trueFanIn_iff (circuit a b) _ _ (intervalChildren a b j i)
      (edge_interval_mem_children a b j i hij)]
  constructor
  · intro hall
    refine ⟨hall _ (Finset.mem_insert_self _ _), ?_⟩
    intro h hih hhj
    apply hall
    simp only [intervalChildren, Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo]
    exact Or.inr ⟨h, ⟨hih, hhj⟩, rfl⟩
  · rintro ⟨hgen, hprop⟩ child hchild
    simp only [intervalChildren, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Ioo] at hchild
    rcases hchild with rfl | ⟨h, ⟨hih, hhj⟩, rfl⟩
    · exact hgen
    · exact hprop h hih hhj

theorem eval_carryGate_true_iff (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (carryGate a b j)) = true ↔
      ∃ i : Fin (columns a b), i.val < j.val ∧
        (circuit a b).evaluation input (gateIndex (intervalGate a b j i)) = true := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (carryGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, carryGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (carryGate a b j)) =
    decide (1 ≤ (circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (carryGate a b j))) at heq
  rw [heq, decide_eq_true_eq, one_le_trueFanIn_iff]
  constructor
  · rintro ⟨child, hedge, hval⟩
    obtain ⟨i, hi, rfl⟩ := (edge_carry_iff a b j child).mp hedge
    exact ⟨i, hi, hval⟩
  · rintro ⟨i, hi, hval⟩
    exact ⟨gateIndex (intervalGate a b j i), (edge_carry_iff a b j _).mpr ⟨i,hi,rfl⟩, hval⟩

theorem eval_outputGate_true_iff (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (outputGate a b j)) = true ↔
      ∃ v : Fin 4, (circuit a b).evaluation input (gateIndex (parityGate a b j v)) = true := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (outputGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, outputGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (outputGate a b j)) =
    decide (1 ≤ (circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (outputGate a b j))) at heq
  rw [heq, decide_eq_true_eq, one_le_trueFanIn_iff]
  constructor
  · rintro ⟨child, hedge, hval⟩
    obtain ⟨v, rfl⟩ := (edge_output_iff a b j child).mp hedge
    exact ⟨v, hval⟩
  · rintro ⟨v, hval⟩
    exact ⟨gateIndex (parityGate a b j v), (edge_output_iff a b j _).mpr ⟨v,rfl⟩, hval⟩

/-- The actual tag-3 threshold gate evaluates as disjunction. -/
theorem eval_propagateGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (propagateGate a b j)) =
      ((circuit a b).evaluation input (gateIndex (leftGate a b j)) ||
       (circuit a b).evaluation input (gateIndex (rightGate a b j))) := by
  have heq := (circuit a b).evaluation_isEvaluation input (gateIndex (propagateGate a b j))
  unfold GateEquation at heq
  rw [circuit_kind_gateIndex] at heq
  simp only [gateKind, propagateGate, mkGate] at heq
  change (circuit a b).evaluation input (gateIndex (propagateGate a b j)) =
    decide (1 ≤ (circuit a b).trueFanIn ((circuit a b).evaluation input)
      (gateIndex (propagateGate a b j))) at heq
  apply Bool.eq_iff_iff.mpr
  rw [heq, decide_eq_true_eq, Bool.or_eq_true]
  have hfan := trueFanIn_two (circuit a b) ((circuit a b).evaluation input)
    (gateIndex (propagateGate a b j)) (gateIndex (leftGate a b j))
    (gateIndex (rightGate a b j)) (by
      intro h
      have hv := congrArg Fin.val h
      simp [gateIndex, rank_val, leftGate, rightGate, mkGate] at hv
      have hc := columns_pos a b
      omega)
    (edge_propagate_iff a b j)
  rw [hfan]
  cases hl : (circuit a b).evaluation input (gateIndex (leftGate a b j)) <;>
    cases hr : (circuit a b).evaluation input (gateIndex (rightGate a b j)) <;>
    simp [hl, hr]

def leftWord (a b : Nat) (input : Fin (a+b) → Bool) (j : Nat) : Bool :=
  if h : j < a then input ((⟨j, h⟩ : Fin a).castAdd b) else false

def rightWord (a b : Nat) (input : Fin (a+b) → Bool) (j : Nat) : Bool :=
  if h : j < b then input ((⟨j, h⟩ : Fin b).natAdd a) else false

@[simp] theorem eval_leftGate_eq_leftWord (a b : Nat)
    (input : Fin (a+b) → Bool) (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (leftGate a b j)) =
      leftWord a b input j.val := by
  simp [leftWord]

@[simp] theorem eval_rightGate_eq_rightWord (a b : Nat)
    (input : Fin (a+b) → Bool) (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (rightGate a b j)) =
      rightWord a b input j.val := by
  simp [rightWord]

def threeBit (x y z : Bool) (slot : Fin 3) : Bool :=
  match slot.val with
  | 0 => x
  | 1 => y
  | _ => z

/-- Evaluation of a selected literal, before specializing the odd-parity mask. -/
theorem eval_literalGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) (slot : Fin 3) (positive : Bool) :
    (circuit a b).evaluation input
        (gateIndex (literalGate a b j slot positive)) =
      if positive then
        threeBit
          ((circuit a b).evaluation input (gateIndex (leftGate a b j)))
          ((circuit a b).evaluation input (gateIndex (rightGate a b j)))
          ((circuit a b).evaluation input (gateIndex (carryGate a b j))) slot
      else
        !threeBit
          ((circuit a b).evaluation input (gateIndex (leftGate a b j)))
          ((circuit a b).evaluation input (gateIndex (rightGate a b j)))
          ((circuit a b).evaluation input (gateIndex (carryGate a b j))) slot := by
  fin_cases slot <;> cases positive <;>
    simp [literalGate, threeBit, eval_negLeftGate, eval_negRightGate,
      eval_negCarryGate]

/-- The four fixed masks are exactly the satisfying assignments of odd parity. -/
theorem oddMask_minterms (x y z : Bool) :
    (∃ v : Fin 4, ∀ slot : Fin 3,
      (if (oddMask v).testBit slot.val then threeBit x y z slot
       else !threeBit x y z slot) = true) ↔
      ((x != y) != z) = true := by
  cases x <;> cases y <;> cases z <;> decide

/-- The actual output OR computes odd parity of the two padded bits and carry. -/
theorem eval_outputGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (outputGate a b j)) =
      (((circuit a b).evaluation input (gateIndex (leftGate a b j)) !=
        (circuit a b).evaluation input (gateIndex (rightGate a b j))) !=
        (circuit a b).evaluation input (gateIndex (carryGate a b j))) := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_outputGate_true_iff, ← oddMask_minterms]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro slot
    have hs := (eval_parityGate_true_iff a b input j v).mp hv slot
    rw [eval_literalGate] at hs
    exact hs
  · rintro ⟨v, hv⟩
    refine ⟨v, (eval_parityGate_true_iff a b input j v).mpr ?_⟩
    intro slot
    rw [eval_literalGate]
    exact hv slot

/-- The actual carry-lookahead DAG computes the ripple carry at every column. -/
theorem eval_carryGate (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuit a b).evaluation input (gateIndex (carryGate a b j)) =
      AdditionArithmetic.boolCarry (leftWord a b input) (rightWord a b input) j.val := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_carryGate_true_iff,
    AdditionArithmetic.boolCarry_true_iff]
  constructor
  · rintro ⟨i, hij, hinterval⟩
    obtain ⟨hgen, hprop⟩ :=
      (eval_intervalGate_true_iff a b input j i hij).mp hinterval
    refine ⟨i.val, hij, ?_, ?_⟩
    · rw [eval_generateGate, Bool.and_eq_true,
        eval_leftGate_eq_leftWord, eval_rightGate_eq_rightWord] at hgen
      simpa only [Bool.and_eq_true] using hgen
    · intro h hih hhj
      have hhcol : h < columns a b := lt_trans hhj j.isLt
      let hf : Fin (columns a b) := ⟨h, hhcol⟩
      have hp := hprop hf hih hhj
      rw [eval_propagateGate, Bool.or_eq_true,
        eval_leftGate_eq_leftWord, eval_rightGate_eq_rightWord] at hp
      simpa only [Bool.or_eq_true] using hp
  · rintro ⟨i, hij, hgen, hprop⟩
    have hicol : i < columns a b := lt_trans hij j.isLt
    let fi : Fin (columns a b) := ⟨i, hicol⟩
    refine ⟨fi, hij, (eval_intervalGate_true_iff a b input j fi hij).mpr ?_⟩
    constructor
    · rw [eval_generateGate, Bool.and_eq_true,
        eval_leftGate_eq_leftWord, eval_rightGate_eq_rightWord]
      simpa only [Bool.and_eq_true] using hgen
    · intro h hih hhj
      rw [eval_propagateGate, Bool.or_eq_true,
        eval_leftGate_eq_leftWord, eval_rightGate_eq_rightWord]
      simpa only [Bool.or_eq_true] using (hprop h.val hih hhj)

/-- Every selected output column computes the corresponding full-adder sum bit. -/
theorem circuitAt_output_eq_boolSumBit (a b : Nat) (input : Fin (a+b) → Bool)
    (j : Fin (columns a b)) :
    (circuitAt a b j).evaluation input (circuitAt a b j).output =
      AdditionArithmetic.boolSumBit (leftWord a b input) (rightWord a b input) j.val := by
  rw [circuitAt_output_evaluation, eval_outputGate,
    eval_leftGate_eq_leftWord, eval_rightGate_eq_rightWord, eval_carryGate]
  rfl

theorem binaryValue_leftWord (a b : Nat) (input : Fin (a+b) → Bool) :
    Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) => leftWord a b input j.val) =
      Structured.Arithmetic.binaryValue
        (fun j : Fin a => input (j.castAdd b)) := by
  let x : Fin a → Bool := fun j => input (j.castAdd b)
  have ha : a ≤ max a b := le_max_left a b
  have hpad := Structured.Arithmetic.binaryValue_pad
    (a := a) (w := columns a b) (by simp only [columns]; omega) x
  rw [← hpad]
  congr 1

theorem binaryValue_rightWord (a b : Nat) (input : Fin (a+b) → Bool) :
    Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) => rightWord a b input j.val) =
      Structured.Arithmetic.binaryValue
        (fun j : Fin b => input (j.natAdd a)) := by
  let x : Fin b → Bool := fun j => input (j.natAdd a)
  have hb : b ≤ max a b := le_max_right a b
  have hpad := Structured.Arithmetic.binaryValue_pad
    (a := b) (w := columns a b) (by simp only [columns]; omega) x
  rw [← hpad]
  congr 1

/-- All output gates of the shared DAG, read through `circuitAt`, are exactly
an ordinary binary sum.  This is the vector result; the single default output
of `circuit` is only its highest column. -/
theorem allOutputs_binaryValue (a b : Nat) (input : Fin (a+b) → Bool) :
    Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) =>
          (circuitAt a b j).evaluation input (circuitAt a b j).output) =
      Structured.Arithmetic.binaryValue
          (fun j : Fin a => input (j.castAdd b)) +
        Structured.Arithmetic.binaryValue
          (fun j : Fin b => input (j.natAdd a)) := by
  have hleft : ∀ j, a ≤ j → leftWord a b input j = false := by
    intro j hj
    simp [leftWord, show ¬j < a by omega]
  have hright : ∀ j, b ≤ j → rightWord a b input j = false := by
    intro j hj
    simp [rightWord, show ¬j < b by omega]
  have hout := AdditionArithmetic.boolCarry_columns_eq_false
    (leftWord a b input) (rightWord a b input) a b hleft hright
  calc
    Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) =>
          (circuitAt a b j).evaluation input (circuitAt a b j).output) =
      Structured.Arithmetic.binaryValue
        (fun j : Fin (columns a b) =>
          AdditionArithmetic.boolSumBit
            (leftWord a b input) (rightWord a b input) j.val) := by
              congr 1
              funext j
              exact circuitAt_output_eq_boolSumBit a b input j
    _ = Structured.Arithmetic.binaryValue
          (fun j : Fin (columns a b) => leftWord a b input j.val) +
        Structured.Arithmetic.binaryValue
          (fun j : Fin (columns a b) => rightWord a b input j.val) :=
      AdditionArithmetic.binaryValue_boolSumBit
        (leftWord a b input) (rightWord a b input) (columns a b) hout
    _ = _ := by rw [binaryValue_leftWord, binaryValue_rightWord]

end

end RV.Extensions.UniformTC0.Layout.AdditionSpec
