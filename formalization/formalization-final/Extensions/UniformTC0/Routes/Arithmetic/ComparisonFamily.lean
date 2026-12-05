module

public import Extensions.UniformTC0.Model.Evaluation
public import Extensions.UniformTC0.Model.Unroll
public import Extensions.UniformTC0.Routes.FiniteSums
public import Extensions.UniformTC0.Routes.Totalization.WidthFamily
public import Extensions.Structured.Arithmetic.Comparison

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open IndexedCircuit
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

namespace UnsignedComparison

/-- Eight width-sized blocks and one final output gate. -/
def gateCount (w : Nat) : Nat := 8 * w + 1

def leftIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨i, by simp [gateCount]; omega⟩
def rightIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨w + i, by simp [gateCount]; omega⟩
def negLeftIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨2*w + i, by simp [gateCount]; omega⟩
def negRightIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨3*w + i, by simp [gateCount]; omega⟩
def bothZeroIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨4*w + i, by simp [gateCount]; omega⟩
def bothOneIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨5*w + i, by simp [gateCount]; omega⟩
def equalIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨6*w + i, by simp [gateCount]; omega⟩
def candidateIndex (w : Nat) (i : Fin w) : Fin (gateCount w) := ⟨7*w + i, by simp [gateCount]; omega⟩
def outputIndex (w : Nat) : Fin (gateCount w) := ⟨8*w, by simp [gateCount]⟩

/-- Gate kind by its closed arithmetic address. -/
def kind (w : Nat) (g : Fin (gateCount w)) : GateKind (w+w) :=
  if h₀ : g.val < 2*w then .input ⟨g.val, by omega⟩
  else if g.val < 4*w then .neg
  else if g.val < 6*w then .threshold 2
  else if g.val < 7*w then .threshold 1
  else if g.val < 8*w then .threshold (2 + (w - 1 - (g.val - 7*w)))
  else .threshold 1

/-- Direct connection table. Higher equal bits feed a candidate at bit `i`. -/
def connected (w parent child : Nat) : Prop :=
  (2*w ≤ parent ∧ parent < 3*w ∧ child = parent - 2*w) ∨
  (3*w ≤ parent ∧ parent < 4*w ∧ child = parent - 2*w) ∨
  (4*w ≤ parent ∧ parent < 5*w ∧
    (child = parent - 2*w ∨ child = parent - w)) ∨
  (5*w ≤ parent ∧ parent < 6*w ∧
    (child = parent - 5*w ∨ child = parent - 4*w)) ∨
  (6*w ≤ parent ∧ parent < 7*w ∧
    (child = parent - 2*w ∨ child = parent - w)) ∨
  (7*w ≤ parent ∧ parent < 8*w ∧
    (child = parent - 5*w ∨ child = parent - 6*w ∨
      (6*w ≤ child ∧ child < 7*w ∧ parent - 7*w < child - 6*w))) ∨
  (parent = 8*w ∧ 7*w ≤ child ∧ child < 8*w)

theorem connected_lt {w parent child : Nat} (h : connected w parent child) :
    child < parent := by
  rcases h with h | h | h | h | h | h | h
  · rcases h with ⟨_, _, rfl⟩; omega
  · rcases h with ⟨_, _, rfl⟩; omega
  · rcases h with ⟨_, _, h⟩; rcases h with rfl | rfl <;> omega
  · rcases h with ⟨_, _, h⟩; rcases h with rfl | rfl <;> omega
  · rcases h with ⟨_, _, h⟩; rcases h with rfl | rfl <;> omega
  · rcases h with ⟨_, _, h⟩
    rcases h with rfl | rfl | ⟨_, _, _⟩ <;> omega
  · omega

/-- Equal-width unsigned comparison as an actual indexed threshold DAG. -/
abbrev circuit (w : Nat) : IndexedCircuit (w+w) where
  gateCount := gateCount w
  kind := kind w
  edge parent child := by
    classical
    exact decide (connected w parent.val child.val)
  output := outputIndex w
  edge_lt := by
    classical
    intro parent child h
    exact connected_lt (of_decide_eq_true h)

@[simp] theorem circuit_gateCount (w : Nat) : (circuit w).gateCount = 8*w+1 := rfl
@[simp] theorem circuit_output (w : Nat) : (circuit w).output = outputIndex w := rfl
@[simp] theorem circuit_edge_iff (w : Nat) (parent child : Fin (gateCount w)) :
    (circuit w).edge parent child = true ↔ connected w parent.val child.val := by
  simp [circuit]

@[simp] theorem kind_left (w : Nat) (i : Fin w) :
    (circuit w).kind (leftIndex w i) = .input ⟨i.val, by omega⟩ := by
  have hi := i.isLt
  simp [circuit, kind, leftIndex, show i.val < 2*w by omega]

@[simp] theorem kind_right (w : Nat) (i : Fin w) :
    (circuit w).kind (rightIndex w i) = .input ⟨w+i.val, by omega⟩ := by
  have hi := i.isLt
  simp [circuit, kind, rightIndex, show w+i.val < 2*w by omega]

@[simp] theorem kind_negLeft (w : Nat) (i : Fin w) :
    (circuit w).kind (negLeftIndex w i) = .neg := by
  have hi := i.isLt
  simp [circuit, kind, negLeftIndex, show ¬ 2*w+i.val < 2*w by omega,
    show 2*w+i.val < 4*w by omega]

@[simp] theorem kind_negRight (w : Nat) (i : Fin w) :
    (circuit w).kind (negRightIndex w i) = .neg := by
  have hi := i.isLt
  simp [circuit, kind, negRightIndex, show ¬ 3*w+i.val < 2*w by omega,
    show 3*w+i.val < 4*w by omega]

@[simp] theorem kind_bothZero (w : Nat) (i : Fin w) :
    (circuit w).kind (bothZeroIndex w i) = .threshold 2 := by
  have hi := i.isLt
  simp [circuit, kind, bothZeroIndex, show ¬ 4*w+i.val < 2*w by omega,
    show ¬ 4*w+i.val < 4*w by omega, show 4*w+i.val < 6*w by omega]

@[simp] theorem kind_bothOne (w : Nat) (i : Fin w) :
    (circuit w).kind (bothOneIndex w i) = .threshold 2 := by
  have hi := i.isLt
  simp [circuit, kind, bothOneIndex, show ¬ 5*w+i.val < 2*w by omega,
    show ¬ 5*w+i.val < 4*w by omega, show 5*w+i.val < 6*w by omega]

@[simp] theorem kind_equal (w : Nat) (i : Fin w) :
    (circuit w).kind (equalIndex w i) = .threshold 1 := by
  have hi := i.isLt
  simp [circuit, kind, equalIndex, show ¬ 6*w+i.val < 2*w by omega,
    show ¬ 6*w+i.val < 4*w by omega, show ¬ 6*w+i.val < 6*w by omega,
    show 6*w+i.val < 7*w by omega]

@[simp] theorem kind_candidate (w : Nat) (i : Fin w) :
    (circuit w).kind (candidateIndex w i) = .threshold (2 + (w-1-i.val)) := by
  have hi := i.isLt
  simp [circuit, kind, candidateIndex, show ¬ 7*w+i.val < 2*w by omega,
    show ¬ 7*w+i.val < 4*w by omega, show ¬ 7*w+i.val < 6*w by omega,
    show ¬ 7*w+i.val < 7*w by omega, show 7*w+i.val < 8*w by omega]

@[simp] theorem kind_output (w : Nat) :
    (circuit w).kind (outputIndex w) = .threshold 1 := by
  simp [circuit, kind, outputIndex, show ¬ 8*w < 2*w by omega,
    show ¬ 8*w < 4*w by omega, show ¬ 8*w < 6*w by omega,
    show ¬ 8*w < 7*w by omega, show ¬ 8*w < 8*w by omega]

end UnsignedComparison

end
end RV.Extensions.UniformTC0.Routes.Arithmetic

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

@[simp] theorem edge_negLeft_iff (w : Nat) (i : Fin w)
    (child : Fin (gateCount w)) :
    (circuit w).edge (negLeftIndex w i) child = true ↔ child = leftIndex w i := by
  rw [circuit_edge_iff]
  simp [connected, negLeftIndex, leftIndex, Fin.ext_iff]
  omega

@[simp] theorem edge_negRight_iff (w : Nat) (i : Fin w)
    (child : Fin (gateCount w)) :
    (circuit w).edge (negRightIndex w i) child = true ↔ child = rightIndex w i := by
  rw [circuit_edge_iff]
  simp [connected, negRightIndex, rightIndex, Fin.ext_iff]
  omega

private theorem trueFanIn_single {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate child₀ : Fin C.gateCount)
    (h : ∀ child, C.edge gate child = true ↔ child = child₀) :
    C.trueFanIn valuation gate = if valuation child₀ then 1 else 0 := by
  classical
  unfold IndexedCircuit.trueFanIn
  rw [Finset.sum_eq_single child₀]
  · simp [h]
  · intro child _ hne
    simp [h child, hne]
  · simp

@[simp] theorem eval_left (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (leftIndex w i) = input ⟨i.val, by omega⟩ := by
  rw [(circuit w).evaluation_eq, kind_left]

@[simp] theorem eval_right (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (rightIndex w i) = input ⟨w+i.val, by omega⟩ := by
  rw [(circuit w).evaluation_eq, kind_right]

@[simp] theorem eval_negLeft (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (negLeftIndex w i) =
      !input ⟨i.val, by omega⟩ := by
  have hlt : (leftIndex w i).val < (negLeftIndex w i).val := by
    change i.val < 2*w+i.val
    omega
  rw [(circuit w).evaluation_eq, kind_negLeft,
    trueFanIn_single (circuit w) _ _ _ (edge_negLeft_iff w i)]
  simp [hlt]

@[simp] theorem eval_negRight (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (negRightIndex w i) =
      !input ⟨w+i.val, by omega⟩ := by
  have hlt : (rightIndex w i).val < (negRightIndex w i).val := by
    change w+i.val < 3*w+i.val
    omega
  rw [(circuit w).evaluation_eq, kind_negRight,
    trueFanIn_single (circuit w) _ _ _ (edge_negRight_iff w i)]
  simp [hlt]

end RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

@[simp] theorem edge_bothZero_iff (w : Nat) (i : Fin w) (child : Fin (gateCount w)) :
    (circuit w).edge (bothZeroIndex w i) child = true ↔
      child = negLeftIndex w i ∨ child = negRightIndex w i := by
  rw [circuit_edge_iff]
  simp [connected, bothZeroIndex, negLeftIndex, negRightIndex, Fin.ext_iff]
  omega

@[simp] theorem edge_bothOne_iff (w : Nat) (i : Fin w) (child : Fin (gateCount w)) :
    (circuit w).edge (bothOneIndex w i) child = true ↔
      child = leftIndex w i ∨ child = rightIndex w i := by
  rw [circuit_edge_iff]
  simp [connected, bothOneIndex, leftIndex, rightIndex, Fin.ext_iff]
  omega

@[simp] theorem edge_equal_iff (w : Nat) (i : Fin w) (child : Fin (gateCount w)) :
    (circuit w).edge (equalIndex w i) child = true ↔
      child = bothZeroIndex w i ∨ child = bothOneIndex w i := by
  rw [circuit_edge_iff]
  simp [connected, equalIndex, bothZeroIndex, bothOneIndex, Fin.ext_iff]
  omega

private theorem trueFanIn_two {n : Nat} (C : IndexedCircuit n)
    (valuation : Fin C.gateCount → Bool) (gate left right : Fin C.gateCount)
    (hne : left ≠ right)
    (h : ∀ child, C.edge gate child = true ↔ child = left ∨ child = right) :
    C.trueFanIn valuation gate =
      (if valuation left then 1 else 0) + (if valuation right then 1 else 0) := by
  classical
  unfold IndexedCircuit.trueFanIn
  simp only [Bool.and_eq_true]
  rw [Finset.sum_boole]
  cases hl : valuation left <;> cases hr : valuation right
  · rw [show Finset.univ.filter (fun x => C.edge gate x = true ∧ valuation x = true) = ∅ by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hv⟩
        rcases (h x).mp hx with rfl | rfl <;> simp_all
      · simp]
    simp
  · rw [show Finset.univ.filter (fun x => C.edge gate x = true ∧ valuation x = true) = {right} by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hv⟩
        rcases (h x).mp hx with rfl | rfl
        · simp_all
        · rfl
      · rintro rfl
        exact ⟨(h _).mpr (Or.inr rfl), hr⟩]
    simp [hl, hr]
  · rw [show Finset.univ.filter (fun x => C.edge gate x = true ∧ valuation x = true) = {left} by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hv⟩
        rcases (h x).mp hx with rfl | rfl
        · rfl
        · simp_all
      · rintro rfl
        exact ⟨(h _).mpr (Or.inl rfl), hl⟩]
    simp [hl, hr]
  · rw [show Finset.univ.filter (fun x => C.edge gate x = true ∧ valuation x = true) = {left, right} by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx, _⟩; exact (h x).mp hx
      · intro hx
        refine ⟨(h x).mpr hx, ?_⟩
        rcases hx with rfl | rfl <;> assumption]
    simp [hl, hr, hne]

@[simp] theorem eval_bothZero (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (bothZeroIndex w i) = true ↔
      input ⟨i.val, by omega⟩ = false ∧ input ⟨w+i.val, by omega⟩ = false := by
  have hne : negLeftIndex w i ≠ negRightIndex w i := by
    intro h
    have hv := congrArg Fin.val h
    change 2*w+i.val = 3*w+i.val at hv
    omega
  have hl : (negLeftIndex w i).val < (bothZeroIndex w i).val := by
    change 2*w+i.val < 4*w+i.val; omega
  have hr : (negRightIndex w i).val < (bothZeroIndex w i).val := by
    change 3*w+i.val < 4*w+i.val; omega
  rw [(circuit w).evaluation_eq, kind_bothZero,
    trueFanIn_two (circuit w) _ _ _ _ hne (edge_bothZero_iff w i)]
  by_cases hL : input ⟨i.val, by omega⟩ = false <;>
    by_cases hR : input ⟨w+i.val, by omega⟩ = false <;>
    simp [hL, hR, hl, hr, Bool.eq_true_of_not_eq_false]

@[simp] theorem eval_bothOne (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (bothOneIndex w i) = true ↔
      input ⟨i.val, by omega⟩ = true ∧ input ⟨w+i.val, by omega⟩ = true := by
  have hne : leftIndex w i ≠ rightIndex w i := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = w+i.val at hv
    omega
  have hl : (leftIndex w i).val < (bothOneIndex w i).val := by
    change i.val < 5*w+i.val; omega
  have hr : (rightIndex w i).val < (bothOneIndex w i).val := by
    change w+i.val < 5*w+i.val; omega
  rw [(circuit w).evaluation_eq, kind_bothOne,
    trueFanIn_two (circuit w) _ _ _ _ hne (edge_bothOne_iff w i)]
  by_cases hL : input ⟨i.val, by omega⟩ = true <;>
    by_cases hR : input ⟨w+i.val, by omega⟩ = true <;>
    simp [hL, hR, hl, hr, Bool.eq_false_of_not_eq_true]

@[simp] theorem eval_equal (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (equalIndex w i) = true ↔
      input ⟨i.val, by omega⟩ = input ⟨w+i.val, by omega⟩ := by
  have hne : bothZeroIndex w i ≠ bothOneIndex w i := by
    intro h
    have hv := congrArg Fin.val h
    change 4*w+i.val = 5*w+i.val at hv
    omega
  have hl : (bothZeroIndex w i).val < (equalIndex w i).val := by
    change 4*w+i.val < 6*w+i.val; omega
  have hr : (bothOneIndex w i).val < (equalIndex w i).val := by
    change 5*w+i.val < 6*w+i.val; omega
  rw [(circuit w).evaluation_eq, kind_equal,
    trueFanIn_two (circuit w) _ _ _ _ hne (edge_equal_iff w i)]
  by_cases hL : input ⟨i.val, by omega⟩ = true <;>
    by_cases hR : input ⟨w+i.val, by omega⟩ = true <;>
    simp [hL, hR, hl, hr, Bool.eq_false_of_not_eq_true]

end RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

open RV.Extensions.UniformTC0.Model

@[simp] theorem edge_candidate_iff (w : Nat) (i : Fin w) (child : Fin (gateCount w)) :
    (circuit w).edge (candidateIndex w i) child = true ↔
      child = negLeftIndex w i ∨ child = rightIndex w i ∨
        ∃ j : Fin w, i.val < j.val ∧ child = equalIndex w j := by
  rw [circuit_edge_iff]
  constructor
  · intro h
    change connected w (7*w+i.val) child.val at h
    rcases h with h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with ⟨_, _, h⟩
      rcases h with h | h | h
      · left; apply Fin.ext; simp [candidateIndex, negLeftIndex] at h ⊢; omega
      · right; left; apply Fin.ext; simp [candidateIndex, rightIndex] at h ⊢; omega
      · rcases h with ⟨hc0, hc1, hij⟩
        let j : Fin w := ⟨child.val - 6*w, by omega⟩
        refine Or.inr (Or.inr ⟨j, ?_, ?_⟩)
        · simp [j, candidateIndex] at hij ⊢
          omega
        · apply Fin.ext
          simp [j, equalIndex]
          omega
    · omega
  · intro h
    rcases h with rfl | rfl | ⟨j, hij, rfl⟩
    · right; right; right; right; right; left
      simp [candidateIndex, negLeftIndex]; omega
    · right; right; right; right; right; left
      simp [candidateIndex, rightIndex]; omega
    · right; right; right; right; right; left
      simp [candidateIndex, equalIndex]
      omega

@[simp] theorem edge_output_iff (w : Nat) (child : Fin (gateCount w)) :
    (circuit w).edge (outputIndex w) child = true ↔
      ∃ i : Fin w, child = candidateIndex w i := by
  rw [circuit_edge_iff]
  constructor
  · intro h
    change connected w (8*w) child.val at h
    rcases h with h | h | h | h | h | h | h <;> try omega
    rcases h with ⟨_, hc0, hc1⟩
    let i : Fin w := ⟨child.val - 7*w, by omega⟩
    exact ⟨i, by apply Fin.ext; simp [i, candidateIndex]; omega⟩
  · rintro ⟨i, rfl⟩
    right; right; right; right; right; right
    simp [outputIndex, candidateIndex]
    omega

end RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Totalization
open IndexedCircuit

noncomputable section

/-- Actual input length for two equal-width unsigned words. -/
def unsignedComparisonInputWidth (w : Nat) : Nat := w + w

/-- Recover the operand width from the actual input length. -/
def unsignedComparisonWidth (n : Nat) : Nat := n / 2

@[simp] theorem unsignedComparisonWidth_valid (w : Nat) :
    unsignedComparisonWidth (unsignedComparisonInputWidth w) = w := by
  unfold unsignedComparisonWidth unsignedComparisonInputWidth
  rw [show w + w = w * 2 by omega, Nat.mul_div_left w (by omega)]

/-- Actual-length family: even lengths select the concrete comparator and odd
lengths select a real one-gate false circuit. -/
def unsignedComparisonFamily (n : Nat) : IndexedCircuit n :=
  selectFamily unsignedComparisonInputWidth unsignedComparisonWidth
    UnsignedComparison.circuit n

@[simp] theorem unsignedComparisonFamily_valid (w : Nat) :
    unsignedComparisonFamily (unsignedComparisonInputWidth w) =
      UnsignedComparison.circuit w := by
  exact selectFamily_valid unsignedComparisonInputWidth unsignedComparisonWidth
    unsignedComparisonWidth_valid UnsignedComparison.circuit w

@[simp] theorem unsignedComparisonFamily_invalid (n : Nat)
    (h : ¬∃ w, unsignedComparisonInputWidth w = n) :
    unsignedComparisonFamily n = constantCircuit n false :=
  selectFamily_invalid unsignedComparisonInputWidth unsignedComparisonWidth
    UnsignedComparison.circuit n h

/-- Linear size, stated as a polynomial bound in the actual queried length. -/
theorem unsignedComparisonFamily_gateCount_le (n : Nat) :
    (unsignedComparisonFamily n).gateCount ≤ 9 * (n + 1) := by
  simpa [unsignedComparisonFamily, pow_one] using
    (selectFamily_size unsignedComparisonInputWidth unsignedComparisonWidth
      UnsignedComparison.circuit 9 1 (by omega) (fun w => by
        simp [unsignedComparisonInputWidth, UnsignedComparison.gateCount]
        omega) n)

/-- Complete local table. This equation is also the precise Route4 address
contract: valid even lengths use the closed arithmetic `connected` predicate,
and invalid lengths use the structural false-circuit table. -/
def unsignedComparisonLocalAnswer : LocalQuery → Bool :=
  Model.localAnswer unsignedComparisonFamily

theorem unsignedComparisonLocalAnswer_select (q : LocalQuery) :
    unsignedComparisonLocalAnswer q =
      if unsignedComparisonInputWidth (unsignedComparisonWidth (queryLength q)) =
          queryLength q then
        answerAt (UnsignedComparison.circuit (unsignedComparisonWidth (queryLength q))) q
      else constantLocalAnswer false q := by
  exact localAnswer_selectFamily unsignedComparisonInputWidth unsignedComparisonWidth
    UnsignedComparison.circuit q

end
end RV.Extensions.UniformTC0.Routes.Arithmetic


namespace RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private theorem candidateIndex_injective (w : Nat) : Function.Injective (candidateIndex w) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 7*w+i.val = 7*w+j.val at hv
  omega

private theorem equalIndex_injective (w : Nat) : Function.Injective (equalIndex w) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 6*w+i.val = 6*w+j.val at hv
  omega

private theorem trueFanIn_candidate (w : Nat)
    (v : Fin (gateCount w) → Bool) (i : Fin w) :
    (circuit w).trueFanIn v (candidateIndex w i) =
      (if v (negLeftIndex w i) then 1 else 0) +
      (if v (rightIndex w i) then 1 else 0) +
      ∑ j : Fin w, if i.val < j.val ∧ v (equalIndex w j) = true then 1 else 0 := by
  classical
  let a := negLeftIndex w i
  let b := rightIndex w i
  let e := equalIndex w
  have hne : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change 2*w+i.val = w+i.val at hv
    omega
  have hinj : Function.Injective e := equalIndex_injective w
  have ha : ∀ j, e j ≠ a := by
    intro j h
    have hv := congrArg Fin.val h
    change 6*w+j.val = 2*w+i.val at hv
    omega
  have hb : ∀ j, e j ≠ b := by
    intro j h
    have hv := congrArg Fin.val h
    change 6*w+j.val = w+i.val at hv
    omega
  have hs := RV.Extensions.UniformTC0.Routes.sum_two_points_family
    a b hne e hinj ha hb (fun j : Fin w => i.val < j.val) v
  unfold IndexedCircuit.trueFanIn
  rw [show (∑ x : Fin (gateCount w),
      if (circuit w).edge (candidateIndex w i) x && v x then 1 else 0) =
      ∑ x : Fin (gateCount w),
        if (((x = a ∨ x = b) ∨ ∃ j : Fin w, i.val < j.val ∧ e j = x) ∧
          v x = true) then 1 else 0 by
    apply Finset.sum_congr rfl
    intro x _
    have hsupport :
        (((x = a ∨ x = b) ∨ ∃ j : Fin w, i.val < j.val ∧ e j = x)) ↔
          (circuit w).edge (candidateIndex w i) x = true := by
      rw [edge_candidate_iff]
      simp only [a, b, e]
      aesop
    simp only [Bool.and_eq_true]
    rw [← circuit_edge_iff, ← hsupport]
    simp]
  exact hs

private theorem trueFanIn_output (w : Nat) (v : Fin (gateCount w) → Bool) :
    (circuit w).trueFanIn v (outputIndex w) =
      ∑ i : Fin w, if v (candidateIndex w i) then 1 else 0 := by
  classical
  unfold IndexedCircuit.trueFanIn
  apply RV.Extensions.UniformTC0.Routes.sum_embedding_support
    (candidateIndex w) (candidateIndex_injective w)
  · intro i
    have he : (circuit w).edge (outputIndex w) (candidateIndex w i) = true :=
      (edge_output_iff w _).mpr ⟨i, rfl⟩
    change decide (connected w (outputIndex w).val (candidateIndex w i).val) = true at he
    simp [he]
  · intro x hx
    have hfalse : (circuit w).edge (outputIndex w) x = false := by
      cases he : (circuit w).edge (outputIndex w) x
      · rfl
      · exfalso
        obtain ⟨i, hi⟩ := (edge_output_iff w x).mp he
        exact hx i hi.symm
    change (if (circuit w).edge (outputIndex w) x && v x then 1 else 0) = 0
    rw [hfalse]
    rfl

end RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private theorem higherSum_eq_card {w : Nat} (i : Fin w) (v : Fin w → Bool) :
    (∑ j : Fin w, if i.val < j.val ∧ v j = true then 1 else 0) =
      ((Finset.Ioi i).filter (fun j => v j = true)).card := by
  classical
  have hf : (Finset.Ioi i).filter (fun j => v j = true) =
      (Finset.univ : Finset (Fin w)).filter
        (fun j => i.val < j.val ∧ v j = true) := by
    ext j
    simp [Finset.mem_Ioi]
  rw [hf]
  simpa using
    (Finset.sum_boole (R := Nat)
      (s := (Finset.univ : Finset (Fin w)))
      (p := fun j : Fin w => i.val < j.val ∧ v j = true))

private theorem higherSum_le {w : Nat} (i : Fin w) (v : Fin w → Bool) :
    (∑ j : Fin w, if i.val < j.val ∧ v j = true then 1 else 0) ≤ w - 1 - i.val := by
  rw [higherSum_eq_card, ← Fin.card_Ioi i]
  exact Finset.card_filter_le _ _

private theorem higherSum_ge_iff {w : Nat} (i : Fin w) (v : Fin w → Bool) :
    w - 1 - i.val ≤
        (∑ j : Fin w, if i.val < j.val ∧ v j = true then 1 else 0) ↔
      ∀ j : Fin w, i.val < j.val → v j = true := by
  rw [higherSum_eq_card, ← Fin.card_Ioi i]
  constructor
  · intro h
    have heq : ((Finset.Ioi i).filter (fun j => v j = true)).card =
        (Finset.Ioi i).card :=
      Nat.le_antisymm (Finset.card_filter_le _ _) h
    have hall := Finset.card_filter_eq_iff.mp heq
    intro j hij
    exact hall j (by simpa using hij)
  · intro h
    have hall : ∀ j ∈ Finset.Ioi i, v j = true := by
      intro j hj
      exact h j (by simpa using hj)
    exact (Finset.card_filter_eq_iff.mpr hall).ge

private theorem sumBool_exists {w : Nat} (v : Fin w → Bool) :
    (1 ≤ ∑ i : Fin w, if v i then 1 else 0) ↔ ∃ i, v i = true := by
  constructor
  · intro h
    by_contra hnone
    push_neg at hnone
    have hzero : (∑ i : Fin w, if v i then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      cases hv : v i <;> simp_all
    omega
  · rintro ⟨i, hi⟩
    have hpos : 0 < ∑ j : Fin w, if v j then 1 else 0 := by
      rw [Finset.sum_pos_iff]
      exact ⟨i, Finset.mem_univ i, by simp [hi]⟩
    omega

@[simp] theorem eval_candidate (w : Nat) (input : Fin (w+w) → Bool) (i : Fin w) :
    (circuit w).evaluation input (candidateIndex w i) = true ↔
      input ⟨i.val, by omega⟩ = false ∧
      input ⟨w+i.val, by omega⟩ = true ∧
      ∀ j : Fin w, i.val < j.val →
        input ⟨j.val, by omega⟩ = input ⟨w+j.val, by omega⟩ := by
  rw [(circuit w).evaluation_eq, kind_candidate,
    trueFanIn_candidate w]
  simp only [decide_eq_true_eq]
  have hn : (negLeftIndex w i).val < (candidateIndex w i).val := by
    change 2*w+i.val < 7*w+i.val; omega
  have hr : (rightIndex w i).val < (candidateIndex w i).val := by
    change w+i.val < 7*w+i.val; omega
  have he (j : Fin w) : (equalIndex w j).val < (candidateIndex w i).val := by
    change 6*w+j.val < 7*w+i.val; omega
  simp only [hn, hr, he, ↓reduceDIte, eval_negLeft, eval_right, eval_equal]
  let S : Nat :=
    ∑ j : Fin w, if i.val < j.val ∧
      input ⟨j.val, by omega⟩ = input ⟨w+j.val, by omega⟩ then 1 else 0
  have hleS : S ≤ w - 1 - i.val := by
    simpa [S] using higherSum_le i (fun j =>
      decide (input ⟨j.val, by omega⟩ = input ⟨w+j.val, by omega⟩))
  have hiffS :
      w - 1 - i.val ≤ S ↔
        ∀ j : Fin w, i.val < j.val →
          input ⟨j.val, by omega⟩ = input ⟨w+j.val, by omega⟩ := by
    simpa [S] using higherSum_ge_iff i (fun j =>
      decide (input ⟨j.val, by omega⟩ = input ⟨w+j.val, by omega⟩))
  change 2 + (w - 1 - i.val) ≤
      (if !input ⟨i.val, by omega⟩ then 1 else 0) +
        (if input ⟨w+i.val, by omega⟩ then 1 else 0) + S ↔ _
  cases hL : input ⟨i.val, by omega⟩ <;>
    cases hR : input ⟨w+i.val, by omega⟩
  · simp only [hL, hR, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      false_and, and_false]
    constructor
    · intro h; omega
    · intro h; contradiction
  · simp only [hL, hR, Bool.not_false, ite_true, true_and]
    rw [show 2 + (w - 1 - i.val) ≤ 1 + 1 + S ↔
      w - 1 - i.val ≤ S by omega]
    exact hiffS
  · simp only [hL, hR, Bool.not_true, ite_false, Bool.false_eq_true,
      false_and, and_false]
    constructor
    · intro h; omega
    · intro h; contradiction
  · simp only [hL, hR, Bool.not_true, ite_false, Bool.true_eq_false,
      false_and]
    constructor
    · intro h
      simp at h
      omega
    · intro h; contradiction

@[simp] theorem eval_output (w : Nat) (input : Fin (w+w) → Bool) :
    (circuit w).evaluation input (outputIndex w) = true ↔
      ∃ i : Fin w,
        input ⟨i.val, by omega⟩ = false ∧
        input ⟨w+i.val, by omega⟩ = true ∧
        ∀ j : Fin w, i.val < j.val →
          input ⟨j.val, by omega⟩ = input ⟨w+j.val, by omega⟩ := by
  rw [(circuit w).evaluation_eq, kind_output, trueFanIn_output w]
  simp only [decide_eq_true_eq]
  have hc (i : Fin w) : (candidateIndex w i).val < (outputIndex w).val := by
    change 7*w+i.val < 8*w; omega
  simp only [hc, ↓reduceDIte]
  rw [sumBool_exists]
  apply exists_congr
  intro i
  exact eval_candidate w input i

/-- The concrete comparator output is exactly equal-width unsigned binary order. -/
theorem evaluation_output_iff_lt (w : Nat) (input : Fin (w+w) → Bool) :
    (circuit w).evaluation input (outputIndex w) = true ↔
      RV.Extensions.Structured.Arithmetic.binaryValue
          (fun i : Fin w => input ⟨i.val, by omega⟩) <
        RV.Extensions.Structured.Arithmetic.binaryValue
          (fun i : Fin w => input ⟨w+i.val, by omega⟩) := by
  rw [eval_output, RV.Extensions.Structured.Arithmetic.value_lt_iff]

end RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

private theorem connected_neg_iff (w parent child : Nat) (hl : 2*w ≤ parent)
    (hu : parent < 4*w) : connected w parent child ↔ child = parent - 2*w := by
  constructor
  · intro h
    unfold connected at h
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ |
      ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact h3
    · exact h3
    · omega
    · omega
    · omega
    · omega
    · omega
  · intro h
    unfold connected
    by_cases hlt : parent < 3*w
    · left
      exact ⟨hl, hlt, h⟩
    · right
      left
      exact ⟨by omega, hu, h⟩

private theorem connected_input_false (w parent child : Nat) (hp : parent < 2*w) :
    ¬connected w parent child := by
  intro h
  unfold connected at h
  rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
    ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  all_goals omega

/-- The direct comparator DAG satisfies the structural gate-shape conditions. -/
@[simp] theorem circuit_wellFormed (w : Nat) : (circuit w).WellFormed := by
  classical
  constructor
  · intro gate index hkind child
    apply Bool.eq_false_iff.mpr
    intro hedge
    have hconn := (circuit_edge_iff w gate child).mp hedge
    have hp : gate.val < 2*w := by
      by_contra h0
      change kind w gate = .input index at hkind
      by_cases h1 : gate.val < 4*w <;>
        by_cases h2 : gate.val < 6*w <;>
        by_cases h3 : gate.val < 7*w <;>
        by_cases h4 : gate.val < 8*w <;>
        simp_all [kind, show ¬gate.val < 2*w by omega]
    exact connected_input_false w gate.val child.val hp hconn
  constructor
  · intro gate value hkind child
    change kind w gate = .const value at hkind
    by_cases h0 : gate.val < 2*w <;>
      by_cases h1 : gate.val < 4*w <;>
      by_cases h2 : gate.val < 6*w <;>
      by_cases h3 : gate.val < 7*w <;>
      by_cases h4 : gate.val < 8*w <;>
      simp_all [kind]
  constructor
  · intro gate hkind
    have h0 : ¬gate.val < 2*w := by
      intro h0
      change kind w gate = .neg at hkind
      simp [kind, h0] at hkind
    have h1 : gate.val < 4*w := by
      by_contra h1
      change kind w gate = .neg at hkind
      by_cases h2 : gate.val < 6*w <;>
        by_cases h3 : gate.val < 7*w <;>
        by_cases h4 : gate.val < 8*w <;>
        simp_all [kind, show ¬gate.val < 2*w by omega,
          show ¬gate.val < 4*w by omega]
    have hg : 2*w ≤ gate.val ∧ gate.val < 4*w := by omega
    let child : Fin (gateCount w) :=
      ⟨gate.val - 2*w, by simp [gateCount]; omega⟩
    refine ⟨child, ?_, ?_⟩
    · change (circuit w).edge gate child = true
      apply (circuit_edge_iff w gate child).mpr
      exact (connected_neg_iff w gate.val child.val hg.1 hg.2).mpr rfl
    · intro other hother
      apply Fin.ext
      change (circuit w).edge gate other = true at hother
      have hc := (circuit_edge_iff w gate other).mp hother
      exact (connected_neg_iff w gate.val other.val hg.1 hg.2).mp hc
  · intro gate cutoff hkind
    have hg := gate.isLt
    change kind w gate = .threshold cutoff at hkind
    change cutoff ≤ gateCount w + 1
    by_cases h0 : gate.val < 2*w
    · simp [kind, h0] at hkind
    by_cases h1 : gate.val < 4*w
    · simp [kind, h0, h1] at hkind
    by_cases h2 : gate.val < 6*w
    · simp [kind, h0, h1, h2] at hkind
      simp [gateCount, ← hkind]
    by_cases h3 : gate.val < 7*w
    · simp [kind, h0, h1, h2, h3] at hkind
      simp [gateCount, ← hkind]
    by_cases h4 : gate.val < 8*w
    · simp [kind, h0, h1, h2, h3, h4] at hkind
      simp [gateCount, ← hkind]
      omega
    · simp [kind, h0, h1, h2, h3, h4] at hkind
      simp [gateCount, ← hkind]

end RV.Extensions.UniformTC0.Routes.Arithmetic.UnsignedComparison

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Totalization
open IndexedCircuit

@[simp] theorem unsignedComparisonFamily_wellFormed (n : Nat) :
    (unsignedComparisonFamily n).WellFormed :=
  selectFamily_wellFormed unsignedComparisonInputWidth unsignedComparisonWidth
    UnsignedComparison.circuit UnsignedComparison.circuit_wellFormed n

/-- Exact semantics on every valid equal-word length. -/
theorem unsignedComparisonFamily_accepts_valid (w : Nat)
    (input : Fin (w+w) → Bool) :
    (unsignedComparisonFamily (w+w)).Accepts input ↔
      RV.Extensions.Structured.Arithmetic.binaryValue
          (fun i : Fin w => input ⟨i.val, by omega⟩) <
        RV.Extensions.Structured.Arithmetic.binaryValue
          (fun i : Fin w => input ⟨w+i.val, by omega⟩) := by
  have hf : unsignedComparisonFamily (w+w) = UnsignedComparison.circuit w := by
    change unsignedComparisonFamily (unsignedComparisonInputWidth w) = _
    exact unsignedComparisonFamily_valid w
  rw [hf, accepts_iff_evaluation_output]
  exact UnsignedComparison.evaluation_output_iff_lt w input

/-- Every length outside the equal-word encoding is handled by the actual
one-gate false circuit and is rejected. -/
theorem unsignedComparisonFamily_rejects_invalid (n : Nat)
    (h : ¬∃ w, unsignedComparisonInputWidth w = n) (input : Fin n → Bool) :
    ¬(unsignedComparisonFamily n).Accepts input := by
  rw [unsignedComparisonFamily_invalid n h, constantCircuit_accepts]
  simp

end RV.Extensions.UniformTC0.Routes.Arithmetic
