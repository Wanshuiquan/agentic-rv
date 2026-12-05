module

public import Extensions.UniformTC0.Routes.Formula.TreeCompiler

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.TreeCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Composition
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

variable {n : Nat}

theorem compile_wellFormed (C : ThresholdCircuit n) :
    (compile C).toCircuit.WellFormed := by
  induction C with
  | input i => simp [compile, IndexedCircuit.WellFormed]
  | const b => exact GateBlock.constant_wellFormed n b
  | neg C ih => exact GateBlock.neg_wellFormed _ ih
  | threshold arity cutoff child ih =>
      apply GateBlock.parallelThreshold_wellFormed
      · intro i
        exact pad_wellFormed _ _ (gateCount_child_le_childWidth child i) (ih i)
      · have hw := childWidth_pos child
        have hc : effectiveCutoff arity cutoff ≤ arity + 1 := by
          simp [effectiveCutoff]
        have ha : arity ≤ arity * childWidth child := by
          exact Nat.le_mul_of_pos_right arity (childWidth_pos child)
        exact hc.trans (Nat.add_le_add ha (by omega))

theorem compile_depthAtMost (C : ThresholdCircuit n) :
    (compile C).toCircuit.DepthAtMost C.depth := by
  induction C with
  | input i =>
      intro parent endpoint path
      obtain ⟨middle, hedge, _⟩ := edgePath_succ_inv _ path
      simp [compile] at hedge
  | const b => exact GateBlock.constant_depthAtMost b
  | neg C ih =>
      change (GateBlock.neg (compile C)).toCircuit.DepthAtMost (1 + C.depth)
      exact depthAtMost_mono _ (negate_depthAtMost _ ih) (by omega)
  | threshold arity cutoff child ih =>
      let d := Finset.univ.sup (fun i : Fin arity => (child i).depth)
      have hblocks : ∀ i,
          (pad (compile (child i)).toCircuit (childWidth child)
            (gateCount_child_le_childWidth child i)).DepthAtMost d := by
        intro i
        apply pad_depth
        exact depthAtMost_mono _ (ih i)
          (Finset.le_sup (f := fun j : Fin arity => (child j).depth)
            (Finset.mem_univ i))
      have hp := GateBlock.parallelThreshold_depthAtMost arity
        (childWidth_pos child)
        (fun i => GateBlock.ofCircuit
          (pad (compile (child i)).toCircuit (childWidth child)
            (gateCount_child_le_childWidth child i)))
        (effectiveCutoff arity cutoff) d hblocks
      exact depthAtMost_mono _ hp (by
        simp only [ThresholdCircuit.depth, d]
        omega)

@[simp] theorem tree_size_pos (C : ThresholdCircuit n) : 0 < C.size := by
  induction C with
  | input i => simp [ThresholdCircuit.size]
  | const b => simp [ThresholdCircuit.size]
  | neg C ih => simp [ThresholdCircuit.size]
  | threshold arity cutoff child ih => simp [ThresholdCircuit.size]

theorem threshold_arity_le_size (arity cutoff : Nat)
    (child : Fin arity → ThresholdCircuit n) :
    arity ≤ (ThresholdCircuit.threshold arity cutoff child).size := by
  have hsum : arity ≤ ∑ i, (child i).size := by
    calc
      arity = ∑ _i : Fin arity, 1 := by simp
      _ ≤ ∑ i, (child i).size :=
        Finset.sum_le_sum (fun i _ => tree_size_pos (child i))
  simp only [ThresholdCircuit.size]
  omega

/-- A capacity-style budget for translating a tree of size at most `s` and
depth at most `d`.  For fixed `d` this is a polynomial in `s`. -/
def treeBudget (s : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => s * (1 + s * treeBudget s d) + 1

@[simp] theorem treeBudget_pos (s d : Nat) : 0 < treeBudget s d := by
  induction d with
  | zero => simp [treeBudget]
  | succ d ih => simp [treeBudget]

theorem gateCount_le_treeBudget (C : ThresholdCircuit n) (s d : Nat)
    (hs : C.size ≤ s) (hd : C.depth ≤ d) :
    gateCount C ≤ treeBudget s d := by
  induction d generalizing C with
  | zero =>
      cases C with
      | input i => simp [gateCount, treeBudget]
      | const b => simp [gateCount, treeBudget]
      | neg C => simp [ThresholdCircuit.depth] at hd
      | threshold arity cutoff child => simp [ThresholdCircuit.depth] at hd
  | succ d ih =>
      cases C with
      | input i => simp [gateCount, treeBudget]
      | const b => simp [gateCount, treeBudget]
      | neg C =>
          have hsC : C.size ≤ s := by
            simp only [ThresholdCircuit.size] at hs
            omega
          have hdC : C.depth ≤ d := by
            simp only [ThresholdCircuit.depth] at hd
            omega
          have hrec := ih C hsC hdC
          have hspos : 0 < s := (tree_size_pos C).trans_le hsC
          have hone : 1 ≤ s := hspos
          have hmul : treeBudget s d ≤ s * treeBudget s d :=
            le_mul_of_one_le_left' hone
          have houter : 1 + s * treeBudget s d ≤
              s * (1 + s * treeBudget s d) :=
            le_mul_of_one_le_left' hone
          simp only [gateCount, treeBudget]
          omega
      | threshold arity cutoff child =>
          let D := Finset.univ.sup (fun i : Fin arity => (child i).depth)
          have hD : D ≤ d := by
            simp only [ThresholdCircuit.depth] at hd
            omega
          have hsChild : ∀ i, (child i).size ≤ s := by
            intro i
            have hi : (child i).size ≤ ∑ j, (child j).size :=
              Finset.single_le_sum (fun j _ => Nat.zero_le (child j).size)
                (Finset.mem_univ i)
            simp only [ThresholdCircuit.size] at hs
            omega
          have hdChild : ∀ i, (child i).depth ≤ d := by
            intro i
            exact (Finset.le_sup
              (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i)).trans hD
          have hrec : ∀ i, gateCount (child i) ≤ treeBudget s d :=
            fun i => ih (child i) (hsChild i) (hdChild i)
          have hsum : (∑ i, gateCount (child i)) ≤ arity * treeBudget s d := by
            calc
              (∑ i, gateCount (child i)) ≤ ∑ _i : Fin arity, treeBudget s d :=
                Finset.sum_le_sum (fun i _ => hrec i)
              _ = arity * treeBudget s d := by simp
          have harity : arity ≤ s :=
            (threshold_arity_le_size arity cutoff child).trans hs
          have hsum' : (∑ i, gateCount (child i)) ≤
              s * treeBudget s d :=
            hsum.trans (Nat.mul_le_mul_right (treeBudget s d) harity)
          have hprod : arity * (1 + ∑ i, gateCount (child i)) ≤
              s * (1 + s * treeBudget s d) :=
            Nat.mul_le_mul harity (Nat.add_le_add_left hsum' 1)
          simp only [gateCount, treeBudget]
          omega

/-- Closed polynomial form of the translation budget. -/
theorem treeBudget_le_pow (s d : Nat) :
    treeBudget s d ≤ (s + 1) ^ (2 * d + 1) := by
  induction d with
  | zero => simp [treeBudget]
  | succ d ih =>
      have hpos := treeBudget_pos s d
      have hstep : treeBudget s (d + 1) ≤ (s + 1) ^ 2 * treeBudget s d := by
        simp only [treeBudget, pow_two]
        nlinarith
      calc
        treeBudget s (d + 1) ≤ (s + 1) ^ 2 * treeBudget s d := hstep
        _ ≤ (s + 1) ^ 2 * (s + 1) ^ (2 * d + 1) :=
          Nat.mul_le_mul_left _ ih
        _ = (s + 1) ^ (2 * (d + 1) + 1) := by
          rw [← pow_add]
          congr 1
          omega

/-- Gate count is polynomial in the original tree size at every fixed depth. -/
theorem compile_gateCount_le_pow (C : ThresholdCircuit n) (d : Nat)
    (hd : C.depth ≤ d) :
    (compile C).toCircuit.gateCount ≤
      (C.size + 1) ^ (2 * d + 1) := by
  exact (gateCount_le_treeBudget C C.size d le_rfl hd).trans
    (treeBudget_le_pow C.size d)

end
end RV.Extensions.UniformTC0.Routes.Formula.TreeCompiler
