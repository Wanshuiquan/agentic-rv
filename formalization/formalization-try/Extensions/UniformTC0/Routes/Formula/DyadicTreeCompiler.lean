module

public import Extensions.UniformTC0.Routes.Formula.TreeCompilerBounds

@[expose] public section

/-!
# Power-of-two block allocation for tree circuits

Unlike `TreeCompiler`, this compiler never sums child subtree sizes to locate a
child.  A tree of size at most `s` receives a power-of-two radix, and every
child of a threshold node occupies the same power-of-two slot determined only
by the parent's syntactic depth.  This is the address layout needed by a local
table machine; the machine for each concrete source constructor remains a
separate obligation.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

variable {n : Nat}

/-- Least convenient strict power-of-two upper bound for `s`. -/
def radix (s : Nat) : Nat := 2 ^ (Nat.log 2 (s + 1) + 1)

@[simp] theorem radix_pos (s : Nat) : 0 < radix s := by
  simp [radix]

theorem size_lt_radix (s : Nat) : s + 1 < radix s := by
  simpa [radix, Nat.succ_eq_add_one] using
    (Nat.lt_pow_succ_log_self (b := 2) (by omega) (s + 1))

theorem two_le_radix (s : Nat) : 2 ≤ radix s := by
  unfold radix
  have : 1 ≤ Nat.log 2 (s + 1) + 1 := by omega
  exact (Nat.pow_le_pow_right (by omega : 0 < 2) this)

theorem radix_le_twice (s : Nat) : radix s ≤ 2 * (s + 1) := by
  rw [radix, pow_add, pow_one, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega : s + 1 ≠ 0))

/-- Exact block width at a syntactic depth. -/
def budget (s depth : Nat) : Nat := (radix s) ^ (depth + 1)

@[simp] theorem budget_pos (s depth : Nat) : 0 < budget s depth := by
  simp [budget]

theorem budget_mono_depth (s : Nat) {a b : Nat} (h : a ≤ b) :
    budget s a ≤ budget s b := by
  exact Nat.pow_le_pow_right (radix_pos s)
    (Nat.add_le_add_right h 1)

theorem budget_succ (s d : Nat) :
    budget s (d + 1) = budget s d * radix s := by
  simp [budget, pow_succ]

theorem child_depth_le {arity cutoff : Nat}
    (child : Fin arity → ThresholdCircuit n) (i : Fin arity) :
    (child i).depth ≤ (ThresholdCircuit.threshold arity cutoff child).depth - 1 := by
  simp only [ThresholdCircuit.depth]
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i)
  omega

theorem child_size_le {arity cutoff : Nat}
    (child : Fin arity → ThresholdCircuit n) (i : Fin arity) :
    (child i).size ≤ (ThresholdCircuit.threshold arity cutoff child).size := by
  simp only [ThresholdCircuit.size]
  have h : (child i).size ≤ ∑ j : Fin arity, (child j).size :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (child j).size)
      (Finset.mem_univ i)
  omega

/-- Fixed-width compilation.  Proof arguments only certify that the global
size budget is large enough; they do not affect the numeric address layout. -/
def compileWith (s : Nat) : (C : ThresholdCircuit n) → C.size ≤ s →
    GateBlock n (budget s C.depth)
  | .input i, hs =>
      GateBlock.ofCircuit (pad (TreeCompiler.compile (.input i)).toCircuit
        (budget s 0) (by
          simp only [TreeCompiler.compile_gateCount, TreeCompiler.gateCount]
          simpa [budget] using (show 1 ≤ radix s by exact le_trans (by omega) (two_le_radix s))))
  | .const b, hs =>
      GateBlock.ofCircuit (pad (TreeCompiler.compile (.const b)).toCircuit
        (budget s 0) (by
          simp only [TreeCompiler.compile_gateCount, TreeCompiler.gateCount]
          simpa [budget] using (show 1 ≤ radix s by exact le_trans (by omega) (two_le_radix s))))
  | .neg C, hs =>
      let child := compileWith s C (by
        simp only [ThresholdCircuit.size] at hs ⊢
        omega)
      let raw := GateBlock.neg child
      GateBlock.ofCircuit (pad raw.toCircuit (budget s (ThresholdCircuit.depth (.neg C))) (by
        dsimp only [raw]
        simp only [ThresholdCircuit.depth]
        rw [show 1 + C.depth = C.depth + 1 by omega, budget_succ]
        have hb := budget_pos s C.depth
        have hr := two_le_radix s
        nlinarith))
  | .threshold arity cutoff child, hs =>
      let d := Finset.univ.sup (fun i : Fin arity => (child i).depth)
      let slot := budget s d
      let blocks : Fin arity → GateBlock n slot := fun i =>
        GateBlock.ofCircuit (pad (compileWith s (child i) (by
          exact (child_size_le child i).trans hs)).toCircuit slot (by
            apply budget_mono_depth
            exact Finset.le_sup (s := Finset.univ)
              (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i)))
      let raw := GateBlock.parallelThreshold arity (budget_pos s d) blocks
        (TreeCompiler.effectiveCutoff arity cutoff)
      GateBlock.ofCircuit (pad raw.toCircuit
        (budget s (ThresholdCircuit.depth (.threshold arity cutoff child))) (by
          dsimp only [raw]
          simp only [ThresholdCircuit.depth]
          rw [show 1 + d = d + 1 by omega, budget_succ]
          have ha : arity + 1 ≤ radix s := by
            have has : arity ≤ s :=
              (TreeCompiler.threshold_arity_le_size arity cutoff child).trans hs
            have hr := size_lt_radix s
            omega
          have hb := budget_pos s d
          nlinarith))


termination_by C _ => C.size
decreasing_by
  all_goals
    simp only [ThresholdCircuit.size]
    first
    | omega
    | have h : (child i).size ≤ ∑ j : Fin arity, (child j).size :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (child j).size)
          (Finset.mem_univ i)
      omega

/-- The canonical dyadic compilation uses the tree's own size as its global
size budget. -/
def compile (C : ThresholdCircuit n) : GateBlock n (budget C.size C.depth) :=
  compileWith C.size C le_rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler
