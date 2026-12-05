module

public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompilerBounds

@[expose] public section

/-!
# Fixed-allowance dyadic compilation

The allocation is parameterized by an externally supplied radix and depth
allowance.  It never inspects a subtree's actual size or depth to locate a
child.  At remaining depth `d+1`, every child receives the common block
`radix^(d+1)` and child `i` starts at `i * radix^(d+1)`.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

variable {n : Nat}

def budget (radix depth : Nat) : Nat := radix ^ (depth + 1)

@[simp] theorem budget_pos {radix : Nat} (hr : 0 < radix) (d : Nat) :
    0 < budget radix d := by simp [budget, hr]

@[simp] theorem budget_succ (radix d : Nat) :
    budget radix (d+1) = budget radix d * radix := by
  simp [budget, pow_succ]

theorem child_size_le {arity cutoff : Nat}
    (child : Fin arity → ThresholdCircuit n) (i : Fin arity) :
    (child i).size ≤ (ThresholdCircuit.threshold arity cutoff child).size := by
  simp only [ThresholdCircuit.size]
  have h := Finset.single_le_sum (fun j _ => Nat.zero_le (child j).size)
    (Finset.mem_univ i)
  omega

theorem child_depth_le {arity cutoff d : Nat}
    (child : Fin arity → ThresholdCircuit n)
    (h : (ThresholdCircuit.threshold arity cutoff child).depth ≤ d+1)
    (i : Fin arity) : (child i).depth ≤ d := by
  simp only [ThresholdCircuit.depth] at h
  have hi := Finset.le_sup (s := Finset.univ)
    (f := fun j : Fin arity => (child j).depth) (Finset.mem_univ i)
  omega

/-- Compile using only the global size bound and remaining-depth allowance.
The proofs certify that the fixed layout is large enough and do not affect its
numeric addresses. -/
def compileAt (radix s : Nat) (hr : s + 1 ≤ radix) :
    (depth : Nat) → (C : ThresholdCircuit n) → C.size ≤ s → C.depth ≤ depth →
      GateBlock n (budget radix depth)
  | 0, .input i, hs, hd =>
      GateBlock.ofCircuit (pad (TreeCompiler.compile (.input i)).toCircuit
        (budget radix 0) (by
          simp only [TreeCompiler.compile_gateCount, TreeCompiler.gateCount]
          simp only [budget, pow_one]
          simpa [budget] using (le_trans (by omega : 1 ≤ s + 1) hr)))
  | 0, .const b, hs, hd =>
      GateBlock.ofCircuit (pad (TreeCompiler.compile (.const b)).toCircuit
        (budget radix 0) (by
          simp only [TreeCompiler.compile_gateCount, TreeCompiler.gateCount]
          simp only [budget, pow_one]
          simpa [budget] using (le_trans (by omega : 1 ≤ s + 1) hr)))
  | 0, .neg C, hs, hd => by simp [ThresholdCircuit.depth] at hd
  | 0, .threshold arity cutoff child, hs, hd => by
      simp [ThresholdCircuit.depth] at hd
  | d+1, .input i, hs, hd =>
      GateBlock.ofCircuit (pad (TreeCompiler.compile (.input i)).toCircuit
        (budget radix (d+1)) (by
          simp only [TreeCompiler.compile_gateCount, TreeCompiler.gateCount]
          exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))))
  | d+1, .const b, hs, hd =>
      GateBlock.ofCircuit (pad (TreeCompiler.compile (.const b)).toCircuit
        (budget radix (d+1)) (by
          simp only [TreeCompiler.compile_gateCount, TreeCompiler.gateCount]
          exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))))
  | d+1, .neg C, hs, hd =>
      let child := compileAt radix s hr d C (by
        simp only [ThresholdCircuit.size] at hs ⊢; omega) (by
        simp only [ThresholdCircuit.depth] at hd ⊢; omega)
      let raw := GateBlock.neg child
      GateBlock.ofCircuit (pad raw.toCircuit (budget radix (d+1)) (by
        dsimp only [raw]
        change budget radix d + 1 ≤ budget radix (d+1)
        rw [budget_succ]
        have hb := budget_pos (by omega : 0 < radix) d
        have hs1 : 1 ≤ s := by
          simp only [ThresholdCircuit.size] at hs
          omega
        have hr2 : 2 ≤ radix := le_trans (Nat.add_le_add_right hs1 1) hr
        nlinarith))
  | d+1, .threshold arity cutoff child, hs, hd =>
      let slot := budget radix d
      let blocks : Fin arity → GateBlock n slot := fun i =>
        compileAt radix s hr d (child i) ((child_size_le child i).trans hs)
          (child_depth_le child hd i)
      let raw := GateBlock.parallelThreshold arity (budget_pos (by omega : 0 < radix) d)
        blocks (TreeCompiler.effectiveCutoff arity cutoff)
      GateBlock.ofCircuit (pad raw.toCircuit (budget radix (d+1)) (by
        dsimp only [raw, slot]
        simp only [GateBlock.parallelThreshold_gateCount, budget_succ]
        have ha : arity + 1 ≤ radix := by
          have has : arity ≤ s :=
            (TreeCompiler.threshold_arity_le_size arity cutoff child).trans hs
          omega
        have hb := budget_pos (by omega : 0 < radix) d
        nlinarith))
termination_by depth C hs hd => depth

decreasing_by all_goals omega

/-- Canonical externally budgeted compilation. -/
def compile (radix s depth : Nat) (hr : s + 1 ≤ radix)
    (C : ThresholdCircuit n) (hs : C.size ≤ s) (hd : C.depth ≤ depth) :
    GateBlock n (budget radix depth) := compileAt radix s hr depth C hs hd

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler
