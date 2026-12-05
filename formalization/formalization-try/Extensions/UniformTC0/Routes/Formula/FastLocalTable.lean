module

public import Extensions.UniformTC0.Routes.Formula.RootLookup

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler
open RV.Extensions Model
noncomputable section
variable {n : Nat}

/-- The edge table visits one child block at each level. At threshold roots,
quotient and remainder locate the only candidate child output. -/
def fastLocalEdge (radix : Nat) (hr : 0 < radix) :
    Nat → ThresholdCircuit n → Nat → Nat → Bool
  | _, .input _, _, _ => false
  | _, .const _, _, _ => false
  | 0, .neg _, _, _ => false
  | 0, .threshold _ _ _, _, _ => false
  | d+1, .neg C, parent, child =>
      let slot := budget radix d
      if parent < slot then
        if child < slot then fastLocalEdge radix hr d C parent child else false
      else if parent = slot then decide (child = localOutput radix d C)
      else false
  | d+1, .threshold arity _ children, parent, child =>
      let slot := budget radix d
      if hp : parent < arity * slot then
        if child < arity * slot then
          if parent / slot = child / slot then
            fastLocalEdge radix hr d
              (children (GateBlock.blockIndex arity (budget_pos hr d) parent hp))
              (parent % slot) (child % slot)
          else false
        else false
      else if parent = arity * slot then
        if hc : child / slot < arity then
          decide (child % slot = localOutput radix d (children ⟨child / slot, hc⟩))
        else false
      else false
termination_by depth _ _ _ => depth

/-- Removing the root's existential search preserves the entire edge table.
The bound proofs are used only for correctness, never by the query algorithm. -/
theorem fastLocalEdge_eq (radix s : Nat) (hr : s + 1 ≤ radix)
    (d : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s) (hd : C.depth ≤ d)
    (parent child : Nat) :
    fastLocalEdge radix (by omega) d C parent child =
      localEdge radix (by omega) d C parent child := by
  induction d generalizing C parent child with
  | zero => cases C <;> simp [fastLocalEdge, localEdge]
  | succ d ih =>
    cases C with
    | input i => simp [fastLocalEdge, localEdge]
    | const b => simp [fastLocalEdge, localEdge]
    | neg C =>
      have hs' : C.size ≤ s := by simp only [ThresholdCircuit.size] at hs; omega
      have hd' : C.depth ≤ d := by simp only [ThresholdCircuit.depth] at hd; omega
      simp only [fastLocalEdge, localEdge]
      split
      · split
        · exact ih C hs' hd' parent child
        · rfl
      · rfl
    | threshold arity cutoff children =>
      simp only [fastLocalEdge, localEdge]
      split
      · split
        · split
          · exact ih _ ((child_size_le children _).trans hs)
              (child_depth_le children hd _) _ _
          · rfl
        · rfl
      · split
        · let output : Fin arity → Fin (budget radix d) := fun i =>
            (compileAt radix s hr d (children i)
              ((child_size_le children i).trans hs) (child_depth_le children hd i)).output
          have ho (i : Fin arity) : (output i).val = localOutput radix d (children i) :=
            compileAt_output_val _ _ _ _ _ _ _
          have hroot := GateBlock.rootLookup_iff (budget_pos (by omega : 0 < radix) d)
            output child
          apply Bool.eq_iff_iff.mpr
          simpa only [GateBlock.rootLookup, ho, decide_eq_true_eq] using hroot
        · rfl

/-- Exact compiled edge queries with a bounded-depth single-branch lookup. -/
theorem compileAt_edge_fast (radix s : Nat) (hr : s + 1 ≤ radix)
    (d : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s) (hd : C.depth ≤ d)
    (parent child : Fin (budget radix d)) :
    (compileAt radix s hr d C hs hd).edge parent child =
      fastLocalEdge radix (by omega) d C parent.val child.val := by
  rw [compileAt_edge, fastLocalEdge_eq radix s hr d C hs hd]

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler
