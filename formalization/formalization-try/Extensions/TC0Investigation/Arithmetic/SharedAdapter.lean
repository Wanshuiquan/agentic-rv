module

public import Extensions.Route3.Circuits

@[expose] public section

/-!
# Expanding shared layered threshold circuits

`Extensions.Targets.ThresholdCircuit` is a tree representation: identical
subcircuits are charged once per occurrence.  This file gives an explicit
shared, layered representation and unfolds it into that tree model.  The
unfolding preserves evaluation and depth.  If `S` counts gates and wires, a
depth-`d` shared circuit expands to a formula of size at most `S^(d+1)`.

The gate model is unweighted.  No numeric threshold weight is expanded into
parallel wires.
-/

namespace RV.Extensions.TC0Investigation.Arithmetic

open ThresholdCircuit

/-- One unweighted gate whose incoming wires refer to the preceding layer. -/
inductive SharedGate (previousWidth : Nat) where
  | const : Bool → SharedGate previousWidth
  | neg : Fin previousWidth → SharedGate previousWidth
  | threshold (arity cutoff : Nat) (child : Fin arity → Fin previousWidth) :
      SharedGate previousWidth

namespace SharedGate

variable {m n : Nat}

/-- Evaluate a shared gate from the Boolean values of the preceding layer. -/
def eval (previous : Fin m → Bool) : SharedGate m → Bool
  | .const b => b
  | .neg i => !(previous i)
  | .threshold arity cutoff child =>
      decide (cutoff ≤ ∑ i : Fin arity, if previous (child i) then 1 else 0)

/-- Gate-and-wire cost.  In particular a high-fan-in gate pays for every
incoming wire. -/
def wireSize : SharedGate m → Nat
  | .const _ => 1
  | .neg _ => 2
  | .threshold arity _ _ => 1 + arity

theorem wireSize_pos (g : SharedGate m) : 0 < g.wireSize := by
  cases g <;> simp [wireSize]

/-- Replace every reference to the preceding layer by its unfolded formula. -/
def unfold (previous : Fin m → ThresholdCircuit n) :
    SharedGate m → ThresholdCircuit n
  | .const b => .const b
  | .neg i => .neg (previous i)
  | .threshold arity cutoff child =>
      .threshold arity cutoff (fun i => previous (child i))

@[simp] theorem eval_unfold (previous : Fin m → ThresholdCircuit n)
    (g : SharedGate m) (x : Fin n → Bool) :
    (g.unfold previous).eval x = g.eval (fun i => (previous i).eval x) := by
  cases g <;> rfl

/-- Unfolding one gate adds at most one level. -/
theorem depth_unfold_le (previous : Fin m → ThresholdCircuit n)
    (g : SharedGate m) (d : Nat) (hprevious : ∀ i, (previous i).depth ≤ d) :
    (g.unfold previous).depth ≤ d + 1 := by
  cases g with
  | const b => simp [unfold, ThresholdCircuit.depth]
  | neg i => simpa [unfold, ThresholdCircuit.depth, Nat.add_comm] using
      Nat.add_le_add_left (hprevious i) 1
  | threshold arity cutoff child =>
      simp only [unfold, ThresholdCircuit.depth]
      have hsup : Finset.univ.sup (fun i => (previous (child i)).depth) ≤ d :=
        Finset.sup_le fun i _ => hprevious (child i)
      omega

/-- If every preceding formula has size at most `B`, unfolding one gate costs
at most its gate-and-wire cost times `B`. -/
theorem size_unfold_le (previous : Fin m → ThresholdCircuit n)
    (g : SharedGate m) (B : Nat) (hB : 1 ≤ B)
    (hprevious : ∀ i, (previous i).size ≤ B) :
    (g.unfold previous).size ≤ g.wireSize * B := by
  cases g with
  | const b => simpa [unfold, wireSize, ThresholdCircuit.size] using hB
  | neg i =>
      simp only [unfold, wireSize, ThresholdCircuit.size]
      calc
        1 + (previous i).size ≤ B + B := Nat.add_le_add hB (hprevious i)
        _ = 2 * B := by omega
  | threshold arity cutoff child =>
      simp only [unfold, wireSize, ThresholdCircuit.size]
      have hsum : (∑ i, (previous (child i)).size) ≤ arity * B := by
        calc
          (∑ i, (previous (child i)).size) ≤ ∑ _i : Fin arity, B :=
            Finset.sum_le_sum fun i _ => hprevious (child i)
          _ = arity * B := by simp
      calc
        1 + ∑ i, (previous (child i)).size ≤ B + arity * B :=
          Nat.add_le_add hB hsum
        _ = (1 + arity) * B := by simp [Nat.add_mul]

end SharedGate

/-- A depth-indexed shared threshold circuit with a bundle of output gates.
Every non-input layer can reuse any gate from the preceding layer arbitrarily
often. -/
inductive LayeredCircuit (inputWidth : Nat) : Nat → Nat → Type where
  | inputs {outputWidth : Nat} (wire : Fin outputWidth → Fin inputWidth) :
      LayeredCircuit inputWidth 0 outputWidth
  | layer {depth previousWidth outputWidth : Nat}
      (previous : LayeredCircuit inputWidth depth previousWidth)
      (gate : Fin outputWidth → SharedGate previousWidth) :
      LayeredCircuit inputWidth (depth + 1) outputWidth

namespace LayeredCircuit

variable {n d m : Nat}

/-- Evaluate every output gate, retaining sharing in the recursion. -/
def eval {depth width : Nat} (C : LayeredCircuit n depth width)
    (x : Fin n → Bool) : Fin width → Bool :=
  match C with
  | .inputs wire => fun i => x (wire i)
  | .layer previous gate => fun i => (gate i).eval (previous.eval x)

/-- Expand every output into the tree/formula model used by `InNonuniformTC0`. -/
def unfold {depth width : Nat} (C : LayeredCircuit n depth width) :
    Fin width → ThresholdCircuit n :=
  match C with
  | .inputs wire => fun i => .input (wire i)
  | .layer previous gate => fun i => (gate i).unfold previous.unfold

/-- Total shared size, counting gates and incoming wires once at their source
layer.  The initial `1` keeps the empty output bundle positive. -/
def sharedSize {depth width : Nat} (C : LayeredCircuit n depth width) : Nat :=
  match C with
  | .inputs _ => 1 + width
  | .layer previous gate => previous.sharedSize + ∑ i, (gate i).wireSize

theorem sharedSize_pos (C : LayeredCircuit n d m) : 0 < C.sharedSize := by
  induction C with
  | inputs wire => simp [sharedSize]
  | layer previous gate ih =>
      exact Nat.add_pos_left ih _

@[simp] theorem eval_unfold (C : LayeredCircuit n d m)
    (x : Fin n → Bool) (i : Fin m) :
    (C.unfold i).eval x = C.eval x i := by
  induction C with
  | inputs wire => rfl
  | layer previous gate ih =>
      simp only [unfold, eval, SharedGate.eval_unfold]
      congr 1
      funext j
      exact ih j

/-- Layer count bounds the depth of every unfolded output formula. -/
theorem depth_unfold_le (C : LayeredCircuit n d m) (i : Fin m) :
    (C.unfold i).depth ≤ d := by
  induction C with
  | inputs wire => simp [unfold, ThresholdCircuit.depth]
  | @layer depth previousWidth outputWidth previous gate ih =>
      simpa only [unfold, Nat.add_comm] using
        SharedGate.depth_unfold_le previous.unfold (gate i) depth ih

theorem sharedSize_previous_le
    {previousWidth outputWidth : Nat}
    (previous : LayeredCircuit n d previousWidth)
    (gate : Fin outputWidth → SharedGate previousWidth) :
    previous.sharedSize ≤ (LayeredCircuit.layer previous gate).sharedSize := by
  simp [sharedSize]

theorem gate_wireSize_le_sharedSize
    {previousWidth outputWidth : Nat}
    (previous : LayeredCircuit n d previousWidth)
    (gate : Fin outputWidth → SharedGate previousWidth) (i : Fin outputWidth) :
    (gate i).wireSize ≤ (LayeredCircuit.layer previous gate).sharedSize := by
  simp only [sharedSize]
  exact le_trans (Finset.single_le_sum
    (fun j _ => Nat.zero_le (gate j).wireSize) (Finset.mem_univ i))
    (Nat.le_add_left _ _)

/-- A shared circuit of depth `d` and gate-and-wire size `S` expands to a
tree formula of size at most `S^(d+1)`.  Thus constant-depth polynomial-size
shared circuits remain polynomial-size in the target's formula model. -/
theorem size_unfold_le_pow_sharedSize (C : LayeredCircuit n d m) (i : Fin m) :
    (C.unfold i).size ≤ C.sharedSize ^ (d + 1) := by
  induction C with
  | inputs wire =>
      simp [unfold, sharedSize, ThresholdCircuit.size]
  | @layer depth previousWidth outputWidth previous gate ih =>
      let S := (LayeredCircuit.layer previous gate).sharedSize
      have hS : 1 ≤ S := sharedSize_pos
        (LayeredCircuit.layer previous gate)
      have hprevious : ∀ j, (previous.unfold j).size ≤ S ^ (depth + 1) := by
        intro j
        exact (ih j).trans (Nat.pow_le_pow_left
          (sharedSize_previous_le previous gate) (depth + 1))
      calc
        ((LayeredCircuit.layer previous gate).unfold i).size ≤
            (gate i).wireSize * S ^ (depth + 1) :=
          SharedGate.size_unfold_le previous.unfold (gate i)
            (S ^ (depth + 1)) (Nat.one_le_pow (depth + 1) S (by omega)) hprevious
        _ ≤ S * S ^ (depth + 1) :=
          Nat.mul_le_mul_right _ (gate_wireSize_le_sharedSize previous gate i)
        _ = S ^ (depth + 1 + 1) := by
          rw [show depth + 1 + 1 = (depth + 1) + 1 by omega, pow_succ]
          exact Nat.mul_comm _ _


/-- Family-level adapter from polynomial-size constant-depth shared circuits to
the formula-based `InNonuniformTC0` target.  The polynomial exponent is
multiplied by the fixed quantity `depth + 1`; no gate weight is duplicated. -/
theorem inNonuniformTC0_of_layeredFamily
    (L : List Bool → Prop) (depth exponent coefficient : Nat)
    (hcoefficient : 0 < coefficient)
    (C : ∀ inputWidth, LayeredCircuit inputWidth depth 1)
    (hsize : ∀ inputWidth,
      (C inputWidth).sharedSize ≤
        coefficient * (inputWidth + 1) ^ exponent)
    (hcorrect : ∀ inputWidth (x : Fin inputWidth → Bool),
      (C inputWidth).eval x 0 = true ↔ L (List.ofFn x)) :
    InNonuniformTC0 L := by
  refine ⟨depth, exponent * (depth + 1), coefficient ^ (depth + 1),
    pow_pos hcoefficient _, ?_⟩
  intro inputWidth
  refine ⟨(C inputWidth).unfold 0,
    depth_unfold_le (C inputWidth) 0, ?_, ?_⟩
  · calc
      ((C inputWidth).unfold 0).size ≤
          (C inputWidth).sharedSize ^ (depth + 1) :=
        size_unfold_le_pow_sharedSize (C inputWidth) 0
      _ ≤ (coefficient * (inputWidth + 1) ^ exponent) ^ (depth + 1) :=
        Nat.pow_le_pow_left (hsize inputWidth) _
      _ = coefficient ^ (depth + 1) *
          (inputWidth + 1) ^ (exponent * (depth + 1)) := by
        rw [mul_pow, ← pow_mul]
  · intro x
    simpa only [eval_unfold] using hcorrect inputWidth x

end LayeredCircuit

end RV.Extensions.TC0Investigation.Arithmetic
