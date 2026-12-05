module

public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompilerBounds

@[expose] public section

/-!
# Arithmetic local tables for the dyadic tree compiler

These functions describe the output address, gate kind, and edge bit using
natural-number arithmetic and recursive descent through the source tree.  They
are the constructor-level interface for a timed direct-connection generator.
They do not enumerate gates or choose a circuit.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler

open Model Model.IndexedCircuit
open RV.Extensions

noncomputable section

variable {n : Nat}

/-- Numeric output address inside a dyadic block.  Padding is always placed
after this address. -/
def localOutput (s : Nat) : ThresholdCircuit n → Nat
  | .input _ => 0
  | .const _ => 0
  | .neg C => budget s C.depth
  | .threshold arity _ child =>
      arity * budget s (Finset.univ.sup fun i => (child i).depth)

/-- Gate-kind table on an arbitrary natural address.  Addresses outside the
allocated block are assigned false, which makes the function total. -/
def localKind (s : Nat) : (C : ThresholdCircuit n) → Nat → GateKind n
  | .input i, q => if q = 0 then .input i else .const false
  | .const b, q => if q = 0 then .const b else .const false
  | .neg C, q =>
      if hq : q < budget s C.depth then localKind s C q
      else if q = budget s C.depth then .neg else .const false
  | .threshold arity cutoff child, q =>
      let d := Finset.univ.sup fun i => (child i).depth
      let slot := budget s d
      if hq : q < arity * slot then
        let i : Fin arity := ⟨q / slot, (Nat.div_lt_iff_lt_mul (budget_pos s d)).2
          (by simpa [Nat.mul_comm] using hq)⟩
        let r := q % slot
        if hr : r < budget s (child i).depth then localKind s (child i) r
        else .const false
      else if q = arity * slot then
        .threshold (TreeCompiler.effectiveCutoff arity cutoff)
      else .const false


/-- The compiled output address is the closed-form constructor address. -/
theorem compileWith_output_val (s : Nat) (C : ThresholdCircuit n)
    (hs : C.size ≤ s) :
    (compileWith s C hs).output.val = localOutput s C := by
  induction C with
  | input i => rw [compileWith.eq_1]; rfl
  | const b => rw [compileWith.eq_2]; rfl
  | neg C ih =>
      rw [compileWith.eq_3]
      simp [localOutput, RV.Extensions.UniformTC0.Routes.Totalization.pad,
        RV.Extensions.UniformTC0.Routes.Totalization.padGate,
        RV.Extensions.UniformTC0.Routes.Composition.negate,
        RV.Extensions.UniformTC0.Routes.Composition.unaryRoot]
  | threshold arity cutoff child ih =>
      rw [compileWith.eq_4]
      rfl

/-- The table exposes the exact constructor equations used by a local
generator. -/
@[simp] theorem localKind_input (s : Nat) (i : Fin n) (q : Nat) :
    localKind s (.input i) q = if q = 0 then .input i else .const false := by rw [localKind.eq_1]

@[simp] theorem localKind_const (s : Nat) (b : Bool) (q : Nat) :
    localKind (n := n) s (.const b) q =
      if q = 0 then .const b else .const false := by rw [localKind.eq_2]

@[simp] theorem localKind_neg (s : Nat) (C : ThresholdCircuit n) (q : Nat) :
    localKind s (.neg C) q =
      if hq : q < budget s C.depth then localKind s C q
      else if q = budget s C.depth then .neg else .const false := by rw [localKind.eq_3]

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicTreeCompiler
