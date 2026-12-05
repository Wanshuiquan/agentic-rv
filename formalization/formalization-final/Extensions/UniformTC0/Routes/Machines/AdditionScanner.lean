module

public import Extensions.UniformTC0.Routes.Machines.TripleScanner

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.AdditionScanner

open TripleScanner

/-- Little-endian value, permitting zero padding and empty words. -/
def value : List Bool → Nat
  | [] => 0
  | b :: bits => b.toNat + 2 * value bits

theorem value_head_tail (bits : List Bool) :
    value bits = (bits.head?.getD false).toNat + 2 * value bits.tail := by
  cases bits <;> rfl

/-- A genuine four-state carry/validity automaton for three binary fields. -/
def automaton : Automaton where
  Q := Bool × Bool
  initial := (false, true)
  transition q a b c :=
    let count := (a.getD false).toNat + (b.getD false).toNat + q.1.toNat
    (decide (2 ≤ count), q.2 && decide (count % 2 = (c.getD false).toNat))
  accept q := !q.1 && q.2

theorem addition_step (a b c carry valid : Bool) (x y z : Nat) :
    ((valid && decide ((a.toNat + b.toNat + carry.toNat) % 2 = c.toNat)) = true ∧
      x + y + (decide (2 ≤ a.toNat + b.toNat + carry.toNat)).toNat = z) ↔
    (valid = true ∧
      (a.toNat + 2*x) + (b.toNat + 2*y) + carry.toNat = c.toNat + 2*z) := by
  cases a <;> cases b <;> cases c <;> cases carry <;> cases valid <;>
    simp <;> omega

/-- The finite-state scan checks the full integer equation, with no width
restriction and without assuming that the inputs are canonically encoded. -/
theorem result_correct (q : automaton.Q) (left middle right : List Bool) :
    automaton.accept (result automaton q left middle right) = true ↔
      q.2 = true ∧ value left + value middle + q.1.toNat = value right := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [result_empty]
    rcases q with ⟨carry, valid⟩
    cases carry <;> cases valid <;> simp [automaton, value]
  · rw [result]
    simp only [h, ↓reduceDIte]
    rw [result_correct]
    change ((q.2 && decide (((left.head?.getD false).toNat +
      (middle.head?.getD false).toNat + q.1.toNat) % 2 =
      (right.head?.getD false).toNat)) = true ∧
      value left.tail + value middle.tail +
        (decide (2 ≤ (left.head?.getD false).toNat +
          (middle.head?.getD false).toNat + q.1.toNat)).toNat = value right.tail) ↔ _
    rw [addition_step]
    rw [← value_head_tail left, ← value_head_tail middle, ← value_head_tail right]
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega

/-- Concrete finite-TM execution on preloaded payload stacks. The parser that
supplies these stacks is a distinct obligation; this theorem does not assume
arithmetic answers in the input. -/
def run (left middle right : List Bool) :
    EvalsToInTime (machine automaton).step
      (cfg automaton (some ()) automaton.initial left middle right [])
      (some (cfg automaton none automaton.initial [] [] []
        [decide (value left + value middle = value right)]))
      (left.length + middle.length + right.length + 1) := by
  have heq : automaton.accept (result automaton automaton.initial left middle right) =
      decide (value left + value middle = value right) := by
    apply Bool.eq_iff_iff.mpr
    simpa [automaton] using result_correct automaton.initial left middle right
  have h := TripleScanner.run automaton automaton.initial left middle right []
  rw [heq] at h
  exact h

end RV.Extensions.UniformTC0.Routes.Machines.AdditionScanner
