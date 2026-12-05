module

public import Extensions.UniformTC0.Model.RandomAccess.Compiler

@[expose] public section

open Computability Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess
namespace FiniteAlphabetTM2

variable (S : FiniteAlphabetTM2)

noncomputable local instance compilerTapeKDecidableEq : DecidableEq S.tm.K := S.tm.kDecidableEq

def stackTape (k : S.tm.K) (free : Nat) (stack : List (S.tm.Γ k)) :
    Standard.Tape S.Symbol where
  left := List.replicate free none
  head := match stack with
    | [] => some S.bottom
    | value :: _ => some (S.cell ⟨k, value⟩)
  right := match stack with
    | [] => []
    | _ :: values =>
        values.map (fun value => some (S.cell ⟨k, value⟩)) ++ [some S.bottom]
  position := -(stack.length : Int)

@[simp] theorem decodeCell_bottom (k : S.tm.K) :
    S.decodeCell k (some S.bottom) = none := by
  simp [decodeCell, bottom]

@[simp] theorem stackTape_head_nil (k : S.tm.K) (free : Nat) :
    (S.stackTape k free []).head = some S.bottom := rfl

@[simp] theorem stackTape_head_cons (k : S.tm.K) (free : Nat)
    (value : S.tm.Γ k) (stack : List (S.tm.Γ k)) :
    (S.stackTape k free (value :: stack)).head = some (S.cell ⟨k, value⟩) := rfl

@[simp] theorem decodeCell_stackTape (k : S.tm.K) (free : Nat)
    (stack : List (S.tm.Γ k)) :
    S.decodeCell k (S.stackTape k free stack).head = stack.head? := by
  cases stack with
  | nil => simp [stackTape, decodeCell, bottom]
  | cons value stack => simp [stackTape, decodeCell, cell]

/-- Moving left and writing implements one stack push.  Blank cells left by
earlier pops are reused; at the left boundary the tape creates one blank cell. -/
theorem push_stackTape (k : S.tm.K) (free : Nat) (value : S.tm.Γ k)
    (stack : List (S.tm.Γ k)) :
    ((S.stackTape k free stack).move .left).write (some (S.cell ⟨k, value⟩)) =
      S.stackTape k (free - 1) (value :: stack) := by
  cases free with
  | zero =>
      cases stack <;> simp [stackTape, Standard.Tape.move, Standard.Tape.write,
        cell, bottom]
      <;> ring
  | succ free =>
      cases stack <;> simp [stackTape, Standard.Tape.move, Standard.Tape.write,
        cell, bottom, List.replicate_succ, Nat.add_comm]
      <;> ring

/-- Clearing the current top and moving right implements a nonempty stack pop. -/
theorem pop_stackTape (k : S.tm.K) (free : Nat) (value : S.tm.Γ k)
    (stack : List (S.tm.Γ k)) :
    (S.stackTape k free (value :: stack)).act none .right =
      S.stackTape k (free + 1) stack := by
  cases stack <;> simp [stackTape, Standard.Tape.act, Standard.Tape.write,
    Standard.Tape.move, cell, bottom, List.replicate_succ, Nat.add_comm]
  <;> ring

/-- Popping an empty stack observes the bottom marker and leaves it in place. -/
@[simp] theorem empty_stackTape_stay (k : S.tm.K) (free : Nat) :
    (S.stackTape k free []).act (some S.bottom) .stay = S.stackTape k free [] := by
  simp [stackTape, Standard.Tape.act, Standard.Tape.write, Standard.Tape.move]

end FiniteAlphabetTM2
end RV.Extensions.UniformTC0.Model.RandomAccess
