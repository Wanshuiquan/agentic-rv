module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 4000000

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Gates

/-- Phase, twice the remaining payload length plus one, completed rationals. -/
abbrev RunState := Bool × Int × Nat

/-- Action of a zero-terminated one-run of length `A / 2`. -/
def typedStep (s : RunState) (A : Int) : RunState :=
  if A < s.2.1 then
    (s.1, s.2.1 - A, s.2.2)
  else
    (!s.1, A - s.2.1 - (if s.1 then 2 else 0),
      s.2.2 + (if s.1 then 1 else 0))

def typedFold (xs : List Int) (s : RunState) : RunState := xs.foldl typedStep s

/-- Margins exclude a zero at the last payload bit or an empty field. -/
def typedSafeStep (s : RunState) (A : Int) : Prop :=
  0 < A ∧ A % 2 = 0 ∧
    (A + 3 ≤ s.2.1 ∨ s.2.1 ≤ A - (if s.1 then 5 else 3))

def typedSafeFold (s : RunState) : List Int → Prop
  | [] => True
  | A :: xs => typedSafeStep s A ∧ typedSafeFold (typedStep s A) xs

theorem typedFold_append (xs ys : List Int) (s : RunState) :
    typedFold (xs ++ ys) s = typedFold ys (typedFold xs s) := by
  simp [typedFold, List.foldl_append]

theorem typedSafeFold_append (xs ys : List Int) (s : RunState) :
    typedSafeFold s (xs ++ ys) ↔
      typedSafeFold s xs ∧ typedSafeFold (typedFold xs s) ys := by
  induction xs generalizing s with
  | nil => simp [typedSafeFold, typedFold]
  | cons a xs ih => simp [typedSafeFold, typedFold, ih, and_assoc]

theorem typedFold_four (w r : Int) (hr5 : 5 ≤ r) (hrw : r ≤ w - 5)
    (p b c : Bool) (k : Nat) :
    typedFold [3*w, 7*w, w, 3*w]
      (p, r + (if b then 2*w else 0) + (if c then 8*w else 0), k) =
    (p, r + (if p then 2 else -2) + (if b || c then 2*w else 0), k+1) := by
  cases p <;> cases b <;> cases c <;>
    simp (disch := omega) only [typedFold, List.foldl_cons, List.foldl_nil, typedStep, Prod.fst, Prod.snd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ite_eq_left, ite_eq_right, Prod.mk.injEq] <;> simp_all <;> omega

theorem typedFold_two (w r : Int) (hr5 : 5 ≤ r) (hrw : r ≤ w - 5)
    (p b : Bool) (k : Nat) :
    typedFold (if b then [3*w, 5*w] else [4*w, 4*w]) (p,r,k) =
    (p, r + (if p then 2 else -2) + (if b then 2*w else 0), k+1) := by
  cases p <;> cases b <;>
    simp (disch := omega) only [typedFold, List.foldl_cons, List.foldl_nil, typedStep, Prod.fst, Prod.snd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ite_eq_left, ite_eq_right, Prod.mk.injEq] <;> simp_all <;> omega

end RV.Extensions.TC0Investigation.TypedResearch20261126.Gates
