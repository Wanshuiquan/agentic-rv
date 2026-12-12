module

public import CrvBlock2.HellyRQC

@[expose] public section

namespace LeanVerus.Frontend

/-!
These specializations expose the rational comparison operations used by the
generic Helly model. The equivalence proofs check the specialization against
the repository's abstract bound order.
-/

def lowerLeQ (a b : CRV.LowerBound Rat) : Prop :=
  match a, b with
  | .negInf, _ => True
  | .finite _ _, .negInf => False
  | .finite x sx, .finite y sy => x < y ∨ (x = y ∧ sx ≤ sy)

def upperLeQ (a b : CRV.UpperBound Rat) : Prop :=
  match a, b with
  | _, .posInf => True
  | .posInf, .finite _ _ => False
  | .finite x sx, .finite y sy => x < y ∨ (x = y ∧ sy ≤ sx)

theorem lowerLeQ_iff (a b : CRV.LowerBound Rat) :
    lowerLeQ a b ↔ CRV.leLower a b := by
  cases a with
  | negInf => simp [lowerLeQ]
  | finite x sx =>
    cases b with
    | negInf =>
      simp only [lowerLeQ, false_iff]
      intro h
      have impossible : CRV.LowerBound.finite x sx = .negInf :=
        le_antisymm h (CRV.leLower_negInf _)
      cases impossible
    | finite y sy => exact (CRV.leLower_finite x y sx sy).symm

theorem upperLeQ_iff (a b : CRV.UpperBound Rat) :
    upperLeQ a b ↔ CRV.leUpper a b := by
  cases b with
  | posInf => simp [upperLeQ]
  | finite y sy =>
    cases a with
    | posInf =>
      simp only [upperLeQ, false_iff]
      intro h
      have impossible : CRV.UpperBound.posInf = .finite y sy :=
        le_antisymm h (CRV.leUpper_posInf _)
      cases impossible
    | finite x sx => exact (CRV.leUpper_finite x y sx sy).symm

open Classical in
noncomputable def maxLowerQ (a b : CRV.LowerBound Rat) : CRV.LowerBound Rat :=
  if lowerLeQ a b then b else a

open Classical in
noncomputable def minUpperQ (a b : CRV.UpperBound Rat) : CRV.UpperBound Rat :=
  if upperLeQ a b then a else b

theorem maxLowerQ_eq (a b : CRV.LowerBound Rat) :
    maxLowerQ a b = CRV.maxLower a b := by
  unfold maxLowerQ CRV.maxLower
  split
  next h => exact (max_eq_right ((lowerLeQ_iff a b).mp h)).symm
  next h => exact (max_eq_left (le_of_not_ge (h ∘ (lowerLeQ_iff a b).mpr))).symm

theorem minUpperQ_eq (a b : CRV.UpperBound Rat) :
    minUpperQ a b = CRV.minUpper a b := by
  unfold minUpperQ CRV.minUpper
  split
  next h => exact (min_eq_left ((upperLeQ_iff a b).mp h)).symm
  next h => exact (min_eq_right (le_of_not_ge (h ∘ (upperLeQ_iff a b).mpr))).symm

def hellyDecisionQ (lo : CRV.LowerBound Rat) (hi : CRV.UpperBound Rat)
    (excluded : List Rat) : Bool :=
  CRV.hellyDecideBounds lo hi (fun x => excluded.contains x)

def containsRatElemQ (excl : List Rat) (target : Rat) : Bool :=
  excl.contains target

theorem containsRatElemQ_iff (excl : List Rat) (target : Rat) :
    containsRatElemQ excl target = true ↔ ∃ (i : Nat) (h : i < excl.length), excl[i]'h = target := by
  exact List.contains_iff_mem.trans List.mem_iff_getElem

theorem lowerLeQ_trans (a b c : CRV.LowerBound Rat)
    (hab : lowerLeQ a b) (hbc : lowerLeQ b c) : lowerLeQ a c :=
  (lowerLeQ_iff a c).mpr (le_trans ((lowerLeQ_iff a b).mp hab) ((lowerLeQ_iff b c).mp hbc))

theorem upperLeQ_trans (a b c : CRV.UpperBound Rat)
    (hab : upperLeQ a b) (hbc : upperLeQ b c) : upperLeQ a c :=
  (upperLeQ_iff a c).mpr (le_trans ((upperLeQ_iff a b).mp hab) ((upperLeQ_iff b c).mp hbc))

def closedSingletonQ (lo : CRV.LowerBound Rat) (hi : CRV.UpperBound Rat) : Prop :=
  match lo, hi with
  | .finite l ls, .finite u us => l = u ∧ ls = false ∧ us = false
  | _, _ => False

/-- Helly reaches its exclusion callback precisely when both endpoints are
finite, closed, and equal. The probe fixes the callback to opposite booleans
and observes a change in the decision. -/
theorem hellyProbe_iff_closedSingletonQ (lo : CRV.LowerBound Rat)
    (hi : CRV.UpperBound Rat) :
    (CRV.hellyDecideBounds lo hi (fun _ => false) ≠ CRV.hellyDecideBounds lo hi (fun _ => true)) ↔
      closedSingletonQ lo hi := by
  cases lo <;> cases hi <;> simp [CRV.hellyDecideBounds, closedSingletonQ]
  rename_i l ls u us
  rcases lt_trichotomy l u with hlt | rfl | hgt
  · simp [hlt, hlt.ne]
  · cases ls <;> cases us <;> simp
  · simp [hgt, not_lt_of_gt hgt, hgt.ne']

end LeanVerus.Frontend
