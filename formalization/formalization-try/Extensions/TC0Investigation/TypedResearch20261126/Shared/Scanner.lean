module

public import Extensions.TC0Investigation.BoundaryVerification.Sequential.BinaryRatParser

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Shared

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

/-- A bitwise scanner for the unchanged sign/numerator/denominator grammar.
The natural counter counts completed rational fields. -/
inductive RatState where
  | sign
  | numHead (negative : Bool) (width : Nat)
  | denHead (width : Nat)
  | payload (denominator : Bool) (remaining : Nat)
  deriving DecidableEq, Repr

abbrev ScanState := Option (RatState × Nat)

def finishPayload (denominator : Bool) (count : Nat) : ScanState :=
  if denominator then some (.sign, count + 1) else some (.denHead 0, count)

def scanStep : ScanState → Bool → ScanState
  | none, _ => none
  | some (.sign, count), bit => some (.numHead bit 0, count)
  | some (.numHead neg width, count), true => some (.numHead neg (width + 1), count)
  | some (.numHead neg 0, count), false =>
      if neg then none else some (.denHead 0, count)
  | some (.numHead _ (width + 1), count), false =>
      some (.payload false (width + 1), count)
  | some (.denHead width, count), true => some (.denHead (width + 1), count)
  | some (.denHead 0, _), false => none
  | some (.denHead (width + 1), count), false =>
      some (.payload true (width + 1), count)
  | some (.payload _ 0, _), _ => none
  | some (.payload phase 1, count), true => finishPayload phase count
  | some (.payload _ 1, _), false => none
  | some (.payload phase (remaining + 2), count), _ =>
      some (.payload phase (remaining + 1), count)

def scan (bits : List Bool) (initial : ScanState) : ScanState :=
  bits.foldl scanStep initial

@[simp] theorem scan_append (xs ys : List Bool) (s : ScanState) :
    scan (xs ++ ys) s = scan ys (scan xs s) := by
  simp [scan, List.foldl_append]

@[simp] theorem scan_nil (s : ScanState) : scan [] s = s := rfl

@[simp] theorem scan_cons (bit : Bool) (bits : List Bool) (s : ScanState) :
    scan (bit :: bits) s = scan bits (scanStep s bit) := rfl

@[simp] theorem scan_none (bits : List Bool) : scan bits none = none := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simpa [scan, scanStep] using ih

end RV.Extensions.TC0Investigation.TypedResearch20261126.Shared
