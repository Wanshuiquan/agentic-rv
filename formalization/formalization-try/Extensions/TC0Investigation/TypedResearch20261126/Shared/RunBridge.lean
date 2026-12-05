module

public import Extensions.TC0Investigation.TypedResearch20261126.Shared.ScannerRuns
public import Extensions.TC0Investigation.TypedResearch20261126.Gates.Transitions
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.WeightedStream

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Shared

open Gates
open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

/-- A safe odd fold coordinate represents a positive remaining payload length. -/
def toScan (s : RunState) : ScanState :=
  some (.payload s.1 (s.2.1 / 2).toNat, s.2.2)

theorem typedStep_coordinate (s : RunState) (a : Int)
    (hu : 3 ≤ s.2.1) (ho : s.2.1 % 2 = 1)
    (hs : typedSafeStep s a) :
    3 ≤ (typedStep s a).2.1 ∧ (typedStep s a).2.1 % 2 = 1 := by
  rcases s with ⟨p, u, k⟩
  change 3 ≤ u at hu
  change u % 2 = 1 at ho
  cases p <;> simp only [typedSafeStep, Prod.fst, Prod.snd, Bool.false_eq_true,
    ite_false, ite_true] at hs
  all_goals
    unfold typedStep
    simp only [Prod.fst, Prod.snd, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true]
    split <;> simp only [Prod.fst, Prod.snd] <;> omega

theorem toScan_payload (phase : Bool) (d count : Nat) :
    toScan (phase, 2 * (d : Int) + 1, count) = some (.payload phase d, count) := by
  simp only [toScan, Prod.fst, Prod.snd]
  have h : ((2 * (d : Int) + 1) / 2).toNat = d := by omega
  rw [h]

/-- A safe abstract fold step is exactly one zero-terminated run in the bitwise
scanner, including the denominator/sign phase and completed-row counter. -/
theorem scan_weightRun (s : RunState) (a : Int)
    (hu : 3 ≤ s.2.1) (ho : s.2.1 % 2 = 1)
    (hs : typedSafeStep s a) :
    scan (List.replicate (weightRun a) true ++ [false]) (toScan s) =
      toScan (typedStep s a) := by
  rcases s with ⟨p, u, k⟩
  change 3 ≤ u at hu
  change u % 2 = 1 at ho
  have ha := hs.1
  have he := hs.2.1
  let d : Nat := (u / 2).toNat
  let r : Nat := weightRun a
  have hd : 0 < d := by dsimp [d]; omega
  have hdu : u = 2 * (d : Int) + 1 := by dsimp [d]; omega
  have har : a = 2 * ((r : Int) + 1) := by dsimp [r, weightRun]; omega
  have hin : toScan (p, u, k) = some (.payload p d, k) := by
    rw [hdu, toScan_payload]
  rw [hin]
  change scan (List.replicate r true ++ [false]) (some (.payload p d, k)) = _
  by_cases hlt : a < u
  · have hmargin : a + 3 ≤ u := by
      cases p <;> simp [typedSafeStep] at hs <;> omega
    let t : Nat := d - r - 2
    have hdt : d = r + t + 2 := by dsimp [t]; omega
    have hout : typedStep (p, u, k) a = (p, 2 * ((t + 1 : Nat) : Int) + 1, k) := by
      simp only [typedStep, Prod.fst, Prod.snd, hlt, ite_true]
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    rw [hout, toScan_payload, hdt]
    exact scan_payload_ones_run_under p r t k
  · cases p with
    | false =>
      have hmargin : u ≤ a - 3 := by
        simp [typedSafeStep] at hs
        omega
      let t : Nat := r - d - 1
      have hrt : r = d + t + 1 := by dsimp [t]; omega
      have hout : typedStep (false, u, k) a =
          (true, 2 * ((t + 1 : Nat) : Int) + 1, k) := by
        simp only [typedStep, Prod.fst, Prod.snd, hlt, ite_false,
          Bool.not_false, Bool.false_eq_true, sub_zero, Nat.add_zero]
        simp only [Prod.mk.injEq, true_and, and_true]
        omega
      rw [hout, toScan_payload, hrt]
      exact scan_num_payload_cross d t k hd
    | true =>
      have hmargin : u ≤ a - 5 := by
        simp [typedSafeStep] at hs
        omega
      let t : Nat := r - d - 2
      have hrt : r = d + t + 2 := by dsimp [t]; omega
      have hout : typedStep (true, u, k) a =
          (false, 2 * ((t + 1 : Nat) : Int) + 1, k + 1) := by
        simp only [typedStep, Prod.fst, Prod.snd, hlt, ite_false,
          Bool.not_true, ite_true]
        simp only [Prod.mk.injEq, true_and, and_true]
        omega
      rw [hout, toScan_payload, hrt]
      exact scan_den_payload_cross d t k hd

/-- The complete safe fold word has exactly the same state and count as the
actual bitwise scanner. No constant-depth claim is used in this bridge. -/
theorem scan_weightBits (ws : List Int) (s : RunState)
    (hu : 3 ≤ s.2.1) (ho : s.2.1 % 2 = 1)
    (hs : typedSafeFold s ws) :
    scan (weightBits ws) (toScan s) = toScan (typedFold ws s) := by
  induction ws generalizing s with
  | nil => rfl
  | cons a ws ih =>
      change typedSafeStep s a ∧ typedSafeFold (typedStep s a) ws at hs
      have hnext := typedStep_coordinate s a hu ho hs.1
      have hbits : weightBits (a :: ws) =
          (List.replicate (weightRun a) true ++ [false]) ++ weightBits ws := by
        simp [weightBits,
          RV.Extensions.TC0Investigation.BoundaryVerification.Construction.runEncoding]
      rw [hbits, scan_append, scan_weightRun s a hu ho hs.1]
      exact ih (typedStep s a) hnext.1 hnext.2 hs.2

end RV.Extensions.TC0Investigation.TypedResearch20261126.Shared
