module

public import Extensions.TC0Investigation.TypedResearch20261126.Shared.Scanner

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Shared

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

private theorem replicate_succ_bool (n : Nat) (a : Bool) :
    List.replicate (Nat.succ n) a = a :: List.replicate n a := rfl

theorem scan_numHead_ones (neg : Bool) (width count r : Nat) :
    scan (List.replicate r true) (some (.numHead neg width, count)) =
      some (.numHead neg (width + r), count) := by
  induction r generalizing width with
  | zero =>
      simp
  | succ r ih =>
      rw [replicate_succ_bool r true]
      simp only [scan_cons, scanStep]
      rw [ih (width + 1)]
      exact congrArg (fun n => some (RatState.numHead neg n, count)) (by omega)

theorem scan_denHead_ones (width count r : Nat) :
    scan (List.replicate r true) (some (.denHead width, count)) =
      some (.denHead (width + r), count) := by
  induction r generalizing width with
  | zero =>
      simp
  | succ r ih =>
      rw [replicate_succ_bool r true]
      simp only [scan_cons, scanStep]
      rw [ih (width + 1)]
      exact congrArg (fun n => some (RatState.denHead n, count)) (by omega)

theorem scan_payload_ones_before (phase : Bool) (r t count : Nat) (ht : 0 < t) :
    scan (List.replicate r true) (some (.payload phase (r + t), count)) =
      some (.payload phase t, count) := by
  induction r generalizing t with
  | zero =>
      simp
  | succ r ih =>
      cases t with
      | zero =>
          omega
      | succ t =>
          rw [replicate_succ_bool r true]
          simp only [scan_cons]
          have hstep :
              scanStep (some (.payload phase (Nat.succ r + Nat.succ t), count)) true =
                some (.payload phase (r + Nat.succ t), count) := by
            have h : Nat.succ r + Nat.succ t = (r + t) + 2 := by omega
            rw [h]
            simp only [scanStep]
            exact congrArg (fun n => some (RatState.payload phase n, count)) (by omega)
          rw [hstep]
          exact ih (Nat.succ t) (by omega)

theorem scan_payload_ones_exact (phase : Bool) (d count : Nat) (hd : 0 < d) :
    scan (List.replicate d true) (some (.payload phase d, count)) =
      finishPayload phase count := by
  induction d with
  | zero =>
      omega
  | succ d ih =>
      cases d with
      | zero =>
          simp [scan, scanStep, finishPayload]
      | succ k =>
          rw [replicate_succ_bool (Nat.succ k) true]
          simp only [scan_cons]
          have hstep :
              scanStep (some (.payload phase (Nat.succ (Nat.succ k)), count)) true =
                some (.payload phase (Nat.succ k), count) := by
            simp [scanStep]
          rw [hstep]
          exact ih (by omega)

theorem scan_payload_ones_run_under (phase : Bool) (r t count : Nat) :
    scan (List.replicate r true ++ [false])
      (some (.payload phase (r + t + 2), count)) =
      some (.payload phase (t + 1), count) := by
  rw [scan_append]
  have h₁ :
      scan (List.replicate r true) (some (.payload phase (r + t + 2), count)) =
        some (.payload phase (t + 2), count) := by
    simpa [Nat.add_assoc] using
      scan_payload_ones_before phase r (t + 2) count (by omega)
  rw [h₁]
  simp [scanStep]

theorem scan_num_payload_cross (d t count : Nat) (hd : 0 < d) :
    scan (List.replicate (d + t + 1) true ++ [false])
      (some (.payload false d, count)) =
      some (.payload true (t + 1), count) := by
  have hsplit :
      List.replicate (d + t + 1) true =
        List.replicate d true ++ List.replicate (t + 1) true := by
    rw [show d + t + 1 = d + (t + 1) by omega]
    exact List.replicate_add d (t + 1) true
  rw [hsplit]
  simp only [scan_append]
  rw [scan_payload_ones_exact false d count hd]
  simp [finishPayload]
  rw [scan_denHead_ones]
  simp [scanStep]

theorem scan_den_payload_cross (d t count : Nat) (hd : 0 < d) :
    scan (List.replicate (d + t + 2) true ++ [false])
      (some (.payload true d, count)) =
      some (.payload false (t + 1), count + 1) := by
  have hsplit :
      List.replicate (d + t + 2) true =
        List.replicate d true ++ List.replicate (t + 2) true := by
    rw [show d + t + 2 = d + (t + 2) by omega]
    exact List.replicate_add d (t + 2) true
  have hsign :
      scan (List.replicate (t + 2) true) (some (.sign, count + 1)) =
        some (.numHead true (t + 1), count + 1) := by
    have hsplit' :
        List.replicate (t + 2) true =
          List.replicate 1 true ++ List.replicate (t + 1) true := by
      rw [show t + 2 = 1 + (t + 1) by omega]
      exact List.replicate_add 1 (t + 1) true
    rw [hsplit']
    simp only [scan_append]
    have hfirst :
        scan (List.replicate 1 true) (some (.sign, count + 1)) =
          some (.numHead true 0, count + 1) := by
      simp [scan, scanStep]
    rw [hfirst]
    simpa using scan_numHead_ones true 0 (count + 1) (t + 1)
  rw [hsplit]
  simp only [scan_append]
  rw [scan_payload_ones_exact true d count hd]
  simp [finishPayload]
  rw [hsign]
  simp [scanStep]

theorem scan_initialize :
    scan ((false :: List.replicate 8 true) ++ [false]) (some (.sign, 0)) =
      some (.payload false 8, 0) := by
  rw [scan_append]
  have h₁ :
      scan (false :: List.replicate 8 true) (some (.sign, 0)) =
        some (.numHead false 8, 0) := by
    simp only [scan_cons, scanStep]
    simpa using scan_numHead_ones false 0 0 8
  rw [h₁]
  simp [scanStep]

theorem scan_finaltail_numPayload40 (count : Nat) :
    scan (List.replicate 40 true ++ [true, false, true])
      (some (.payload false 40, count)) =
      some (.sign, count + 1) := by
  rw [scan_append]
  have h40 :
      scan (List.replicate 40 true) (some (.payload false 40, count)) =
        some (.denHead 0, count) := by
    simpa [finishPayload] using
      scan_payload_ones_exact false 40 count (by omega)
  rw [h40]
  simp [scanStep, finishPayload]

theorem scan_finaltail_numPayload8 (count : Nat) :
    scan (List.replicate 40 true ++ [true, false, true])
      (some (.payload false 8, count)) =
      some (.payload true 32, count) := by
  have hsplit :
      List.replicate 40 true =
        List.replicate 8 true ++ List.replicate 32 true := by
    rw [show 40 = 8 + 32 by omega]
    exact List.replicate_add 8 32 true
  rw [hsplit]
  simp only [List.append_assoc, scan_append]
  have h8 :
      scan (List.replicate 8 true) (some (.payload false 8, count)) =
        some (.denHead 0, count) := by
    simpa [finishPayload] using
      scan_payload_ones_exact false 8 count (by omega)
  rw [h8]
  have h32 :
      scan (List.replicate 32 true) (some (.denHead 0, count)) =
        some (.denHead 32, count) := by
    simpa using scan_denHead_ones 0 count 32
  rw [h32]
  simp [scanStep]

end RV.Extensions.TC0Investigation.TypedResearch20261126.Shared
