module

public import Extensions.UniformTC0.Model.Timed.ORCleanup

@[expose] public section

open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

@[simp] theorem primaryScanState_needsInputCompare (s : State) (g n : List Bool) :
    needsInputCompare (primaryScanState s g n) = needsInputCompare s := by
  simp [needsInputCompare, isInput]

@[simp] theorem primaryScanState_needsEdgeCompare (s : State) (g n : List Bool) :
    needsEdgeCompare (primaryScanState s g n) = needsEdgeCompare s := by
  simp [needsEdgeCompare]

@[simp] def primaryScanState_argClass (s : State) (gate n : List Bool) :
    (primaryScanState s gate n).argClass = s.argClass :=
  match gate, n with
  | [], [] => by simp [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight]
  | bit :: gate, [] => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_argClass
          (rememberPrimaryRight (rememberPrimaryLeft s (some bit)) none) gate []
  | [], bit :: n => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_argClass
          (rememberPrimaryRight (rememberPrimaryLeft s none) (some bit)) [] n
  | l :: gate, r :: n => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_argClass
          (rememberPrimaryRight (rememberPrimaryLeft s (some l)) (some r)) gate n
termination_by gate.length + n.length

/-- Finish a primary-only query, including clearing all copied payloads. -/
def finishPrimary (s : State) (gate n arg : List Bool)
    (hi : needsInputCompare s = false) (he : needsEdgeCompare s = false) :
    EvalsToInTime machine.step
      (cfg (some .comparePrimary) s [] [] n n gate gate arg [])
      (some (haltList machine [primaryAnswer (primaryScanState s gate n)]))
      (2 * (n.length + gate.length + arg.length) + 2) := by
  have hscan := comparePrimaryFrom s gate n [] [] n gate arg []
  have hscan' : EvalsToInTime machine.step
      (cfg (some .comparePrimary) s [] [] n n gate gate arg [])
      (some (cfg (some .cleanup) cleanupState [] [] [] n [] gate arg
        [primaryAnswer (primaryScanState s gate n)]))
      (max gate.length n.length + 1) := by
    simpa [afterPrimaryCfg, hi, he] using hscan
  have hclean := cleanupBounded (n.length + gate.length + arg.length)
    [] [] [] n [] gate arg [primaryAnswer (primaryScanState s gate n)]
    (by simp) (by simp) (by simp) (by omega) (by simp) (by omega) (by omega)
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ hscan' hclean
  exact { h with steps_le_m := by have := h.steps_le_m; omega }

/-- Finish input queries by comparing the argument with the saved gate field. -/
def finishInput (s : State) (gate n arg : List Bool)
    (hi : needsInputCompare s = true) :
    EvalsToInTime machine.step
      (cfg (some .comparePrimary) s [] [] n n gate gate arg [])
      (some (haltList machine
        [secondaryAnswer (secondaryScanState (primaryScanState s gate n) arg gate)]))
      (3 * (n.length + gate.length + arg.length) + 3) := by
  have hscan := comparePrimaryFrom s gate n [] [] n gate arg []
  have hscan' : EvalsToInTime machine.step
      (cfg (some .comparePrimary) s [] [] n n gate gate arg [])
      (some (cfg (some .compareInput) (primaryScanState s gate n)
        [] [] [] n [] gate arg [])) (max gate.length n.length + 1) := by
    simpa [afterPrimaryCfg, hi] using hscan
  have hsecond := compareInputFrom (primaryScanState s gate n) arg gate [] [] n []
  have hclean := cleanupBounded n.length [] [] [] n [] [] []
    [secondaryAnswer (secondaryScanState (primaryScanState s gate n) arg gate)]
    (by simp) (by simp) (by simp) le_rfl (by simp) (by simp) (by simp)
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ hscan'
    (EvalsToInTime.trans machine.step _ _ _ _ _ hsecond hclean)
  exact { h with steps_le_m := by have := h.steps_le_m; omega }

/-- Finish edge queries by comparing the child argument with the saved size. -/
def finishEdge (s : State) (gate n arg : List Bool)
    (hi : needsInputCompare s = false) (he : needsEdgeCompare s = true) :
    EvalsToInTime machine.step
      (cfg (some .comparePrimary) s [] [] n n gate gate arg [])
      (some (haltList machine
        [secondaryAnswer (secondaryScanState (primaryScanState s gate n) arg n)]))
      (3 * (n.length + gate.length + arg.length) + 3) := by
  have hscan := comparePrimaryFrom s gate n [] [] n gate arg []
  have hscan' : EvalsToInTime machine.step
      (cfg (some .comparePrimary) s [] [] n n gate gate arg [])
      (some (cfg (some .compareEdge) (primaryScanState s gate n)
        [] [] [] n [] gate arg [])) (max gate.length n.length + 1) := by
    simpa [afterPrimaryCfg, hi, he] using hscan
  have hsecond := compareEdgeFrom (primaryScanState s gate n) arg n [] [] gate []
  have hclean := cleanupBounded gate.length [] [] [] [] [] gate []
    [secondaryAnswer (secondaryScanState (primaryScanState s gate n) arg n)]
    (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl (by simp)
  have h := EvalsToInTime.trans machine.step _ _ _ _ _ hscan'
    (EvalsToInTime.trans machine.step _ _ _ _ _ hsecond hclean)
  exact { h with steps_le_m := by have := h.steps_le_m; omega }

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
