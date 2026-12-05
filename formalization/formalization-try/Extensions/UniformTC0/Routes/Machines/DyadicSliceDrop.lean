module

public import Extensions.UniformTC0.Routes.Machines.DyadicSlice
public import Extensions.UniformTC0.Routes.Machines.FlexibleNumeric
public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropSpec

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
open TripleScanner FlexibleQuery

inductive Phase where
  | drop | boundary | compare | reject | accept
 deriving DecidableEq


instance : Fintype Phase :=
  Fintype.ofList [.drop, .boundary, .compare, .reject, .accept]
    (by intro q; cases q <;> simp)

/-- The automaton component supplies finite control; its synchronous transition
is unused by the asynchronous continuation. -/
abbrev control : Automaton where
  Q := Phase
  initial := .drop
  transition q _ _ _ := q
  accept q := decide (q = .accept)

abbrev State := TripleScanner.State control

def setPhase (p : Phase) (_ : State) : State := (p, none, none, none)
def leftNone (s : State) : Bool := s.2.1.isNone
def leftTrue (s : State) : Bool := s.2.1.getD false
def bothNone (s : State) : Bool := s.2.2.1.isNone && s.2.2.2.isNone
def pairEqual (s : State) : Bool := s.2.2.1.getD false == s.2.2.2.getD false

/-- A real asynchronous stack program for high slicing.  It consumes one
middle bit for every leading zero in the one-hot left field, verifies the
unique final one, and then compares the remaining middle and right words. -/
def scan : FlexibleQuery.Scan control :=
  .branch (fun s => s.1 == .drop)
    (.pop .left rememberLeft <|
      .branch leftNone
        (.load (setPhase .reject) <| .goto (fun _ => .scan))
        (.branch leftTrue
          (.load (setPhase .boundary) <| .goto (fun _ => .scan))
          (.pop .middle rememberMiddle <|
            .load (setPhase .drop) <| .goto (fun _ => .scan))))
    (.branch (fun s => s.1 == .boundary)
      (.pop .left rememberLeft <|
        .branch leftNone
          (.load (setPhase .compare) <| .goto (fun _ => .scan))
          (.load (setPhase .reject) <| .goto (fun _ => .scan)))
      (.branch (fun s => s.1 == .compare)
        (.pop .middle rememberMiddle <| .pop .right rememberRight <|
          .branch bothNone
            (.load (setPhase .accept) <| .goto (fun _ => .scan))
            (.branch pairEqual
              (.load (setPhase .compare) <| .goto (fun _ => .scan))
              (.load (setPhase .reject) <| .goto (fun _ => .scan))))
        (.pop .left rememberLeft <| .pop .middle rememberMiddle <|
          .pop .right rememberRight <|
          .branch empty
            (.push .output (fun s => s.1 == .accept) <|
              .load (fun _ => initialState control) .halt)
            (.load (fun s => setPhase s.1 s) <| .goto (fun _ => .scan)))))

abbrev machine := FlexibleQuery.machine control scan
abbrev cfg := FlexibleQuery.scanCfg control scan

theorem step_drop_false (left middle right output : List Bool) :
    machine.step (cfg (some .scan) .drop (false :: left) middle right output) =
      some (cfg (some .scan) .drop left middle.tail right output) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_drop_true (left middle right output : List Bool) :
    machine.step (cfg (some .scan) .drop (true :: left) middle right output) =
      some (cfg (some .scan) .boundary left middle right output) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft,
    initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_drop_nil (middle right output : List Bool) :
    machine.step (cfg (some .scan) .drop [] middle right output) =
      some (cfg (some .scan) .reject [] middle right output) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft,
    initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_boundary_nil (middle right output : List Bool) :
    machine.step (cfg (some .scan) .boundary [] middle right output) =
      some (cfg (some .scan) .compare [] middle right output) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft,
    initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_boundary_cons (b : Bool) (left middle right output : List Bool) :
    machine.step (cfg (some .scan) .boundary (b :: left) middle right output) =
      some (cfg (some .scan) .reject left middle right output) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft,
    initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

def comparePhase (middle right : List Bool) : Phase :=
  if middle = [] ∧ right = [] then .accept
  else if middle.head?.getD false = right.head?.getD false then .compare else .reject

theorem step_compare (middle right output : List Bool) :
    machine.step (cfg (some .scan) .compare [] middle right output) =
      some (cfg (some .scan) (comparePhase middle right) [] middle.tail right.tail output) := by
  cases middle <;> cases right
  · simp [machine, cfg, scan, comparePhase, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, bothNone, pairEqual,
      FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, rememberRight,
      initialState, Function.update]
    congr 2; funext k; cases k <;> rfl
  · rename_i b bs
    cases b <;> simp [machine, cfg, scan, comparePhase, FlexibleQuery.machine,
      FlexibleQuery.program, FlexibleQuery.cfg, FlexibleQuery.store, setPhase,
      bothNone, pairEqual, FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle,
      rememberRight, initialState, Function.update] <;>
      (congr 2; funext k; cases k <;> rfl)
  · rename_i b bs
    cases b <;> simp [machine, cfg, scan, comparePhase, FlexibleQuery.machine,
      FlexibleQuery.program, FlexibleQuery.cfg, FlexibleQuery.store, setPhase,
      bothNone, pairEqual, FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle,
      rememberRight, initialState, Function.update] <;>
      (congr 2; funext k; cases k <;> rfl)
  · rename_i b bs c cs
    cases b <;> cases c <;> simp [machine, cfg, scan, comparePhase,
      FlexibleQuery.machine, FlexibleQuery.program, FlexibleQuery.cfg,
      FlexibleQuery.store, setPhase, bothNone, pairEqual, FinTM2.step,
      TM2.step, TM2.stepAux, rememberMiddle, rememberRight, initialState,
      Function.update] <;> (congr 2; funext k; cases k <;> rfl)

theorem step_cleanup_empty (p : Phase) (hp : p = .reject ∨ p = .accept)
    (output : List Bool) :
    machine.step (cfg (some .scan) p [] [] [] output) =
      some (cfg none .drop [] [] [] ((p == .accept) :: output)) := by
  rcases hp with rfl | rfl <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, empty, FinTM2.step,
      TM2.step, TM2.stepAux, rememberLeft, rememberMiddle, rememberRight,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_cleanup_more (p : Phase) (hp : p = .reject ∨ p = .accept)
    (left middle right output : List Bool)
    (hne : left ≠ [] ∨ middle ≠ [] ∨ right ≠ []) :
    machine.step (cfg (some .scan) p left middle right output) =
      some (cfg (some .scan) p left.tail middle.tail right.tail output) := by
  rcases hp with rfl | rfl <;>
    cases left <;> cases middle <;> cases right <;>
    simp_all [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, empty, FinTM2.step,
      TM2.step, TM2.stepAux, rememberLeft, rememberMiddle, rememberRight,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)


/-- Cleanup consumes all three payload stacks in parallel and emits the phase's answer. -/
def cleanupRun (p : Phase) (hp : p = .reject ∨ p = .accept)
    (left middle right output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) p left middle right output)
      (some (cfg none .drop [] [] [] ((p == .accept) :: output)))
      (left.length + middle.length + right.length + 1) := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    refine { steps := 1, evals_in_steps := ?_, steps_le_m := by simp }
    simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using
      step_cleanup_empty p hp output
  · have hne : left ≠ [] ∨ middle ≠ [] ∨ right ≠ [] := by tauto
    have hs : EvalsToInTime machine.step
        (cfg (some .scan) p left middle right output)
        (some (cfg (some .scan) p left.tail middle.tail right.tail output)) 1 :=
      { steps := 1, evals_in_steps := by
          simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using
            step_cleanup_more p hp left middle right output hne,
        steps_le_m := le_rfl }
    have ht := cleanupRun p hp left.tail middle.tail right.tail output
    have hc := EvalsToInTime.trans machine.step 1
      (left.tail.length + middle.tail.length + right.tail.length + 1) _ _ _ hs ht
    refine { hc with steps_le_m := ?_ }
    apply le_trans hc.steps_le_m
    cases left <;> cases middle <;> cases right <;> simp_all <;> omega
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega



end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
