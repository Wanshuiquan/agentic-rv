module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducerRun

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducer
open TripleScanner FlexibleQuery

inductive Phase where
  | start | copy | restore | shift | boundary | drain
  deriving DecidableEq
instance : Fintype Phase := Fintype.ofList
  [.start, .copy, .restore, .shift, .boundary, .drain]
  (by intro p; cases p <;> simp)
abbrev control : Automaton where
  Q := Phase
  initial := .start
  transition p _ _ _ := p
  accept _ := false
abbrev State := TripleScanner.State control
def setPhase (p : Phase) (_ : State) : State := (p, none, none, none)
def leftNone (s : State) : Bool := s.2.1.isNone
def leftTrue (s : State) : Bool := s.2.1.getD false
def middleNone (s : State) : Bool := s.2.2.1.isNone
def middleBit (s : State) : Bool := s.2.2.1.getD false
def rightNone (s : State) : Bool := s.2.2.2.isNone
def rightBit (s : State) : Bool := s.2.2.2.getD false

/-- Multiplication by a serialized one-hot power. Zero is kept canonical;
nonzero words are copied before the low zero bits are prepended. -/
def scan : FlexibleQuery.Scan control :=
  .branch (fun s => s.1 == .start)
    (.pop .middle rememberMiddle <| .branch middleNone
      (.load (setPhase .drain) <| .goto (fun _ => .scan))
      (.push .right middleBit <| .load (setPhase .copy) <| .goto (fun _ => .scan)))
  (.branch (fun s => s.1 == .copy)
    (.pop .middle rememberMiddle <| .branch middleNone
      (.load (setPhase .restore) <| .goto (fun _ => .scan))
      (.push .right middleBit <| .load (setPhase .copy) <| .goto (fun _ => .scan)))
  (.branch (fun s => s.1 == .restore)
    (.pop .right rememberRight <| .branch rightNone
      (.load (setPhase .shift) <| .goto (fun _ => .scan))
      (.push .output rightBit <| .load (setPhase .restore) <| .goto (fun _ => .scan)))
  (.branch (fun s => s.1 == .shift)
    (.pop .left rememberLeft <| .branch leftNone
      (.load (fun _ => initialState control) .halt)
      (.branch leftTrue
        (.load (setPhase .boundary) <| .goto (fun _ => .scan))
        (.push .output (fun _ => false) <| .load (setPhase .shift) <| .goto (fun _ => .scan))))
    (.pop .left rememberLeft <| .branch leftNone
      (.load (fun _ => initialState control) .halt)
      (.load (setPhase .drain) <| .goto (fun _ => .scan))))))
abbrev program := FlexibleQuery.program control scan
abbrev machine := FlexibleQuery.machine control scan
abbrev cfg := FlexibleQuery.scanCfg control scan
abbrev encoding := DyadicSliceDropTransducer.encoding

theorem step_start_cons (b : Bool) (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .start left (b :: middle) right out) =
      some (cfg (some .scan) .copy left middle (b :: right) out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_start_nil (left right out : List Bool) :
    machine.step (cfg (some .scan) .start left [] right out) =
      some (cfg (some .scan) .drain left [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_copy_cons (b : Bool) (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .copy left (b :: middle) right out) =
      some (cfg (some .scan) .copy left middle (b :: right) out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_copy_nil (left right out : List Bool) :
    machine.step (cfg (some .scan) .copy left [] right out) =
      some (cfg (some .scan) .restore left [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_cons (b : Bool) (left right out : List Bool) :
    machine.step (cfg (some .scan) .restore left [] (b :: right) out) =
      some (cfg (some .scan) .restore left [] right (b :: out)) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_restore_nil (left out : List Bool) :
    machine.step (cfg (some .scan) .restore left [] [] out) =
      some (cfg (some .scan) .shift left [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_shift_false (left out : List Bool) :
    machine.step (cfg (some .scan) .shift (false :: left) [] [] out) =
      some (cfg (some .scan) .shift left [] [] (false :: out)) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_shift_true (left out : List Bool) :
    machine.step (cfg (some .scan) .shift (true :: left) [] [] out) =
      some (cfg (some .scan) .boundary left [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_drain_cons (b : Bool) (left out : List Bool) :
    machine.step (cfg (some .scan) .drain (b :: left) [] [] out) =
      some (cfg (some .scan) .drain left [] [] out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_boundary_nil (out : List Bool) :
    machine.step (cfg (some .scan) .boundary [] [] [] out) =
      some (cfg none .start [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_drain_nil (out : List Bool) :
    machine.step (cfg (some .scan) .drain [] [] [] out) =
      some (cfg none .start [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, middleBit, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    rememberRight, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducer
