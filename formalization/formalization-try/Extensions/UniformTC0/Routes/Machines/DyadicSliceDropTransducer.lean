module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducerSpec
public import Extensions.UniformTC0.Routes.Machines.FlexibleQueryComplete

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducer

open TripleScanner FlexibleQuery

inductive Phase where
  | drop | boundary | copy | restore | reject
deriving DecidableEq

instance : Fintype Phase :=
  Fintype.ofList [.drop, .boundary, .copy, .restore, .reject]
    (by intro p; cases p <;> simp)

abbrev control : Automaton where
  Q := Phase
  initial := .drop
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

/-- Asynchronous high-slice transducer. The left stack is a one-hot `2^k`;
the first `k` middle bits are discarded. The remaining middle word is reversed
onto the spare right stack and restored onto the output, preserving canonical
LSB-first order. -/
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
          (.load (setPhase .copy) <| .goto (fun _ => .scan))
          (.load (setPhase .reject) <| .goto (fun _ => .scan)))
      (.branch (fun s => s.1 == .copy)
        (.pop .middle rememberMiddle <|
          .branch middleNone
            (.load (setPhase .restore) <| .goto (fun _ => .scan))
            (.push .right middleBit <| .load (setPhase .copy) <|
              .goto (fun _ => .scan)))
        (.branch (fun s => s.1 == .restore)
          (.pop .right rememberRight <|
            .branch rightNone
              (.load (fun _ => initialState control) .halt)
              (.push .output rightBit <| .load (setPhase .restore) <|
                .goto (fun _ => .scan)))
          (.pop .left rememberLeft <| .pop .middle rememberMiddle <|
            .pop .right rememberRight <|
            .branch empty
              (.load (fun _ => initialState control) .halt)
              (.load (setPhase .reject) <| .goto (fun _ => .scan))))))

abbrev program := FlexibleQuery.program control scan
abbrev machine := FlexibleQuery.machine control scan
abbrev cfg := FlexibleQuery.scanCfg control scan

theorem step_drop_false (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .drop (false :: left) middle right out) =
      some (cfg (some .scan) .drop left middle.tail right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
    initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_drop_true (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .drop (true :: left) middle right out) =
      some (cfg (some .scan) .boundary left middle right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_boundary_nil (middle right out : List Bool) :
    machine.step (cfg (some .scan) .boundary [] middle right out) =
      some (cfg (some .scan) .copy [] middle right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_copy_cons (b : Bool) (middle right out : List Bool) :
    machine.step (cfg (some .scan) .copy [] (b :: middle) right out) =
      some (cfg (some .scan) .copy [] middle (b :: right) out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, middleNone, middleBit,
      FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
      Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_copy_nil (right out : List Bool) :
    machine.step (cfg (some .scan) .copy [] [] right out) =
      some (cfg (some .scan) .restore [] [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, middleNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_cons (b : Bool) (right out : List Bool) :
    machine.step (cfg (some .scan) .restore [] [] (b :: right) out) =
      some (cfg (some .scan) .restore [] [] right (b :: out)) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone, rightBit,
      FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
      Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_restore_nil (out : List Bool) :
    machine.step (cfg (some .scan) .restore [] [] [] out) =
      some (cfg none .drop [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducer
