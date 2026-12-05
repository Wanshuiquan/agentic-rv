module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducerSpec
public import Extensions.UniformTC0.Routes.Machines.FlexibleQueryComplete

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.LowTransducer

open TripleScanner FlexibleQuery

inductive Phase where
  | collect | boundary | discard | trim | restore | reject
deriving DecidableEq

instance : Fintype Phase :=
  Fintype.ofList [.collect, .boundary, .discard, .trim, .restore, .reject]
    (by intro p; cases p <;> simp)

abbrev control : Automaton where
  Q := Phase
  initial := .collect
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

/-- Read exactly the low positions selected by the one-hot exponent.  The
temporary right stack is highest-bit first.  `trim` removes precisely the
noncanonical high zeroes before `restore` emits the canonical LSB-first word. -/
def scan : FlexibleQuery.Scan control :=
  .branch (fun s => s.1 == .collect)
    (.pop .left rememberLeft <|
      .branch leftNone
        (.load (setPhase .reject) <| .goto (fun _ => .scan))
        (.branch leftTrue
          (.load (setPhase .boundary) <| .goto (fun _ => .scan))
          (.pop .middle rememberMiddle <|
            .branch middleNone
              (.load (setPhase .collect) <| .goto (fun _ => .scan))
              (.push .right middleBit <| .load (setPhase .collect) <|
                .goto (fun _ => .scan)))))
    (.branch (fun s => s.1 == .boundary)
      (.pop .left rememberLeft <|
        .branch leftNone
          (.load (setPhase .discard) <| .goto (fun _ => .scan))
          (.load (setPhase .reject) <| .goto (fun _ => .scan)))
      (.branch (fun s => s.1 == .discard)
        (.pop .middle rememberMiddle <|
          .branch middleNone
            (.load (setPhase .trim) <| .goto (fun _ => .scan))
            (.load (setPhase .discard) <| .goto (fun _ => .scan)))
        (.branch (fun s => s.1 == .trim)
          (.pop .right rememberRight <|
            .branch rightNone
              (.load (fun _ => initialState control) .halt)
              (.branch rightBit
                (.push .output rightBit <| .load (setPhase .restore) <|
                  .goto (fun _ => .scan))
                (.load (setPhase .trim) <| .goto (fun _ => .scan))))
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
                (.load (setPhase .reject) <| .goto (fun _ => .scan)))))))

abbrev program := FlexibleQuery.program control scan
abbrev machine := FlexibleQuery.machine control scan
abbrev cfg := FlexibleQuery.scanCfg control scan

def normalize (bits : List Bool) : List Bool :=
  (bits.reverse.dropWhile (fun b => !b)).reverse

/-- The same budgeted numeric query as HIGH: `(2^k,x,0)`. -/
def encoding (q : Nat × Nat) : List Bool :=
  NumericQueries.encoding (2 ^ q.1, q.2, 0)

theorem step_collect_false_cons (b : Bool) (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .collect (false :: left) (b :: middle) right out) =
      some (cfg (some .scan) .collect left middle (b :: right) out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
      middleNone, middleBit, FinTM2.step, TM2.step, TM2.stepAux,
      rememberLeft, rememberMiddle, initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_collect_false_nil (left right out : List Bool) :
    machine.step (cfg (some .scan) .collect (false :: left) [] right out) =
      some (cfg (some .scan) .collect left [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    middleNone, FinTM2.step, TM2.step, TM2.stepAux, rememberLeft,
    rememberMiddle, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_collect_true (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .collect (true :: left) middle right out) =
      some (cfg (some .scan) .boundary left middle right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftTrue,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_boundary_nil (middle right out : List Bool) :
    machine.step (cfg (some .scan) .boundary [] middle right out) =
      some (cfg (some .scan) .discard [] middle right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_discard_cons (b : Bool) (middle right out : List Bool) :
    machine.step (cfg (some .scan) .discard [] (b :: middle) right out) =
      some (cfg (some .scan) .discard [] middle right out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, middleNone,
      FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
      Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_discard_nil (right out : List Bool) :
    machine.step (cfg (some .scan) .discard [] [] right out) =
      some (cfg (some .scan) .trim [] [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, middleNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_trim_false (right out : List Bool) :
    machine.step (cfg (some .scan) .trim [] [] (false :: right) out) =
      some (cfg (some .scan) .trim [] [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_trim_true (right out : List Bool) :
    machine.step (cfg (some .scan) .trim [] [] (true :: right) out) =
      some (cfg (some .scan) .restore [] [] right (true :: out)) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_trim_nil (out : List Bool) :
    machine.step (cfg (some .scan) .trim [] [] [] out) =
      some (cfg none .collect [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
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
      some (cfg none .collect [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.LowTransducer
