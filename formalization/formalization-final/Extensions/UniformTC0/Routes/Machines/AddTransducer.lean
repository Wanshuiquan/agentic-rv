module

public import Extensions.UniformTC0.Routes.Machines.FlexibleQueryComplete
public import Extensions.UniformTC0.Model.QuerySize
public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.AddTransducer

open TripleScanner FlexibleQuery

inductive Phase where
  | discard | add0 | add1 | trim | restore
deriving DecidableEq

instance : Fintype Phase :=
  Fintype.ofList [.discard, .add0, .add1, .trim, .restore]
    (by intro p; cases p <;> simp)

abbrev control : Automaton where
  Q := Phase
  initial := .discard
  transition p _ _ _ := p
  accept _ := false

abbrev State := TripleScanner.State control

def setPhase (p : Phase) (_ : State) : State := (p, none, none, none)
def leftNone (s : State) : Bool := s.2.1.isNone
def leftBit (s : State) : Bool := s.2.1.getD false
def middleNone (s : State) : Bool := s.2.2.1.isNone
def middleBit (s : State) : Bool := s.2.2.1.getD false
def rightNone (s : State) : Bool := s.2.2.2.isNone
def rightBit (s : State) : Bool := s.2.2.2.getD false
def carry (s : State) : Bool := s.1 == .add1
def done (s : State) : Bool := leftNone s && middleNone s
def sumBit (s : State) : Bool := (leftBit s != middleBit s) != carry s
def nextCarry (s : State) : Bool :=
  (leftBit s && middleBit s) || (leftBit s && carry s) || (middleBit s && carry s)
def nextAdd (s : State) : State := setPhase (if nextCarry s then .add1 else .add0) s

/-- Binary ripple-carry addition.  Inputs and output are LSB first.  Partial
sums are pushed on the third stack, hence are highest-bit first; `trim` drops
high zeroes and `restore` reverses the canonical word into the output. -/
def scan : FlexibleQuery.Scan control :=
  .branch (fun s => s.1 == .discard)
    (.pop .right rememberRight <|
      .branch rightNone
        (.load (setPhase .add0) <| .goto (fun _ => .scan))
        (.load (setPhase .discard) <| .goto (fun _ => .scan)))
    (.branch (fun s => (s.1 == .add0) || (s.1 == .add1))
      (.pop .left rememberLeft <| .pop .middle rememberMiddle <|
        .branch done
          (.branch carry
            (.push .right (fun _ => true) <| .load (setPhase .trim) <| .goto (fun _ => .scan))
            (.load (setPhase .trim) <| .goto (fun _ => .scan)))
          (.push .right sumBit <| .load nextAdd <| .goto (fun _ => .scan)))
      (.branch (fun s => s.1 == .trim)
        (.pop .right rememberRight <|
          .branch rightNone
            (.load (fun _ => initialState control) .halt)
            (.branch rightBit
              (.push .output rightBit <| .load (setPhase .restore) <| .goto (fun _ => .scan))
              (.load (setPhase .trim) <| .goto (fun _ => .scan))))
        (.pop .right rememberRight <|
          .branch rightNone
            (.load (fun _ => initialState control) .halt)
            (.push .output rightBit <| .load (setPhase .restore) <| .goto (fun _ => .scan)))))

abbrev program := FlexibleQuery.program control scan
abbrev machine := FlexibleQuery.machine control scan
abbrev cfg := FlexibleQuery.scanCfg control scan

def normalize (bits : List Bool) : List Bool :=
  (bits.reverse.dropWhile (fun b => !b)).reverse

def encoding (q : Nat × Nat × Nat) : List Bool := NumericQueries.encoding q

theorem step_discard_cons (b : Bool) (right : List Bool) (left middle out : List Bool) :
    machine.step (cfg (some .scan) .discard left middle (b :: right) out) =
      some (cfg (some .scan) .discard left middle right out) := by
  cases b <;> simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update] <;> (congr 2; funext k; cases k <;> rfl)

theorem step_discard_nil (left middle out : List Bool) :
    machine.step (cfg (some .scan) .discard left middle [] out) =
      some (cfg (some .scan) .add0 left middle [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_add_cons_cons (p : Phase) (hp : p = .add0 ∨ p = .add1)
    (a b : Bool) (left middle scratch out : List Bool) :
    machine.step (cfg (some .scan) p (a :: left) (b :: middle) scratch out) =
      some (cfg (some .scan)
        (if ((a && b) || (a && (p == .add1)) || (b && (p == .add1))) then .add1 else .add0)
        left middle (((a != b) != (p == .add1)) :: scratch) out) := by
  rcases hp with rfl | rfl <;> cases a <;> cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
      middleNone, middleBit, carry, done, sumBit, nextCarry, nextAdd,
      FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_add_cons_nil (p : Phase) (hp : p = .add0 ∨ p = .add1)
    (a : Bool) (left scratch out : List Bool) :
    machine.step (cfg (some .scan) p (a :: left) [] scratch out) =
      some (cfg (some .scan) (if a && (p == .add1) then .add1 else .add0)
        left [] ((a != (p == .add1)) :: scratch) out) := by
  rcases hp with rfl | rfl <;> cases a <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
      middleNone, middleBit, carry, done, sumBit, nextCarry, nextAdd,
      FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_add_nil_cons (p : Phase) (hp : p = .add0 ∨ p = .add1)
    (b : Bool) (middle scratch out : List Bool) :
    machine.step (cfg (some .scan) p [] (b :: middle) scratch out) =
      some (cfg (some .scan) (if b && (p == .add1) then .add1 else .add0)
        [] middle ((b != (p == .add1)) :: scratch) out) := by
  rcases hp with rfl | rfl <;> cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
      middleNone, middleBit, carry, done, sumBit, nextCarry, nextAdd,
      FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_add0_nil_nil (scratch out : List Bool) :
    machine.step (cfg (some .scan) .add0 [] [] scratch out) =
      some (cfg (some .scan) .trim [] [] scratch out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
    middleNone, middleBit, carry, done, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, rememberMiddle, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_add1_nil_nil (scratch out : List Bool) :
    machine.step (cfg (some .scan) .add1 [] [] scratch out) =
      some (cfg (some .scan) .trim [] [] (true :: scratch) out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
    middleNone, middleBit, carry, done, FinTM2.step, TM2.step, TM2.stepAux,
    rememberLeft, rememberMiddle, initialState, Function.update]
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
      some (cfg none .discard [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_cons (b : Bool) (right out : List Bool) :
    machine.step (cfg (some .scan) .restore [] [] (b :: right) out) =
      some (cfg (some .scan) .restore [] [] right (b :: out)) := by
  cases b <;> simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update] <;> (congr 2; funext k; cases k <;> rfl)

theorem step_restore_nil (out : List Bool) :
    machine.step (cfg (some .scan) .restore [] [] [] out) =
      some (cfg none .discard [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.AddTransducer
