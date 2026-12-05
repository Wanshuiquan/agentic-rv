module

public import Extensions.UniformTC0.Routes.Machines.FlexibleQueryComplete
public import Extensions.UniformTC0.Routes.Machines.WordLinearWitness
public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.BoundedPowerTwo

open TripleScanner FlexibleQuery

inductive Phase where
  | start | borrow | inspectHigh | restore | reject
deriving DecidableEq

instance : Fintype Phase :=
  Fintype.ofList [.start, .borrow, .inspectHigh, .restore, .reject]
    (by intro p; cases p <;> simp)

abbrev control : Automaton where
  Q := Phase
  initial := .start
  transition p _ _ _ := p
  accept _ := false

abbrev State := TripleScanner.State control

def setPhase (p : Phase) (_ : State) : State := (p, none, none, none)
def middleNone (s : State) : Bool := s.2.2.1.isNone
def middleBit (s : State) : Bool := s.2.2.1.getD false
def rightNone (s : State) : Bool := s.2.2.2.isNone
def rightBit (s : State) : Bool := s.2.2.2.getD false

/-- Binary countdown. The right stack contains the changed low-order prefix.
Only the trailing-zero prefix is restored after each decrement, so the total
number of stack moves is amortized linear in the numeric exponent. -/
def scan : FlexibleQuery.Scan control :=
  .branch (fun s => s.1 == .start)
    (.push .output (fun _ => true) <| .load (setPhase .borrow) <|
      .goto (fun _ => .scan))
    (.branch (fun s => s.1 == .borrow)
      (.pop .middle rememberMiddle <|
        .branch middleNone
          (.load (setPhase .reject) <| .goto (fun _ => .scan))
          (.branch middleBit
            (.load (setPhase .inspectHigh) <| .goto (fun _ => .scan))
            (.push .right (fun _ => true) <| .load (setPhase .borrow) <|
              .goto (fun _ => .scan))))
      (.branch (fun s => s.1 == .inspectHigh)
        (.pop .middle rememberMiddle <|
          .branch middleNone
            (.load (setPhase .restore) <| .goto (fun _ => .scan))
            (.push .middle middleBit <| .push .middle (fun _ => false) <|
              .load (setPhase .restore) <| .goto (fun _ => .scan)))
        (.branch (fun s => s.1 == .restore)
          (.pop .right rememberRight <|
            .branch rightNone
              (.push .output (fun _ => false) <| .load (setPhase .borrow) <|
                .goto (fun _ => .scan))
              (.push .middle rightBit <| .load (setPhase .restore) <|
                .goto (fun _ => .scan)))
          (.pop .left rememberLeft <| .pop .middle rememberMiddle <|
            .pop .right rememberRight <|
            .branch empty
              (.load (fun _ => initialState control) .halt)
              (.load (setPhase .reject) <| .goto (fun _ => .scan))))))

abbrev program := FlexibleQuery.program control scan
abbrev machine := FlexibleQuery.machine control scan
abbrev cfg := FlexibleQuery.scanCfg control scan

/-- The budget is retained in the actual input word. Correct applications prove
the exponent is at most a fixed multiple of its encoded length. -/
def encoding (q : Nat × Nat) : List Bool :=
  NumericQueries.encoding (q.1, q.2, 0)

end RV.Extensions.UniformTC0.Routes.Machines.BoundedPowerTwo
