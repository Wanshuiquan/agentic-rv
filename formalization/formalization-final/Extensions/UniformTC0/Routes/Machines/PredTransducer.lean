module

public import Extensions.UniformTC0.Routes.Machines.AddTransducerComplete
public import Extensions.UniformTC0.Routes.Machines.BoundedPowerTwoRun

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.PredTransducer
open TripleScanner FlexibleQuery

inductive Phase where | discardM | discardR | borrow | copy | trim | restore
deriving DecidableEq
instance : Fintype Phase :=
  Fintype.ofList [.discardM,.discardR,.borrow,.copy,.trim,.restore]
    (by intro p; cases p <;> simp)
abbrev control : Automaton where
  Q := Phase; initial := .discardM
  transition p _ _ _ := p; accept _ := false
abbrev State := TripleScanner.State control
def setPhase (p : Phase) (_ : State) : State := (p,none,none,none)
def leftNone (s : State) := s.2.1.isNone
def leftBit (s : State) := s.2.1.getD false
def middleNone (s : State) := s.2.2.1.isNone
def rightNone (s : State) := s.2.2.2.isNone
def rightBit (s : State) := s.2.2.2.getD false

def scan : FlexibleQuery.Scan control :=
  .branch (fun s => s.1 == .discardM)
    (.pop .middle rememberMiddle <| .branch middleNone
      (.load (setPhase .discardR) <| .goto (fun _ => .scan))
      (.load (setPhase .discardM) <| .goto (fun _ => .scan)))
  (.branch (fun s => s.1 == .discardR)
    (.pop .right rememberRight <| .branch rightNone
      (.load (setPhase .borrow) <| .goto (fun _ => .scan))
      (.load (setPhase .discardR) <| .goto (fun _ => .scan)))
  (.branch (fun s => s.1 == .borrow)
    (.pop .left rememberLeft <| .branch leftNone
      (.load (setPhase .trim) <| .goto (fun _ => .scan))
      (.branch leftBit
        (.push .right (fun _ => false) <| .load (setPhase .copy) <| .goto (fun _ => .scan))
        (.push .right (fun _ => true) <| .load (setPhase .borrow) <| .goto (fun _ => .scan))))
  (.branch (fun s => s.1 == .copy)
    (.pop .left rememberLeft <| .branch leftNone
      (.load (setPhase .trim) <| .goto (fun _ => .scan))
      (.push .right leftBit <| .load (setPhase .copy) <| .goto (fun _ => .scan)))
  (.branch (fun s => s.1 == .trim)
    (.pop .right rememberRight <| .branch rightNone
      (.load (fun _ => initialState control) .halt)
      (.branch rightBit
        (.push .output rightBit <| .load (setPhase .restore) <| .goto (fun _ => .scan))
        (.load (setPhase .trim) <| .goto (fun _ => .scan))))
    (.pop .right rememberRight <| .branch rightNone
      (.load (fun _ => initialState control) .halt)
      (.push .output rightBit <| .load (setPhase .restore) <| .goto (fun _ => .scan)))))))

abbrev program := FlexibleQuery.program control scan
abbrev machine := FlexibleQuery.machine control scan
abbrev cfg := FlexibleQuery.scanCfg control scan
def encoding (q : Nat × Nat × Nat) := NumericQueries.encoding q
def normalize (bits : List Bool) := (bits.reverse.dropWhile (fun b => !b)).reverse

end RV.Extensions.UniformTC0.Routes.Machines.PredTransducer
