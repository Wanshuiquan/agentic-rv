module

public import Extensions.UniformTC0.Routes.Machines.NumericQueries
public import Extensions.UniformTC0.Model.Timed.DyadicWidth

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop

/-- Recover the exponent from an arbitrary one-hot little-endian word. -/
def exponent? : List Bool → Option Nat
  | [] => none
  | true :: rest => if rest = [] then some 0 else none
  | false :: rest => (exponent? rest).map Nat.succ

/-- Mathematical total answer of the explicit high-slice continuation. -/
def answer (words : List Bool × List Bool × List Bool) : Bool :=
  match exponent? words.1 with
  | none => false
  | some k => decide
      (AdditionScanner.value words.2.1 / (2 ^ k) = AdditionScanner.value words.2.2)

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
