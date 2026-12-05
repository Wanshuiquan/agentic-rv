module

public import Extensions.UniformTC0.Model.Timed.DyadicWidth
public import Extensions.UniformTC0.Routes.Machines.WordLinearWitness
public import Extensions.UniformTC0.Routes.Machines.LocalCasesWitness

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.DFAWitness
open Model.Timed

/-- The existing one-stack DFA interpreter, exposed to machine composition. -/
abbrev program (A : BoolDFA) : Embedding.BoolMachine where
  K := Unit
  k₀ := ()
  k₁ := ()
  Λ := Unit
  main := ()
  σ := A.State × Bool
  initialState := (A.start, false)
  m := A.machine.m

def witness {X : Type} (ix : X → List Bool) (A : BoolDFA) :
    BoolLinearWitness ix (fun x => A.recognizes (ix x)) where
  program := program A
  coefficient := 1
  coefficient_pos := by omega
  run x := by
    change EvalsToInTime A.machine.step
      (initList A.machine (ix x))
      (some (haltList A.machine [A.recognizes (ix x)])) (1*((ix x).length+1))
    rw [A.initList_eq_loopCfg]
    simpa only [Nat.one_mul, BoolDFA.recognizes] using A.runsFrom A.start (ix x)

/-- Exact width-image recognition, by reading the actual binary length. -/
def normalizedWidth (σ : Vocabulary) (n : Nat) :
    BoolLinearWitness Computability.encodeNat (dyadicWidthAnswer σ n) :=
  witness Computability.encodeNat (dyadicWidthDFA (widthOffset σ n))

/-- Compose width recognition with a proved field extraction machine. -/
def normalizedWidthOf {X : Type} {ix : X → List Bool} {length : X → Nat}
    (σ : Vocabulary) (n : Nat)
    (W : WordLinearWitness ix Computability.encodeNat length) :
    BoolLinearWitness ix (fun x => dyadicWidthAnswer σ n (length x)) :=
  W.thenBool (normalizedWidth σ n)

end RV.Extensions.UniformTC0.Routes.Machines.DFAWitness
