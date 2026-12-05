module

public import Extensions.UniformTC0.Model.RandomAccess.CompilerInitialization
public import Extensions.UniformTC0.Model.RandomAccess.DirectConnection
public import Extensions.UniformTC0.Routes.Machines.LinearClosure

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Machines.Embedding

noncomputable def ofBoolMachine (A : BoolMachine) : FiniteAlphabetTM2 where
  tm := A.finTM2
  inputAlphabet := alphabetEquiv A A.k₀
  outputAlphabet := alphabetEquiv A A.k₁

namespace ofBoolMachine

variable (A : BoolMachine)

noncomputable local instance bridgeKFintype : Fintype A.K := A.kFin
noncomputable local instance bridgeKDecidableEq : DecidableEq A.K := A.kDecidableEq

@[simp] theorem inputStores_eq (word : List Bool) :
    (ofBoolMachine A).inputStores word = (initList A.finTM2 word).stk := by
  have hm : word.map (ofBoolMachine A).inputAlphabet.symm = word := by
    change word.map (fun b : Bool => b) = word
    simp
  unfold FiniteAlphabetTM2.inputStores
  rw [hm]
  rfl

@[simp] theorem represented_init (word : List Bool) :
    (ofBoolMachine A).representedCfg word
      (FiniteAlphabetTM2.inputSplit word [])
      ((ofBoolMachine A).bitTape word.length []) Standard.Tape.blank
      (fun _ => 0) (initList A.finTM2 word) =
    (ofBoolMachine A).simConfig word
      (FiniteAlphabetTM2.inputSplit word [])
      ((ofBoolMachine A).bitTape word.length []) Standard.Tape.blank
      (fun _ => 0) A.initialState ((ofBoolMachine A).root A.main)
      ((ofBoolMachine A).inputStores word) := by
  rw [inputStores_eq]
  unfold FiniteAlphabetTM2.representedCfg
  simp only [initList]

@[simp] theorem represented_halt (word : List Bool) (answer : Bool)
    (scratch address : Standard.Tape (ofBoolMachine A).Symbol)
    (free : A.K → Nat) :
    (ofBoolMachine A).representedCfg word (FiniteAlphabetTM2.inputSplit word [])
      scratch address free (haltList A.finTM2 [answer]) =
    (ofBoolMachine A).answeredConfig word (FiniteAlphabetTM2.inputSplit word [])
      scratch address free answer (haltList A.finTM2 [answer]).stk := by
  simp [FiniteAlphabetTM2.representedCfg, haltList, ofBoolMachine,
    alphabetEquiv, FiniteAlphabetTM2.answeredConfig]
  change some (FiniteAlphabetTM2.Control.answered answer) =
    some (FiniteAlphabetTM2.Control.answered answer)
  rfl

/-- A canonical Boolean TM2 run is compiled into a genuine ordinary local
multitape execution.  Initialization and every statement primitive are charged
explicitly; no source transition is treated as one standard transition. -/
noncomputable def runCompiled (word : List Bool) (answer : Bool) (bound : Nat)
    (h : EvalsToInTime A.finTM2.step (initList A.finTM2 word)
      (some (haltList A.finTM2 [answer])) bound) :
    DecidesInTime (ofBoolMachine A).compile word answer
      (((ofBoolMachine A).macroCost + 4) * (bound + word.length + 1)) := by
  let S := ofBoolMachine A
  have hi := S.initializationRun word
  have hi' : EvalsToInTime (S.compile.step word) (S.compile.init word)
      (some (S.representedCfg word (FiniteAlphabetTM2.inputSplit word [])
        (S.bitTape word.length []) Standard.Tape.blank (fun _ => 0)
        (initList A.finTM2 word))) (4 * word.length + 3) := by
    rw [represented_init A word]
    exact hi
  obtain ⟨free', hr⟩ := S.runSteps word (FiniteAlphabetTM2.inputSplit word [])
    (S.bitTape word.length []) Standard.Tape.blank h.steps
    (initList A.finTM2 word) (haltList A.finTM2 [answer]) (fun _ => 0)
    h.evals_in_steps
  have hr' := FiniteAlphabetTM2.EvalsToInTime.mono hr (Nat.mul_le_mul_right S.macroCost h.steps_le_m)
  have hall := EvalsToInTime.trans (S.compile.step word) (4 * word.length + 3)
    (bound * S.macroCost) _ _ _ hi' hr'
  let target := S.answeredConfig word (FiniteAlphabetTM2.inputSplit word [])
    (S.bitTape word.length []) Standard.Tape.blank free' answer
    (haltList A.finTM2 [answer]).stk
  have htarget : S.representedCfg word (FiniteAlphabetTM2.inputSplit word [])
      (S.bitTape word.length []) Standard.Tape.blank free'
      (haltList A.finTM2 [answer]) = target := by
    simpa [S, target] using represented_halt A word answer
      (S.bitTape word.length []) Standard.Tape.blank free'
  refine ⟨target, ⟨?run⟩, ?_⟩
  · have hall' : EvalsToInTime (S.compile.step word) (S.compile.init word)
        (some target) (bound * S.macroCost + (4 * word.length + 3)) := by
      simpa [htarget] using hall
    apply FiniteAlphabetTM2.EvalsToInTime.mono hall'
    dsimp [S]
    nlinarith
  · exact S.result_answeredConfig word (FiniteAlphabetTM2.inputSplit word [])
      (S.bitTape word.length []) Standard.Tape.blank free' answer
      (haltList A.finTM2 [answer]).stk

end ofBoolMachine

/-- Universal low-level realization for every concrete Boolean linear witness
on canonical local-query encodings. -/
noncomputable def BoolLinearWitness.standardRealization
    {function : LocalQuery → Bool}
    (W : BoolLinearWitness LocalQuery.encode function) :
    StandardRealization function W.computableInTime where
  machine := (ofBoolMachine W.program).compile
  slowdown := (ofBoolMachine W.program).macroCost + 4
  slowdown_pos := by omega
  run q := by
    have h := ofBoolMachine.runCompiled W.program q.encode (function q)
      (W.coefficient * (q.encode.length + 1)) (W.run q)
    simpa [BoolLinearWitness.computableInTime, Nat.add_assoc] using h

/-- Every actual Boolean linear-query machine therefore yields the standard
random-access DLOGTIME direct-connection certificate on polynomially bounded
labels. -/
theorem BoolLinearWitness.standardDLogTime
    {function : LocalQuery → Bool}
    (W : BoolLinearWitness LocalQuery.encode function) (c k : Nat) :
    DLogTimeDirectConnection function c k := by
  exact standardRealization_to_dlogtime function W.computableInTime
    W.coefficient W.coefficient_pos (fun _ => le_rfl) c k (BoolLinearWitness.standardRealization W)

end RV.Extensions.UniformTC0.Model.RandomAccess
