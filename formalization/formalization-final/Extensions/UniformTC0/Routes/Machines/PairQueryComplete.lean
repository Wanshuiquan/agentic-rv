module

public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.TripleQuery

open TripleScanner

def encodePair (words : List Bool × List Bool) : List Bool :=
  encodeField words.1 ++ encodeField words.2

theorem encodePair_length (words : List Bool × List Bool) :
    (encodePair words).length = 2*(words.1.length+words.2.length)+2 := by
  simp [encodePair, encodeField]
  omega

theorem step_unary_empty (A : Automaton) (p : Fin 3)
    (fields : Fin 3 → List Bool) :
    (TripleQuery.machine A).step (cfg A (some (.unary p)) A.initial [] [] [] fields []) =
      some (cfg A (some (.payload p)) A.initial [] [] [] fields []) := by
  simp [TripleQuery.machine, TripleQuery.program, cfg, store, FinTM2.step, TM2.step,
    TM2.stepAux, rememberLeft, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

/-- The final missing payload is zero: the parser consumes no input and
performs three ordinary phase transitions. This is used only for two-field
query constructors, whose encoding has no third field. -/
def emptyField (A : Automaton) (fields : Fin 3 → List Bool) :
    EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 2)) A.initial [] [] [] fields [])
      (some (cfg A (some .scan) A.initial [] [] [] fields [])) 3 := by
  have h₁ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 2)) A.initial [] [] [] fields [])
      (some (cfg A (some (.payload 2)) A.initial [] [] [] fields [])) 1 :=
    { steps := 1, evals_in_steps := step_unary_empty A 2 fields, steps_le_m := le_rfl }
  have h₂ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.payload 2)) A.initial [] [] [] fields [])
      (some (cfg A (some (.restore 2)) A.initial [] [] [] fields [])) 1 :=
    { steps := 1, evals_in_steps := step_payload_done A 2 [] [] fields [], steps_le_m := le_rfl }
  have h₃ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.restore 2)) A.initial [] [] [] fields [])
      (some (cfg A (some .scan) A.initial [] [] [] fields [])) 1 :=
    { steps := 1, evals_in_steps := step_restore_done A 2 [] fields [], steps_le_m := le_rfl }
  exact EvalsToInTime.trans (TripleQuery.machine A).step 2 1 _ _ _
    (EvalsToInTime.trans (TripleQuery.machine A).step 1 1 _ _ _ h₁ h₂) h₃

def parsePair (A : Automaton) (left middle : List Bool) :
    EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 0)) A.initial (encodePair (left,middle)) [] [] (fun _ => []) [])
      (some (scanCfg A (some .scan) A.initial left middle [] []))
      (3*(left.length+middle.length)+9) := by
  let f₀ : Fin 3 → List Bool := fun _ => []
  let f₁ := Function.update f₀ 0 left
  let f₂ := Function.update f₁ 1 middle
  have h₁ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 0)) A.initial (encodePair (left,middle)) [] [] f₀ [])
      (some (cfg A (some (.unary 1)) A.initial (encodeField middle) [] [] f₁ []))
      (3*left.length+3) := by
    simpa [encodePair, afterField, f₀, f₁] using
      readField A 0 left (encodeField middle) f₀ []
  have h₂ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 1)) A.initial (encodeField middle) [] [] f₁ [])
      (some (cfg A (some (.unary 2)) A.initial [] [] [] f₂ []))
      (3*middle.length+3) := by
    simpa [afterField, f₀, f₁, f₂, Function.update] using readField A 1 middle [] f₁ []
  have h := EvalsToInTime.trans (TripleQuery.machine A).step
    ((3*middle.length+3)+(3*left.length+3)) 3 _ _ _
    (EvalsToInTime.trans (TripleQuery.machine A).step
      (3*left.length+3) (3*middle.length+3) _ _ _ h₁ h₂) (emptyField A f₂)
  have hf : f₂ = ![left,middle,[]] := by
    funext p; fin_cases p <;> simp [f₂, f₁, f₀, Function.update]
  have hb : 3+((3*middle.length+3)+(3*left.length+3)) =
      3*(left.length+middle.length)+9 := by omega
  rw [hf,hb] at h
  exact h

def runPair (A : Automaton) (left middle : List Bool) :
    EvalsToInTime (TripleQuery.machine A).step
      (initList (TripleQuery.machine A) (encodePair (left,middle)))
      (some (haltList (TripleQuery.machine A) [A.accept (result A A.initial left middle [])]))
      (4*(left.length+middle.length)+10) := by
  rw [init_eq,halt_eq]
  have h := EvalsToInTime.trans (TripleQuery.machine A).step
    (3*(left.length+middle.length)+9) (left.length+middle.length+([] : List Bool).length+1) _ _ _
    (parsePair A left middle) (scanRun A A.initial left middle [] [])
  have hb : (left.length+middle.length+([] : List Bool).length+1)+(3*(left.length+middle.length)+9) =
      4*(left.length+middle.length)+10 := by simp; omega
  rw [hb] at h
  exact h

def linearPairWitness (A : Automaton) :
    BoolLinearWitness encodePair (fun words => A.accept (result A A.initial words.1 words.2 [])) where
  program := TripleQuery.program A
  coefficient := 4
  coefficient_pos := by decide
  run words := by
    have h := runPair A words.1 words.2
    exact { h with
      steps_le_m := by
        apply le_trans h.steps_le_m
        rw [encodePair_length]
        omega }

end RV.Extensions.UniformTC0.Routes.Machines.TripleQuery
