module

public import Extensions.UniformTC0.Routes.Machines.TripleQueryScan
public import Extensions.UniformTC0.Routes.Machines.LinearClosure

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.TripleQuery

open TripleScanner

def encode (words : List Bool × List Bool × List Bool) : List Bool :=
  encodeField words.1 ++ encodeField words.2.1 ++ encodeField words.2.2

theorem encode_length (words : List Bool × List Bool × List Bool) :
    (encode words).length = 2*(words.1.length + words.2.1.length + words.2.2.length)+3 := by
  simp [encode, encodeField]
  omega

def parse (A : Automaton) (left middle right : List Bool) :
    EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 0)) A.initial (encode (left,middle,right)) [] [] (fun _ => []) [])
      (some (scanCfg A (some .scan) A.initial left middle right []))
      (3*(left.length+middle.length+right.length)+9) := by
  let f₀ : Fin 3 → List Bool := fun _ => []
  let f₁ := Function.update f₀ 0 left
  let f₂ := Function.update f₁ 1 middle
  let f₃ := Function.update f₂ 2 right
  have h₁ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 0)) A.initial (encode (left,middle,right)) [] [] f₀ [])
      (some (cfg A (some (.unary 1)) A.initial
        (encodeField middle ++ encodeField right) [] [] f₁ [])) (3*left.length+3) := by
    simpa [encode, List.append_assoc, afterField, f₀, f₁] using
      readField A 0 left (encodeField middle ++ encodeField right) f₀ []
  have h₂ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 1)) A.initial (encodeField middle ++ encodeField right) [] [] f₁ [])
      (some (cfg A (some (.unary 2)) A.initial (encodeField right) [] [] f₂ []))
      (3*middle.length+3) := by
    simpa [afterField, f₀, f₁, f₂, Function.update] using
      readField A 1 middle (encodeField right) f₁ []
  have h₃ : EvalsToInTime (TripleQuery.machine A).step
      (cfg A (some (.unary 2)) A.initial (encodeField right) [] [] f₂ [])
      (some (cfg A (some .scan) A.initial [] [] [] f₃ [])) (3*right.length+3) := by
    simpa [afterField, f₀, f₁, f₂, f₃, Function.update] using
      readField A 2 right [] f₂ []
  have h₁₂ := EvalsToInTime.trans (TripleQuery.machine A).step
    (3*left.length+3) (3*middle.length+3) _ _ _ h₁ h₂
  have h := EvalsToInTime.trans (TripleQuery.machine A).step
    ((3*middle.length+3)+(3*left.length+3)) (3*right.length+3) _ _ _ h₁₂ h₃
  have hf : f₃ = ![left,middle,right] := by
    funext p; fin_cases p <;> simp [f₃, f₂, f₁, f₀, Function.update]
  have hb : (3*right.length+3)+((3*middle.length+3)+(3*left.length+3)) =
      3*(left.length+middle.length+right.length)+9 := by omega
  rw [hf, hb] at h
  exact h

theorem init_eq (A : Automaton) (word : List Bool) :
    initList (TripleQuery.machine A) word =
      cfg A (some (.unary 0)) A.initial word [] [] (fun _ => []) [] := by
  simp [initList, cfg, TripleQuery.machine, TripleQuery.program, initialState, store]
  congr 1
  funext k
  cases k <;> rfl

theorem halt_eq (A : Automaton) (b : Bool) :
    haltList (TripleQuery.machine A) [b] = scanCfg A none A.initial [] [] [] [b] := by
  simp [haltList, scanCfg, cfg, TripleQuery.machine, TripleQuery.program, initialState, store]
  congr 1
  funext k
  cases k <;> rfl

/-- One finite machine parses all three self-delimiting fields, restores their
payload order, scans them synchronously, and returns a clean single-bit halt. -/
def run (A : Automaton) (left middle right : List Bool) :
    EvalsToInTime (TripleQuery.machine A).step
      (initList (TripleQuery.machine A) (encode (left,middle,right)))
      (some (haltList (TripleQuery.machine A)
        [A.accept (result A A.initial left middle right)]))
      (4*(left.length+middle.length+right.length)+10) := by
  rw [init_eq, halt_eq]
  have h := EvalsToInTime.trans (TripleQuery.machine A).step
    (3*(left.length+middle.length+right.length)+9)
    (left.length+middle.length+right.length+1) _ _ _
    (parse A left middle right) (scanRun A A.initial left middle right [])
  have hb : (left.length+middle.length+right.length+1)+
      (3*(left.length+middle.length+right.length)+9) =
      4*(left.length+middle.length+right.length)+10 := by omega
  rw [hb] at h
  exact h

/-- This reusable witness reads actual serialized fields, not preloaded stacks. -/
def linearWitness (A : Automaton) :
    BoolLinearWitness encode (fun words =>
      A.accept (result A A.initial words.1 words.2.1 words.2.2)) where
  program := TripleQuery.program A
  coefficient := 3
  coefficient_pos := by decide
  run words := by
    have h := run A words.1 words.2.1 words.2.2
    exact { h with
      steps_le_m := by
        apply le_trans h.steps_le_m
        rw [encode_length]
        omega }

end RV.Extensions.UniformTC0.Routes.Machines.TripleQuery
