module

public import Extensions.UniformTC0.Routes.Machines.FlexibleQueryRun

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery
open TripleScanner
abbrev encode := TripleQuery.encode
abbrev scanCfg (A : Automaton) (scan : Scan A) (l : Option Label) (q : A.Q)
    (left middle right output : List Bool) :=
  cfg A scan l q [] [] [] ![left,middle,right] output

def parse (A : Automaton) (scan : Scan A) (left middle right : List Bool) :
    EvalsToInTime (FlexibleQuery.machine A scan).step
      (cfg A scan (some (.unary 0)) A.initial (encode (left,middle,right)) [] [] (fun _ => []) [])
      (some (scanCfg A scan (some .scan) A.initial left middle right []))
      (3*(left.length+middle.length+right.length)+9) := by
  let f₀ : Fin 3 → List Bool := fun _ => []
  let f₁ := Function.update f₀ 0 left
  let f₂ := Function.update f₁ 1 middle
  let f₃ := Function.update f₂ 2 right
  have h₁ : EvalsToInTime (FlexibleQuery.machine A scan).step
      (cfg A scan (some (.unary 0)) A.initial (encode (left,middle,right)) [] [] f₀ [])
      (some (cfg A scan (some (.unary 1)) A.initial
        (encodeField middle ++ encodeField right) [] [] f₁ [])) (3*left.length+3) := by
    simpa [encode, TripleQuery.encode, encodeField, TripleQuery.encodeField, List.append_assoc, afterField, TripleQuery.afterField, f₀, f₁] using
      readField A scan 0 left (encodeField middle ++ encodeField right) f₀ []
  have h₂ : EvalsToInTime (FlexibleQuery.machine A scan).step
      (cfg A scan (some (.unary 1)) A.initial (encodeField middle ++ encodeField right) [] [] f₁ [])
      (some (cfg A scan (some (.unary 2)) A.initial (encodeField right) [] [] f₂ []))
      (3*middle.length+3) := by
    simpa [afterField, TripleQuery.afterField, f₀, f₁, f₂, Function.update] using
      readField A scan 1 middle (encodeField right) f₁ []
  have h₃ : EvalsToInTime (FlexibleQuery.machine A scan).step
      (cfg A scan (some (.unary 2)) A.initial (encodeField right) [] [] f₂ [])
      (some (cfg A scan (some .scan) A.initial [] [] [] f₃ [])) (3*right.length+3) := by
    simpa [afterField, TripleQuery.afterField, f₀, f₁, f₂, f₃, Function.update] using
      readField A scan 2 right [] f₂ []
  have h₁₂ := EvalsToInTime.trans (FlexibleQuery.machine A scan).step
    (3*left.length+3) (3*middle.length+3) _ _ _ h₁ h₂
  have h := EvalsToInTime.trans (FlexibleQuery.machine A scan).step
    ((3*middle.length+3)+(3*left.length+3)) (3*right.length+3) _ _ _ h₁₂ h₃
  have hf : f₃ = ![left,middle,right] := by
    funext p; fin_cases p <;> simp [f₃, f₂, f₁, f₀, Function.update]
  have hb : (3*right.length+3)+((3*middle.length+3)+(3*left.length+3)) =
      3*(left.length+middle.length+right.length)+9 := by omega
  rw [hf, hb] at h
  exact h

theorem init_eq (A : Automaton) (scan : Scan A) (word : List Bool) :
    initList (FlexibleQuery.machine A scan) word =
      cfg A scan (some (.unary 0)) A.initial word [] [] (fun _ => []) [] := by
  simp [initList, cfg, machine, FlexibleQuery.program, initialState, store]
  congr 1
  funext k
  cases k <;> rfl

theorem halt_eq (A : Automaton) (scan : Scan A) (b : Bool) :
    haltList (FlexibleQuery.machine A scan) [b] = scanCfg A scan none A.initial [] [] [] [b] := by
  simp [haltList, scanCfg, cfg, machine, FlexibleQuery.program, initialState, store]
  congr 1
  funext k
  cases k <;> rfl

/-- A real finite scanner continuation with a linear bound yields a real
machine on the serialized three-field query. The continuation is executable
syntax; its correctness and running time are explicit obligations. -/
def linearWitness (A : Automaton) (scan : Scan A)
    (answer : List Bool × List Bool × List Bool → Bool)
    (c : ℕ)
    (scanRun : ∀ left middle right,
      EvalsToInTime (machine A scan).step
        (scanCfg A scan (some .scan) A.initial left middle right [])
        (some (scanCfg A scan none A.initial [] [] [] [answer (left,middle,right)]))
        (c * (left.length + middle.length + right.length + 1))) :
    BoolLinearWitness encode answer where
  program := program A scan
  coefficient := c + 3
  coefficient_pos := by omega
  run words := by
    rw [init_eq, halt_eq]
    have h := EvalsToInTime.trans (machine A scan).step
      (3*(words.1.length + words.2.1.length + words.2.2.length)+9)
      (c*(words.1.length + words.2.1.length + words.2.2.length+1)) _ _ _
      (parse A scan words.1 words.2.1 words.2.2)
      (scanRun words.1 words.2.1 words.2.2)
    refine { h with steps_le_m := le_trans h.steps_le_m ?_ }
    change _ ≤ (c+3) * ((TripleQuery.encode words).length+1)
    rw [TripleQuery.encode_length]
    nlinarith

end RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery
