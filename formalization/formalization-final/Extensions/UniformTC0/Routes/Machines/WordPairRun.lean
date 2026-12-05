module

public import Extensions.UniformTC0.Routes.Machines.WordPairCanonical
public import Extensions.UniformTC0.Routes.Machines.WordPairComponentRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.WordPair
open Embedding

/-- The complete composition runs on ONE finite machine and ONE original input
word. It copies that word, executes both concrete programs, consumes both
canonical output words, resets the complete state, and halts canonically.
All copying and controller steps are included in the bound. -/
def run (A B : BoolMachine)
    (word : List Bool) (a b : List Bool) (boundA boundB : Nat)
    (hA : EvalsToInTime A.finTM2.step (initList A.finTM2 word)
      (some (haltList A.finTM2 a)) boundA)
    (hB : EvalsToInTime B.finTM2.step (initList B.finTM2 word)
      (some (haltList B.finTM2 b)) boundB) :
    EvalsToInTime (machine A B).step (initList (machine A B) word)
      (some (haltList (machine A B) (a ++ b)))
      ((2 * word.length + 2) + boundA + boundB + (2 * a.length + 2 * b.length + 4)) := by
  have hcopy := duplicateWord A B word
  change EvalsToInTime (machine A B).step (initList (machine A B) word)
    (some (cfg A B (some (leftLabel A.main)) (replayFrame A B) [] [] []
      (Function.update (fun _ => []) A.k₀ word)
      (Function.update (fun _ => []) B.k₀ word))) (2 * word.length + 2) at hcopy
  rw [copyToLeft A B word] at hcopy
  have hleft := runLeft A B (replayFrame A B) [] [] []
    (initList B.finTM2 word).stk hA (init_to_halt_steps_pos A.finTM2 word a boundA hA)
  rw [leftToRight A B word a] at hleft
  have hright := runRight A B (replayFrame A B) [] [] []
    (haltList A.finTM2 a).stk hB (init_to_halt_steps_pos B.finTM2 word b boundB hB)
  rw [rightToOutput A B a b] at hright
  have hout := runOutput A B (replayFrame A B) a b
  have hfirst := EvalsToInTime.trans (machine A B).step
    (2 * word.length + 2) boundA _ _ _ hcopy hleft
  have hsecond := EvalsToInTime.trans (machine A B).step
    (boundA + (2 * word.length + 2)) boundB _ _ _ hfirst hright
  have hall := EvalsToInTime.trans (machine A B).step
    (boundB + (boundA + (2 * word.length + 2))) (2 * a.length + 2 * b.length + 4) _ _ _ hsecond hout
  exact { hall with steps_le_m := by have := hall.steps_le_m; omega }

end RV.Extensions.UniformTC0.Routes.Machines.WordPair
