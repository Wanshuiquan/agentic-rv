module

public import Extensions.UniformTC0.Routes.Machines.PrefixGuardRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.PrefixGuard

/-- Compile one tagged case of a serialized query language. `select` specifies
which queries belong to this case; the machine itself uses only the fixed
header and the concrete supplied program. Negative cases are actually drained.
The two encoding identities prevent an opaque semantic selector from serving
as a runtime oracle. -/
def guardedWitness {X Y : Type} {encoding : Y → List Bool} {answer : Y → Bool}
    (W : BoolLinearWitness encoding answer) (header : List Bool)
    (wholeEncoding : X → List Bool) (select : X → Option Y)
    (hmatch : ∀ x y, select x = some y → wholeEncoding x = header ++ encoding y)
    (hmiss : ∀ x, select x = none → headerMatches header (wholeEncoding x) = false) :
    BoolLinearWitness wholeEncoding (fun x => ((select x).map answer).getD false) where
  program := program W.program header
  coefficient := W.coefficient + 2
  coefficient_pos := by omega
  run x := by
    cases hs : select x with
    | none =>
        have h := runMismatch W.program header (wholeEncoding x) (hmiss x hs)
        have hbound : (wholeEncoding x).length+2 ≤
            (W.coefficient+2)*((wholeEncoding x).length+1) := by nlinarith
        simpa only [hs, Option.map_none, Option.getD_none] using
          (show EvalsToInTime (machine W.program header).step
            (initList (machine W.program header) (wholeEncoding x))
            (some (haltList (machine W.program header) [false]))
            ((W.coefficient+2)*((wholeEncoding x).length+1)) from
            { h with steps_le_m := h.steps_le_m.trans hbound })
    | some y =>
        have he := hmatch x y hs
        have h := runMatch W.program header (encoding y) (answer y)
          (W.coefficient*((encoding y).length+1)) (W.run y)
        have hbound : W.coefficient*((encoding y).length+1)+1 ≤
            (W.coefficient+2)*((wholeEncoding x).length+1) := by
          rw [he, List.length_append]
          nlinarith
        simpa only [hs, Option.map_some, Option.getD_some, he] using
          (show EvalsToInTime (machine W.program header).step
            (initList (machine W.program header) (header ++ encoding y))
            (some (haltList (machine W.program header) [answer y]))
            ((W.coefficient+2)*((wholeEncoding x).length+1)) from
            { h with steps_le_m := h.steps_le_m.trans hbound })

end RV.Extensions.UniformTC0.Routes.Machines.PrefixGuard
