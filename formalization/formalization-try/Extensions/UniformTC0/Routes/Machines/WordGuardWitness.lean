module

public import Extensions.UniformTC0.Routes.Machines.WordGuardRun
public import Extensions.UniformTC0.Routes.Machines.WordPairWitness

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.WordGuard

/-- The branch is selected solely by a fixed literal header. Nonmatching
inputs are fully consumed and return the empty word. -/
def guarded {X Y Z : Type} {iy : Y → List Bool} {iz : Z → List Bool} {f : Y → Z}
    (W : WordLinearWitness iy iz f) (header : List Bool)
    (ix : X → List Bool) (select : X → Option Y)
    (hmatch : ∀ x y, select x = some y → ix x = header ++ iy y)
    (hmiss : ∀ x, select x = none → headerMatches header (ix x) = false) :
    WordLinearWitness ix id (fun x => ((select x).map (fun y => iz (f y))).getD []) where
  program := program W.program header
  coefficient := W.coefficient + 2
  coefficient_pos := by omega
  outputCoefficient := W.outputCoefficient
  output_length x := by
    cases hs : select x with
    | none => simp [hs]
    | some y =>
        have he := hmatch x y hs
        have hw := W.output_length y
        simp only [hs, Option.map_some, Option.getD_some, id_eq]
        rw [he, List.length_append]
        nlinarith
  run x := by
    cases hs : select x with
    | none =>
        have h := runMismatch W.program header (ix x) (hmiss x hs)
        have hb : (ix x).length+2 ≤ (W.coefficient+2)*((ix x).length+1) := by nlinarith
        simpa only [hs, Option.map_none, Option.getD_none, id_eq] using
          (show EvalsToInTime (machine W.program header).step
            (initList (machine W.program header) (ix x))
            (some (haltList (machine W.program header) []))
            ((W.coefficient+2)*((ix x).length+1)) from
            {h with steps_le_m := h.steps_le_m.trans hb})
    | some y =>
        have he := hmatch x y hs
        have h := runMatch W.program header (iy y) (iz (f y))
          (W.coefficient*((iy y).length+1)) (W.run y)
        have hb : W.coefficient*((iy y).length+1)+1 ≤
            (W.coefficient+2)*((ix x).length+1) := by
          rw [he, List.length_append]; nlinarith
        simpa only [hs, Option.map_some, Option.getD_some, id_eq, he] using
          (show EvalsToInTime (machine W.program header).step
            (initList (machine W.program header) (header ++ iy y))
            (some (haltList (machine W.program header) (iz (f y))))
            ((W.coefficient+2)*((ix x).length+1)) from
            {h with steps_le_m := h.steps_le_m.trans hb})

/-- Conditional word computation, with a real Boolean header preceding the
common input encoding. Both branches have clean semantics; one returns empty. -/
def choose {X Y : Type} {ix : X → List Bool} {iy : Y → List Bool}
    {f g : X → Y} (A : WordLinearWitness ix iy f) (B : WordLinearWitness ix iy g) :
    WordLinearWitness (fun bx : Bool × X => bx.1 :: ix bx.2) iy
      (fun bx => if bx.1 then f bx.2 else g bx.2) := by
  let ea : Bool × X → List Bool := fun bx => bx.1 :: ix bx.2
  let sa : Bool × X → Option X := fun bx => if bx.1 then some bx.2 else none
  let sb : Bool × X → Option X := fun bx => if bx.1 then none else some bx.2
  let wa := guarded A [true] ea sa
    (by intro bx y h; rcases bx with ⟨b,x⟩; cases b <;> simp_all [sa,ea])
    (by intro bx h; rcases bx with ⟨b,x⟩; cases b <;> simp_all [sa,ea,headerMatches])
  let wb := guarded B [false] ea sb
    (by intro bx y h; rcases bx with ⟨b,x⟩; cases b <;> simp_all [sb,ea])
    (by intro bx h; rcases bx with ⟨b,x⟩; cases b <;> simp_all [sb,ea,headerMatches])
  let w := wa.fork wb
  have he (bx : Bool × X) :
      ((sa bx).map (fun x => iy (f x))).getD [] ++
        ((sb bx).map (fun x => iy (g x))).getD [] =
        iy (if bx.1 then f bx.2 else g bx.2) := by
    rcases bx with ⟨b,x⟩; cases b <;> simp [sa,sb]
  exact
    { program := w.program
      coefficient := w.coefficient
      coefficient_pos := w.coefficient_pos
      outputCoefficient := w.outputCoefficient
      output_length := fun bx => by simpa only [id_eq, he, ea] using w.output_length bx
      run := fun bx => by simpa only [id_eq, he, ea] using w.run bx }

end RV.Extensions.UniformTC0.Routes.Machines.WordGuard
