module

public import Extensions.UniformTC0.Routes.Machines.PowerAffine

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.PowerAffine
open Embedding

def blocks (c d a b k : Nat) (s : Option Bool) (output : List Bool) :
    EvalsToInTime (machine c d a b).step
      (cfg (some true) s (List.replicate ((c+1)*k) false ++ [true]) output)
      (some (cfg none none [] (List.replicate (a*k) false ++ output)))
      (k+1) := by
  induction k generalizing s output with
  | zero =>
      exact
        { steps := 1
          evals_in_steps := step_end c d a b s output
          steps_le_m := le_rfl }
  | succ k ih =>
      have hs : EvalsToInTime (machine c d a b).step
          (cfg (some true) s (List.replicate (c+1) false ++
            (List.replicate ((c+1)*k) false ++ [true])) output)
          (some (cfg (some true) (some false)
            (List.replicate ((c+1)*k) false ++ [true])
            (List.replicate a false ++ output))) 1 :=
        { steps := 1
          evals_in_steps := step_block c d a b s _ output
          steps_le_m := le_rfl }
      have h := EvalsToInTime.trans (machine c d a b).step 1 (k+1) _ _ _ hs
        (ih (some false) (List.replicate a false ++ output))
      have hinput : List.replicate (c+1) false ++
          (List.replicate ((c+1)*k) false ++ [true]) =
          List.replicate ((c+1)*(k+1)) false ++ [true] := by
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2
        ring
      have hout : List.replicate (a*k) false ++ (List.replicate a false ++ output) =
          List.replicate (a*(k+1)) false ++ output := by
        rw [← List.append_assoc, ← List.replicate_add, Nat.mul_succ]
      rw [hinput, hout] at h
      exact h

def run (c d a b k : Nat) :
    EvalsToInTime (machine c d a b).step
      (initList (machine c d a b) (Computability.encodeNat (2^((c+1)*k+d))))
      (some (haltList (machine c d a b) (Computability.encodeNat (2^(a*k+b)))))
      (k+2) := by
  have hi (word : List Bool) : initList (machine c d a b) word =
      cfg (some false) none word [] := by
    unfold initList cfg
    congr 2
    funext q; cases q <;> rfl
  have ho (word : List Bool) : haltList (machine c d a b) word =
      cfg none none [] word := by
    unfold haltList cfg
    congr 2
  have hs : EvalsToInTime (machine c d a b).step
      (cfg (some false) none
        (List.replicate d false ++ (List.replicate ((c+1)*k) false ++ [true])) [])
      (some (cfg (some true) none (List.replicate ((c+1)*k) false ++ [true])
        (List.replicate b false ++ [true]))) 1 :=
    { steps := 1, evals_in_steps := step_start c d a b _, steps_le_m := le_rfl }
  have h := EvalsToInTime.trans (machine c d a b).step 1 (k+1) _ _ _ hs
    (blocks c d a b k none (List.replicate b false ++ [true]))
  rw [hi, ho, Model.Timed.encodeNat_pow_two, Model.Timed.encodeNat_pow_two]
  have hinput : List.replicate d false ++ (List.replicate ((c+1)*k) false ++ [true]) =
      List.replicate ((c+1)*k+d) false ++ [true] := by
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm d]
  have hout : List.replicate (a*k) false ++ (List.replicate b false ++ [true]) =
      List.replicate (a*k+b) false ++ [true] := by
    rw [← List.append_assoc, ← List.replicate_add]
  rw [hinput, hout] at h
  exact h

/-- Affine transformations of unary exponents use a fixed block transducer.
Both input and output are genuine canonical binary power-of-two words. -/
def witness (c d a b : Nat) :
    WordLinearWitness (fun k => Computability.encodeNat (2^((c+1)*k+d)))
      Computability.encodeNat (fun k => 2^(a*k+b)) where
  program := program c d a b
  coefficient := 2
  coefficient_pos := by decide
  outputCoefficient := a+b+1
  output_length k := by
    simp only [Model.Timed.encodeNat_pow_two, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil]
    have hk : k+1 ≤ (c+1)*k+d+1+1 := by nlinarith
    have hm := Nat.mul_le_mul_left (a+b+1) hk
    nlinarith
  run k := by
    have h := run c d a b k
    refine {h with steps_le_m := h.steps_le_m.trans ?_}
    simp only [Model.Timed.encodeNat_pow_two, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil]
    nlinarith

end RV.Extensions.UniformTC0.Routes.Machines.PowerAffine
