module

public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.ModuloQueries

open TripleScanner

def residueFin (modulus value : Nat) [NeZero modulus] : Fin modulus :=
  Fin.ofNat modulus value

@[simp] theorem residueFin_add (modulus x y : Nat) [NeZero modulus] :
    residueFin modulus (x+y) = residueFin modulus x + residueFin modulus y := by
  apply Fin.ext
  rw [Fin.val_add]
  simp [residueFin, Fin.ofNat, Nat.add_mod]

@[simp] theorem residueFin_mul (modulus x y : Nat) [NeZero modulus] :
    residueFin modulus (x*y) = residueFin modulus x * residueFin modulus y := by
  apply Fin.ext
  rw [Fin.val_mul]
  simp [residueFin, Fin.ofNat, Nat.mul_mod]

@[simp] theorem residueFin_zero (modulus : Nat) [NeZero modulus] :
    residueFin modulus 0 = 0 := by
  apply Fin.ext
  simp [residueFin, Fin.ofNat]

@[simp] theorem residueFin_two (modulus : Nat) [NeZero modulus] :
    residueFin modulus 2 = (2 : Fin modulus) := by
  apply Fin.ext
  simp [residueFin, Fin.ofNat]

/-- A finite two-register modulo automaton.  The first register is the current
power of two and the second is the accumulated affine residue. -/
def automaton (modulus a b c residue : Nat) [NeZero modulus] : Automaton where
  Q := Fin modulus × Fin modulus
  initial := (1, 0)
  transition q x y z :=
    (2 * q.1, q.2 + q.1 * residueFin modulus
      (a * (x.getD false).toNat + b * (y.getD false).toNat +
        c * (z.getD false).toNat))
  accept q := decide (q.2 = residueFin modulus residue)

/-- The accumulator invariant for arbitrary starting weight and residue. -/
theorem result_acc (modulus a b c residue : Nat) [NeZero modulus]
    (q : (automaton modulus a b c residue).Q) (left middle right : List Bool) :
    (result (automaton modulus a b c residue) q left middle right).2 =
      q.2 + q.1 * residueFin modulus
        (a * AdditionScanner.value left + b * AdditionScanner.value middle +
          c * AdditionScanner.value right) := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl,rfl,rfl⟩
    rw [result_empty]
    simp [AdditionScanner.value]
  · rw [result]
    simp only [h, ↓reduceDIte]
    rw [result_acc]
    rw [AdditionScanner.value_head_tail left,
      AdditionScanner.value_head_tail middle,
      AdditionScanner.value_head_tail right]
    simp only [automaton]
    simp only [Nat.mul_add, Nat.add_mul, residueFin_add, residueFin_mul,
      residueFin_two]
    simp only [mul_add, add_mul]; ac_rfl
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega

/-- The scanner accepts exactly the natural affine congruence, including
unequal field widths and zero padding. -/
theorem result_correct (modulus a b c residue : Nat) [NeZero modulus]
    (left middle right : List Bool) :
    (automaton modulus a b c residue).accept
        (result (automaton modulus a b c residue)
          (automaton modulus a b c residue).initial left middle right) = true ↔
      (a * AdditionScanner.value left + b * AdditionScanner.value middle +
        c * AdditionScanner.value right) % modulus = residue % modulus := by
  change decide
      ((result (automaton modulus a b c residue)
        (automaton modulus a b c residue).initial left middle right).2 =
          residueFin modulus residue) = true ↔ _
  rw [decide_eq_true_eq, result_acc]
  rw [Fin.ext_iff]
  simp [automaton, residueFin, Fin.ofNat]

/-- Concrete serialized three-field linear-time witness. -/
def affineCongruenceWitness (modulus a b c residue : Nat) [NeZero modulus] :
    BoolLinearWitness TripleQuery.encode (fun words => decide
      ((a * AdditionScanner.value words.1 +
          b * AdditionScanner.value words.2.1 +
          c * AdditionScanner.value words.2.2) % modulus = residue % modulus)) := by
  let A := automaton modulus a b c residue
  have hanswer (words : List Bool × List Bool × List Bool) :
      A.accept (result A A.initial words.1 words.2.1 words.2.2) =
        decide ((a * AdditionScanner.value words.1 +
          b * AdditionScanner.value words.2.1 +
          c * AdditionScanner.value words.2.2) % modulus = residue % modulus) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact result_correct modulus a b c residue _ _ _
  let W := TripleQuery.linearWitness A
  exact {
    W with
    run := fun words => by
      have h := W.run words
      simpa only [W, A, hanswer] using h }

end RV.Extensions.UniformTC0.Routes.Machines.ModuloQueries

namespace RV.Extensions.UniformTC0.Routes.Machines.ModuloQueries

open TripleScanner

/-- The actual numeric local-query encoding: three self-delimiting canonical
natural-number fields. -/
abbrev numericEncoding := NumericQueries.encoding

/-- Serialized linear-time witness for a fixed three-variable natural affine
congruence.  All modular arithmetic lives in finite control. -/
def numericAffineCongruenceWitness (modulus a b c residue : Nat)
    (hm : 0 < modulus) :
    BoolLinearWitness numericEncoding (fun q => decide
      ((a*q.1 + b*q.2.1 + c*q.2.2) % modulus = residue % modulus)) := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hm⟩
  let W := affineCongruenceWitness modulus a b c residue
  refine {
    program := W.program
    coefficient := W.coefficient
    coefficient_pos := W.coefficient_pos
    run := fun q => ?_ }
  have h := W.run
    (Computability.encodeNat q.1, Computability.encodeNat q.2.1,
      Computability.encodeNat q.2.2)
  change EvalsToInTime W.program.finTM2.step
    (initList W.program.finTM2 (numericEncoding q))
    (some (haltList W.program.finTM2
      [decide ((a*q.1 + b*q.2.1 + c*q.2.2) % modulus = residue % modulus)]))
    (W.coefficient * ((numericEncoding q).length + 1))
  simpa only [numericEncoding, NumericQueries.encoding_eq,
    NumericQueries.value_encodeNat] using h

/-- Model-level linear query consequence for fixed natural affine congruence. -/
theorem numericAffineCongruence_computableInLinearQueryTime
    (modulus a b c residue : Nat) (hm : 0 < modulus) :
    Model.ComputableInLinearQueryTime numericEncoding (fun q => decide
      ((a*q.1 + b*q.2.1 + c*q.2.2) % modulus = residue % modulus)) :=
  (numericAffineCongruenceWitness modulus a b c residue hm).computableInLinearQueryTime

end RV.Extensions.UniformTC0.Routes.Machines.ModuloQueries
