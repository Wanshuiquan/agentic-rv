module

public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.BoundaryBarrier

@[expose] public section

/-!
# TC0 closure under static symbolic projections

Each output bit of a symbolic template is a constant or an arbitrary unary
Boolean function of one source bit.  Substituting those depth-one formulas into
an existing threshold formula adds at most one level and doubles its size.

The results below are conditional only on the supplied `InNonuniformTC0`
hypothesis.  They do not assert that any particular parsing or validity
language has such a circuit family.
-/

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Transfer

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

/-- Nonuniform TC0 is closed under fixed symbolic bit projections.  The
constants are chosen before the source width, template, and target predicate. -/
theorem circuit_family_of_symbolic_projection
    (L : List Bool → Prop) (hL : InNonuniformTC0 L) :
    ∃ d k c : Nat, 0 < c ∧
      ∀ (n : Nat) (template : List (SymbolicBit (Fin n)))
        (P : (Fin n → Bool) → Prop),
        (∀ valuation,
          L (template.map (SymbolicBit.eval valuation)) ↔ P valuation) →
        ∃ C : ThresholdCircuit n,
          C.depth ≤ d + 1 ∧
          C.size ≤ 2 * c * (template.length + 1) ^ k ∧
          ∀ valuation, C.eval valuation = true ↔ P valuation := by
  rcases hL with ⟨d, k, c, hc, hfamily⟩
  refine ⟨d, k, c, hc, ?_⟩
  intro n template P hcorrect
  rcases hfamily template.length with ⟨C, hdepth, hsize, hsem⟩
  refine ⟨substituteTemplate template C, ?_, ?_, ?_⟩
  · calc
      (substituteTemplate template C).depth ≤ C.depth + 1 := by
        apply depth_subst_le
        intro i
        exact SymbolicBit.depth_circuit_le_one (template.get i)
      _ ≤ d + 1 := Nat.add_le_add_right hdepth 1
  · calc
      (substituteTemplate template C).size ≤ C.size * 2 := by
        apply size_subst_le
        · omega
        · intro i
          exact SymbolicBit.size_circuit_le_two (template.get i)
      _ ≤ (c * (template.length + 1) ^ k) * 2 :=
        Nat.mul_le_mul_right 2 hsize
      _ = 2 * c * (template.length + 1) ^ k := by ring
  · intro valuation
    rw [eval_substituteTemplate, hsem, ofFn_eval_get_eq_map]
    exact hcorrect valuation

/-- Polynomial-length families of symbolic projections inherit one global
constant-depth polynomial-size family. -/
theorem polynomial_circuit_family_of_symbolic_projection
    (L : List Bool → Prop) (hL : InNonuniformTC0 L)
    (A b : Nat)
    (template : ∀ n : Nat, List (SymbolicBit (Fin n)))
    (P : ∀ n : Nat, (Fin n → Bool) → Prop)
    (hlength : ∀ n, (template n).length ≤ A * (n + 1) ^ b)
    (hcorrect : ∀ n valuation,
      L ((template n).map (SymbolicBit.eval valuation)) ↔ P n valuation) :
    ∃ d k c : Nat, 0 < c ∧ ∀ n : Nat, ∃ C : ThresholdCircuit n,
      C.depth ≤ d + 1 ∧
      C.size ≤ 2 * c * (A + 1) ^ k * (n + 1) ^ (b * k) ∧
      ∀ valuation, C.eval valuation = true ↔ P n valuation := by
  rcases circuit_family_of_symbolic_projection L hL with
    ⟨d, k, c, hc, hfamily⟩
  refine ⟨d, k, c, hc, ?_⟩
  intro n
  rcases hfamily n (template n) (P n) (hcorrect n) with
    ⟨C, hdepth, hsize, hsem⟩
  refine ⟨C, hdepth, hsize.trans ?_, hsem⟩
  have hpowPos : 1 ≤ (n + 1) ^ b := Nat.one_le_pow' b n
  have hbase : (template n).length + 1 ≤ (A + 1) * (n + 1) ^ b := by
    calc
      (template n).length + 1 ≤ A * (n + 1) ^ b + 1 :=
        Nat.add_le_add_right (hlength n) 1
      _ ≤ (A + 1) * (n + 1) ^ b := by
        calc
          A * (n + 1) ^ b + 1 ≤ A * (n + 1) ^ b + (n + 1) ^ b :=
            Nat.add_le_add_left hpowPos _
          _ = (A + 1) * (n + 1) ^ b := by ring
  calc
    2 * c * ((template n).length + 1) ^ k ≤
        2 * c * ((A + 1) * (n + 1) ^ b) ^ k := by
      exact Nat.mul_le_mul_left (2 * c) (Nat.pow_le_pow_left hbase k)
    _ = 2 * c * (A + 1) ^ k * (n + 1) ^ (b * k) := by
      rw [mul_pow, pow_mul]
      ring

end RV.Extensions.TC0Investigation.TypedResearch20261126.Transfer
