module

public import Extensions.TC0Investigation.TypedResearch20261126.Transfer.CircuitTransfer
public import Extensions.TC0Investigation.TypedResearch20261126.Transfer.InputProjection
public import Extensions.TC0Investigation.Validity

@[expose] public section

/-!
# Conditional barrier for the exact original input language

The templates in this file include the complete unchanged `RationalInput`
encoding: the timestamp count and value, relation-row count, typed rational
rows, query position, and empty free valuation.  Consequently the hypothesis is
an upper bound for the exact total language, including malformed-input
rejection, rather than a promise on already parsed inputs.

No circuit upper bound is assumed below except through the explicit
`InNonuniformTC0` or `DataTC0Statement` premise.
-/

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Transfer

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.TC0Investigation
open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

/-- If exact validity of the original unary-schema encoding is in nonuniform
TC0, every polynomial-size, logarithmic-height signed/constant Boolean formula
family receives one global polynomial threshold-formula bound. -/
theorem polynomial_literal_formula_family_of_validity
    (hValid : InNonuniformTC0 (ValidInputLanguage 0 Lower.unaryOrder))
    (a b : Nat) :
    ∃ d K C : Nat, 0 < C ∧
      ∀ (n : Nat) (phi : BoolFormula (Bool ⊕ (Fin n × Bool))),
        phi.size ≤ (n + 1) ^ a →
        4 ^ phi.height ≤ (n + 1) ^ b →
        ∃ D : ThresholdCircuit n,
          D.depth ≤ d + 1 ∧
          D.size ≤ C * (n + 1) ^ K ∧
          ∀ valuation,
            D.eval valuation = true ↔
              phi.eval (literalValuation valuation) = true := by
  rcases circuit_family_of_symbolic_projection
      (ValidInputLanguage 0 Lower.unaryOrder) hValid with
    ⟨d, k, c, hc, hfamily⟩
  refine ⟨d, (a + b) * k, 2 * c * 2001 ^ k, by positivity, ?_⟩
  intro n phi hsize hheight
  have hcorrect : ∀ valuation,
      ValidInputLanguage 0 Lower.unaryOrder
          ((literalInputProjection phi).map (SymbolicBit.eval valuation)) ↔
        phi.eval (literalValuation valuation) = true := by
    intro valuation
    rw [eval_literalInputProjection]
    exact Lower.formulaInputBits_valid_iff (literalValuation valuation) phi
  rcases hfamily n (literalInputProjection phi)
      (fun valuation => phi.eval (literalValuation valuation) = true) hcorrect with
    ⟨D, hdepth, hDsize, hsem⟩
  refine ⟨D, hdepth, hDsize.trans ?_, hsem⟩
  have hlength : (literalInputProjection phi).length ≤
      2000 * (n + 1) ^ (a + b) :=
    literalInputProjection_length_polynomial a b phi hsize hheight
  have hpowPos : 1 ≤ (n + 1) ^ (a + b) := Nat.one_le_pow' (a + b) n
  have hbase : (literalInputProjection phi).length + 1 ≤
      2001 * (n + 1) ^ (a + b) := by
    calc
      (literalInputProjection phi).length + 1 ≤
          2000 * (n + 1) ^ (a + b) + 1 :=
        Nat.add_le_add_right hlength 1
      _ ≤ 2000 * (n + 1) ^ (a + b) + (n + 1) ^ (a + b) :=
        Nat.add_le_add_left hpowPos _
      _ = 2001 * (n + 1) ^ (a + b) := by ring
  calc
    2 * c * ((literalInputProjection phi).length + 1) ^ k ≤
        2 * c * (2001 * (n + 1) ^ (a + b)) ^ k := by
      exact Nat.mul_le_mul_left (2 * c) (Nat.pow_le_pow_left hbase k)
    _ = (2 * c * 2001 ^ k) * (n + 1) ^ ((a + b) * k) := by
      rw [mul_pow, pow_mul]
      ring

/-- The requested exact `DataTC0Statement` already supplies the validity
hypothesis through the fixed temporal tautology, so it has the same conditional
formula-evaluation consequence. -/
theorem polynomial_literal_formula_family_of_dataTC0
    (hData : DataTC0Statement Lower.unarySchema Lower.unaryOrder)
    (a b : Nat) :
    ∃ d K C : Nat, 0 < C ∧
      ∀ (n : Nat) (phi : BoolFormula (Bool ⊕ (Fin n × Bool))),
        phi.size ≤ (n + 1) ^ a →
        4 ^ phi.height ≤ (n + 1) ^ b →
        ∃ D : ThresholdCircuit n,
          D.depth ≤ d + 1 ∧
          D.size ≤ C * (n + 1) ^ K ∧
          ∀ valuation,
            D.eval valuation = true ↔
              phi.eval (literalValuation valuation) = true := by
  apply polynomial_literal_formula_family_of_validity
  exact validityTC0_of_dataTC0 Lower.unaryOrder hData 0

end RV.Extensions.TC0Investigation.TypedResearch20261126.Transfer
