module

public import Extensions.TC0Investigation.TypedResearch20261126.Lower.FormulaValidity
public import Extensions.TC0Investigation.TypedResearch20261126.Gates.Projection
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.BoundaryBarrier

@[expose] public section

/-!
# Fixed polynomial projections into the original typed input grammar

The template is the complete original input, including every count header,
timestamp, row sign, and query. Its output positions are fixed by the formula;
each position is constant or depends on one source input bit.
-/

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Transfer

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

variable {Atom : Type u}

/-- An elementary linear bound suffices for the syntax-only row-count header. -/
theorem encodeNat_length_le (n : Nat) : (encodeNat n).length ≤ 2*n+1 := by
  rw [encodeNat_length, Nat.size_eq_bits_len]
  have h : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self
  omega

/-- The compiler's exact length at the fixed initial width. -/
theorem compile_bits_length_32 (valuation : Atom → Bool) (phi : BoolFormula Atom) :
    (weightBits (Gates.compile valuation phi 32)).length =
      16*Gates.weightCoefficient phi + 2*phi.size := by
  have h := Gates.compile_bits_length_twice valuation phi 32 (by norm_num) (by norm_num)
  omega

/-- All overhead outside the count header and compiled stream is 62 bits. -/
theorem formulaInputBits_length (valuation : Atom → Bool) (phi : BoolFormula Atom) :
    (Lower.formulaInputBits valuation phi).length =
      62 + (encodeNat (Lower.formulaRowCount phi)).length +
        16*Gates.weightCoefficient phi + 2*phi.size := by
  simp only [Lower.formulaInputBits, Lower.formulaPayload, Lower.formulaInit, Lower.formulaTail, List.length_append,
    List.length_cons, List.length_replicate, List.length_nil,
    compile_bits_length_32]
  have hzero : Lower.zeroRat.encode.length = 5 := by decide
  have hone : (encodeNat 1).length = 3 := by decide
  have hnone : (encodeNat 0).length = 1 := by decide
  rw [hzero,hone,hnone]
  omega

theorem formulaInputProjection_length (phi : BoolFormula Atom) :
    (Lower.formulaInputProjection phi).length =
      62 + (encodeNat (Lower.formulaRowCount phi)).length +
        16*Gates.weightCoefficient phi + 2*phi.size := by
  have h := congrArg List.length
    (Lower.eval_formulaInputProjection (fun _ => false) phi)
  simpa [formulaInputBits_length] using h

theorem formulaInputBits_length_independent (v₁ v₂ : Atom → Bool)
    (phi : BoolFormula Atom) :
    (Lower.formulaInputBits v₁ phi).length =
      (Lower.formulaInputBits v₂ phi).length := by
  rw [formulaInputBits_length,formulaInputBits_length]

/-- Polynomial in formula size and four to its height, including every header. -/
theorem formulaInputProjection_length_le (phi : BoolFormula Atom) :
    (Lower.formulaInputProjection phi).length ≤
      1000*(phi.size+1)*4^phi.height := by
  rw [formulaInputProjection_length]
  simp only [Lower.formulaRowCount]
  have hheader := encodeNat_length_le (Lower.formulaRowCount phi)
  simp only [Lower.formulaRowCount] at hheader
  have hcoefficient := Gates.weightCoefficient_le phi
  have hpow : 1 ≤ 4^phi.height := Nat.one_le_pow' phi.height 3
  have hsize : phi.size ≤ phi.size*4^phi.height := by
    simpa using Nat.mul_le_mul_left phi.size hpow
  nlinarith

theorem formulaInputBits_length_le (valuation : Atom → Bool) (phi : BoolFormula Atom) :
    (Lower.formulaInputBits valuation phi).length ≤
      1000*(phi.size+1)*4^phi.height := by
  have h := congrArg List.length (Lower.eval_formulaInputProjection valuation phi)
  simp only [List.length_map] at h
  rw [← h]
  exact formulaInputProjection_length_le phi

/-- Constants and signs are absorbed into each bit's unary truth table. -/
def literalInputProjection {n : Nat}
    (phi : BoolFormula (Bool ⊕ (Fin n × Bool))) : List (SymbolicBit (Fin n)) :=
  eraseLiterals (Lower.formulaInputProjection phi)

theorem eval_literalInputProjection {n : Nat} (valuation : Fin n → Bool)
    (phi : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    (literalInputProjection phi).map (SymbolicBit.eval valuation) =
      Lower.formulaInputBits (literalValuation valuation) phi := by
  rw [literalInputProjection,eval_eraseLiterals,Lower.eval_formulaInputProjection]

@[simp] theorem literalInputProjection_length {n : Nat}
    (phi : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    (literalInputProjection phi).length = (Lower.formulaInputProjection phi).length := by
  simp [literalInputProjection]

theorem literalInputProjection_length_le {n : Nat}
    (phi : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    (literalInputProjection phi).length ≤ 1000*(phi.size+1)*4^phi.height := by
  rw [literalInputProjection_length]
  exact formulaInputProjection_length_le phi

/-- Uniform polynomial bookkeeping for any fixed size and height exponents. -/
theorem literalInputProjection_length_polynomial {n : Nat} (a b : Nat)
    (phi : BoolFormula (Bool ⊕ (Fin n × Bool)))
    (hsize : phi.size ≤ (n+1)^a) (hheight : 4^phi.height ≤ (n+1)^b) :
    (literalInputProjection phi).length ≤ 2000*(n+1)^(a+b) := by
  have hpos : 1 ≤ (n+1)^a := Nat.one_le_pow' a n
  have hs : phi.size+1 ≤ 2*(n+1)^a := by omega
  calc
    (literalInputProjection phi).length ≤ 1000*(phi.size+1)*4^phi.height :=
      literalInputProjection_length_le phi
    _ ≤ 1000*(2*(n+1)^a)*(n+1)^b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hs) hheight
    _ = 2000*(n+1)^(a+b) := by rw [pow_add]; ring

end RV.Extensions.TC0Investigation.TypedResearch20261126.Transfer
