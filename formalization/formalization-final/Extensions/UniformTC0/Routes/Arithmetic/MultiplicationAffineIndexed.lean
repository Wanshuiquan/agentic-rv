module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitUniformIndexed

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitAffineIndexed

open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Model IndexedCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitUniformIndexed

noncomputable section

/-- A fixed affine exponent, independent of all source descriptors. -/
def affineExponent (k : Nat) : Nat := 64 + 32*k

def affineRadix (k : Nat) : Nat := 2 ^ affineExponent k

set_option maxHeartbeats 800000 in
theorem polynomial_bound (n : Nat) (hn : 1 ≤ n) :
    uniformSourcePolynomial n ≤ 2^63 * n^26 := by
  let B := 16 * n ^ 4
  let W := 256 * n ^ 8
  let R := 10 + (B + 1) * (B + 1) * (10 + 4 * W)
  let Q := 10 + (B + 1) * (B + 1) * R
  have hp (a b : Nat) (h : a ≤ b) : n^a ≤ n^b :=
    Nat.pow_le_pow_right hn h
  have hB : B + 1 ≤ 17 * n^4 := by
    dsimp only [B]
    have h1 := hp 0 4 (by omega)
    norm_num at h1 ⊢
    omega
  have hW : 10 + 4*W ≤ 1034 * n^8 := by
    dsimp only [W]
    have h1 := hp 0 8 (by omega)
    norm_num at h1 ⊢
    omega
  have hR : R ≤ 298836 * n^16 := by
    dsimp only [R]
    have h10 : 10 ≤ 10*n^16 := Nat.mul_le_mul_left 10 (hp 0 16 (by omega))
    have hprod : (B+1)*(B+1)*(10+4*W) ≤
        (17*n^4)*(17*n^4)*(1034*n^8) :=
      Nat.mul_le_mul (Nat.mul_le_mul hB hB) hW
    calc
      10 + (B+1)*(B+1)*(10+4*W) ≤
          10*n^16 + (17*n^4)*(17*n^4)*(1034*n^8) :=
        Nat.add_le_add h10 hprod
      _ = 298836 * n^16 := by ring
  have hQ : Q ≤ 86363614 * n^24 := by
    dsimp only [Q]
    have h10 : 10 ≤ 10*n^24 := Nat.mul_le_mul_left 10 (hp 0 24 (by omega))
    have hprod : (B+1)*(B+1)*R ≤
        (17*n^4)*(17*n^4)*(298836*n^16) :=
      Nat.mul_le_mul (Nat.mul_le_mul hB hB) hR
    calc
      10 + (B+1)*(B+1)*R ≤
          10*n^24 + (17*n^4)*(17*n^4)*(298836*n^16) :=
        Nat.add_le_add h10 hprod
      _ = 86363614 * n^24 := by ring
  have hQpos : 1 ≤ Q := by dsimp only [Q]; omega
  have hn2 : 1 ≤ n^2 := hp 0 2 (by omega)
  have hn_le : n ≤ n^2 := by simpa using hp 1 2 (by omega)
  have hQ_le : Q ≤ n^2*Q := by simpa using Nat.mul_le_mul_right Q hn2
  have h6 : 6 ≤ n^2*Q := le_trans (by omega : 6 ≤ Q) hQ_le
  have hnQ : n*Q ≤ n^2*Q := Nat.mul_le_mul_right Q hn_le
  have hn_only : n ≤ n^2*Q :=
    le_trans hn_le (by simpa using Nat.mul_le_mul_left (n^2) hQpos)
  have h2Q : 2*Q ≤ 2*(n^2*Q) := Nat.mul_le_mul_left 2 hQ_le
  have h4n : 4*n ≤ 4*(n^2*Q) := Nat.mul_le_mul_left 4 hn_only
  have h4nQ : 4*(n*Q) ≤ 4*(n^2*Q) := Nat.mul_le_mul_left 4 hnQ
  have hterm : 2*(2*n)*(1+(2*n+1)*Q) ≤ 16*(n^2*Q) := by
    calc
      2*(2*n)*(1+(2*n+1)*Q) = 4*n + 8*(n^2*Q) + 4*(n*Q) := by ring
      _ ≤ 4*(n^2*Q) + 8*(n^2*Q) + 4*(n^2*Q) := by
        exact Nat.add_le_add (Nat.add_le_add h4n le_rfl) h4nQ
      _ = 16*(n^2*Q) := by ring
  have h3Q : 3*Q ≤ 3*(n^2*Q) := Nat.mul_le_mul_left 3 hQ_le
  have hmain :
      Q + (6 + 2*Q + 2*(2*n)*(1+(2*n+1)*Q)) ≤ 20*n^2*Q := by
    calc
      Q + (6 + 2*Q + 2*(2*n)*(1+(2*n+1)*Q)) =
          3*Q + 6 + 2*(2*n)*(1+(2*n+1)*Q) := by ring
      _ ≤ 3*(n^2*Q) + (n^2*Q) + 16*(n^2*Q) :=
        Nat.add_le_add (Nat.add_le_add h3Q h6) hterm
      _ = 20*n^2*Q := by ring

  unfold uniformSourcePolynomial
  dsimp only
  calc
    3 * (Q + (6 + 2*Q + 2*(2*n)*(1+(2*n+1)*Q))) ≤
        3*(20*n^2*Q) := Nat.mul_le_mul_left 3 hmain
    _ = 60*n^2*Q := by ring
    _ ≤ (60*86363614) * n^26 := by
      calc
        60*n^2*Q ≤ 60*n^2*(86363614*n^24) :=
          Nat.mul_le_mul_left (60*n^2) hQ
        _ = (60*86363614) * n^26 := by ring
    _ ≤ 2^63 * n^26 := by
      apply Nat.mul_le_mul_right
      norm_num

theorem uniformSourceBudget_succ_le_affineRadix (k : Nat) :
    uniformSourceBudget k + 1 ≤ affineRadix k := by
  have hn : 1 ≤ operandWidth k := by
    exact Nat.one_le_two_pow
  have hp := uniformSourceBudget_le_polynomial k
  have hb := polynomial_bound (operandWidth k) hn
  have hc : uniformSourceBudget k + 1 ≤ 2^64 * (operandWidth k)^26 := by
    calc
      uniformSourceBudget k + 1 ≤ 2^63 * (operandWidth k)^26 + 1 := by omega
      _ ≤ 2^64 * (operandWidth k)^26 := by
        have hpos : 1 ≤ (operandWidth k)^26 := by
          exact Nat.one_le_pow 26 (operandWidth k) (by omega)
        omega
  rw [affineRadix, affineExponent]
  have hc' : uniformSourceBudget k + 1 ≤ 2^64 * (2^k)^26 := by
    simpa [operandWidth] using hc
  calc
    uniformSourceBudget k + 1 ≤ 2^64 * (2^k)^26 := hc'
    _ = 2^(64 + 26*k) := by ring
    _ ≤ 2^(64 + 32*k) := Nat.pow_le_pow_right (by decide) (by omega)

def affinePortBlock (k : Nat) (q : Fin (outputWidth k)) :=
  FixedDyadicCompiler.compile (affineRadix k) (uniformSourceBudget k) 12
    (uniformSourceBudget_succ_le_affineRadix k) (uniformBit k q)
    (size_uniformBit_le k q) (depth_uniformBit_le k q)

def affinePortCircuit (k : Nat) (q : Fin (outputWidth k)) :
    IndexedCircuit (columnSlots k) :=
  (affinePortBlock k q).toCircuit

@[simp] theorem affinePort_wellFormed (k : Nat) (q : Fin (outputWidth k)) :
    (affinePortCircuit k q).WellFormed := by
  simpa [affinePortCircuit, affinePortBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.compileAt_wellFormed (affineRadix k) (uniformSourceBudget k)
      (uniformSourceBudget_succ_le_affineRadix k) 12 (uniformBit k q)
      (size_uniformBit_le k q) (depth_uniformBit_le k q)

@[simp] theorem affinePort_depthAtMost (k : Nat) (q : Fin (outputWidth k)) :
    (affinePortCircuit k q).DepthAtMost 12 := by
  simpa [affinePortCircuit, affinePortBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.compileAt_depthAtMost (affineRadix k) (uniformSourceBudget k)
      (uniformSourceBudget_succ_le_affineRadix k) 12 (uniformBit k q)
      (size_uniformBit_le k q) (depth_uniformBit_le k q)

@[simp] theorem affinePort_gateCount (k : Nat) (q : Fin (outputWidth k)) :
    (affinePortCircuit k q).gateCount = (affineRadix k)^13 := rfl

theorem affinePort_gateCount_le (k : Nat) (q : Fin (outputWidth k)) :
    (affinePortCircuit k q).gateCount ≤ 2^(832*(k+1)) := by
  rw [affinePort_gateCount, affineRadix, affineExponent, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

@[simp] theorem affinePort_accepts (k : Nat) (q : Fin (outputWidth k))
    (input : Fin (columnSlots k) → Bool) :
    (affinePortCircuit k q).Accepts input ↔ (uniformBit k q).eval input = true := by
  simpa [affinePortCircuit, affinePortBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.accepts_compileAt (affineRadix k) (uniformSourceBudget k) 12
      (uniformSourceBudget_succ_le_affineRadix k) (uniformBit k q)
      (size_uniformBit_le k q) (depth_uniformBit_le k q) input


theorem affinePorts_value (k : Nat) (input : Fin (columnSlots k) → Bool) :
    binaryValue (fun q : Fin (outputWidth k) =>
      (affinePortCircuit k q).evaluation input (affinePortCircuit k q).output) =
      binaryValue (fun q : Fin (operandWidth k) => input
        (Fin.cast (columnSlots_eq k).symm (q.castAdd (operandWidth k)))) *
      binaryValue (fun q : Fin (operandWidth k) => input
        (Fin.cast (columnSlots_eq k).symm (q.natAdd (operandWidth k)))) := by
  rw [show (fun q : Fin (outputWidth k) =>
      (affinePortCircuit k q).evaluation input (affinePortCircuit k q).output) =
      (fun q => (uniformBit k q).eval input) by
    funext q
    simpa [affinePortCircuit, affinePortBlock, FixedDyadicCompiler.compile] using
      FixedDyadicCompiler.evaluation_compileAt (affineRadix k) (uniformSourceBudget k)
        (uniformSourceBudget_succ_le_affineRadix k) 12 (uniformBit k q)
        (size_uniformBit_le k q) (depth_uniformBit_le k q) input]
  exact uniformBit_value k input

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitAffineIndexed
