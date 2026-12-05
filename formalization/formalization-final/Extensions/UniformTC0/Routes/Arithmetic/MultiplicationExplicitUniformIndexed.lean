module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitPaddedBounds
public import Extensions.UniformTC0.Routes.Formula.FixedDyadicStructure

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitUniformIndexed

open RV.Extensions RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Model IndexedCircuit
open RV.Extensions.UniformTC0.Routes.Formula
open RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitReplication
open RV.Extensions.UniformTC0.Routes.Arithmetic.ExplicitBinaryRows
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication

noncomputable section

/-- Exact syntactic allowance for the rectangular-replication multiplication source. -/
def uniformSourceBudget (k : Nat) : Nat :=
  3 * (outputZeroBudget (2 ^ bitSlots k) (sourceWidth k * 2 ^ bitSlots k) +
    outputBitBudget (2 ^ bitSlots k) (sourceWidth k * 2 ^ bitSlots k) (columnSlots k))

/-- A closed polynomial majorant in the operand width. -/
def uniformSourcePolynomial (n : Nat) : Nat :=
  let B := 16 * n ^ 4
  let W := 256 * n ^ 8
  let t := 2 * n
  let R := 10 + (B + 1) * (B + 1) * (10 + 4 * W)
  let Q := 10 + (B + 1) * (B + 1) * R
  3 * (Q + (6 + 2 * Q + 2 * t * (1 + (t + 1) * Q)))

private theorem index_le_width (k : Nat) : k ≤ operandWidth k := by
  exact Nat.lt_two_pow_self.le


private theorem replicatedWidth_le (k : Nat) :
    sourceWidth k * 2 ^ bitSlots k ≤ 256 * operandWidth k ^ 8 := by
  have hn : 1 ≤ operandWidth k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hb := bitSlots_le k
  have hk := index_le_width k
  have hslots : bitSlots k ≤ 8 * operandWidth k := by
    calc
      bitSlots k ≤ 2 * (2 * k + 2) := hb
      _ ≤ 8 * operandWidth k := by omega
  have hbase := blockBase_le k
  rw [sourceWidth, rowSlots, columnSlots]
  calc
    operandWidth k * operandWidth k *
          ((operandWidth k + operandWidth k) * bitSlots k) * 2 ^ bitSlots k ≤
        operandWidth k * operandWidth k *
          ((2 * operandWidth k) * (8 * operandWidth k)) *
            (16 * operandWidth k ^ 4) := by gcongr <;> omega
    _ = 256 * operandWidth k ^ 8 := by ring

 theorem uniformSourceBudget_le_polynomial (k : Nat) :
    uniformSourceBudget k ≤ uniformSourcePolynomial (operandWidth k) := by
  have hB := blockBase_le k
  have hW := replicatedWidth_le k
  have ht : columnSlots k = 2 * operandWidth k := by
    rw [columnSlots]
    omega
  have hbase : 1 ≤ (2 ^ bitSlots k) * (2 ^ bitSlots k) := by
    have : 1 ≤ 2 ^ bitSlots k :=
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    nlinarith
  have hsmall : smallBound (2 ^ bitSlots k) + 1 =
      (2 ^ bitSlots k) * (2 ^ bitSlots k) := Nat.sub_add_cancel hbase
  simp only [uniformSourceBudget, outputZeroBudget, outputBitBudget, localTableBudget, hsmall]
  unfold uniformSourcePolynomial
  dsimp only
  rw [ht]
  have hBB : (2 ^ bitSlots k) * (2 ^ bitSlots k) ≤
      (16 * operandWidth k ^ 4 + 1) * (16 * operandWidth k ^ 4 + 1) := by
    gcongr <;> omega
  let R := 10 + (16 * operandWidth k ^ 4 + 1) *
    (16 * operandWidth k ^ 4 + 1) * (10 + 4 * (256 * operandWidth k ^ 8))
  let Q := 10 + (16 * operandWidth k ^ 4 + 1) *
    (16 * operandWidth k ^ 4 + 1) * R
  have hRpos : 1 ≤ R := by dsimp only [R]; omega
  have hRQ : R ≤ Q := by
    dsimp only [R, Q]
    have hp : 1 ≤ (16 * operandWidth k ^ 4 + 1) *
        (16 * operandWidth k ^ 4 + 1) := by omega
    calc
      R = 1 * R := by omega
      _ ≤ ((16 * operandWidth k ^ 4 + 1) *
          (16 * operandWidth k ^ 4 + 1)) * R := Nat.mul_le_mul_right R hp
      _ ≤ Q := by dsimp only [Q]; omega
  have hzero : 1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
      (4 + 2 * (sourceWidth k * 2 ^ bitSlots k)) ≤ Q := by
    apply le_trans ?_ hRQ
    dsimp only [R]
    gcongr <;> omega
  have hlocal : 1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
      (9 + 4 * (sourceWidth k * 2 ^ bitSlots k)) ≤ R := by
    dsimp only [R]
    gcongr <;> omega
  have houter : 1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
      (1 + (2 ^ bitSlots k * 2 ^ bitSlots k) *
        (9 + 4 * (sourceWidth k * 2 ^ bitSlots k))) ≤ Q := by
    dsimp only [Q]
    gcongr <;> omega
  have hmono (z l q t : Nat) (hz : z ≤ q) (hl : l ≤ q) :
      3 * (z + (6 + 2 * l + 2 * t * (1 + (t + 1) * l))) ≤
      3 * (q + (6 + 2 * q + 2 * t * (1 + (t + 1) * q))) := by
    gcongr
  exact hmono _ _ _ _ hzero houter

 theorem size_uniformBit_le (k : Nat) (q : Fin (outputWidth k)) :
    (uniformBit k q).size ≤ uniformSourceBudget k := by
  let p : Fin (columnSlots k + 1) × Fin (bitSlots k) := finProdFinEquiv.symm q
  have hout := size_paddedOutputBit_le (n := sourceWidth k)
    (2 ^ bitSlots k) (2 ^ bitSlots k)
    (columnWeight (rowSlots k) (columnSlots k) (bitSlots k))
    p.1.val p.2.val (columnSlots k) (by have := p.1.isLt; omega)
  change (paddedRowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k)
      p.1.val p.2.val).size ≤ _ at hout
  have hs := size_subst_le (feed k)
    (paddedRowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k) p.1.val p.2.val)
    3 (by omega) (size_feed_le k)
  change (subst (feed k)
    (paddedRowsOutputBitAt (rowSlots k) (columnSlots k) (bitSlots k) p.1.val p.2.val)).size ≤ _
  exact hs.trans (by
    simpa [uniformSourceBudget, Nat.mul_comm] using Nat.mul_le_mul_left 3 hout)

 theorem depth_uniformBit_le (k : Nat) (q : Fin (outputWidth k)) :
    (uniformBit k q).depth ≤ 12 := by
  unfold uniformBit
  exact (depth_subst_le _ _ 1 (depth_feed_le k)).trans
    (Nat.add_le_add_right (depth_paddedOutputBit_le _ _ _ _ _) 1)

/-- A power-of-two global radix for the fully explicit source. -/
def uniformCompilerRadix (k : Nat) : Nat :=
  2 ^ ((uniformSourceBudget k + 1).log2 + 1)

theorem uniformSourceBudget_succ_le_radix (k : Nat) :
    uniformSourceBudget k + 1 ≤ uniformCompilerRadix k :=
  (@Nat.lt_log2_self (uniformSourceBudget k + 1)).le

theorem uniformCompilerRadix_le (k : Nat) :
    uniformCompilerRadix k ≤ 2 * (uniformSourceBudget k + 1) := by
  have h := Nat.log2_self_le (n := uniformSourceBudget k + 1) (by omega)
  simp only [uniformCompilerRadix, pow_succ]
  omega

def uniformPortBlock (k : Nat) (q : Fin (outputWidth k)) :=
  FixedDyadicCompiler.compile (uniformCompilerRadix k) (uniformSourceBudget k) 12
    (uniformSourceBudget_succ_le_radix k) (uniformBit k q)
    (size_uniformBit_le k q) (depth_uniformBit_le k q)

def uniformPortCircuit (k : Nat) (q : Fin (outputWidth k)) : IndexedCircuit (columnSlots k) :=
  (uniformPortBlock k q).toCircuit

@[simp] theorem uniformPort_wellFormed (k : Nat) (q : Fin (outputWidth k)) :
    (uniformPortCircuit k q).WellFormed := by
  simpa [uniformPortCircuit, uniformPortBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.compileAt_wellFormed (uniformCompilerRadix k) (uniformSourceBudget k)
      (uniformSourceBudget_succ_le_radix k) 12 (uniformBit k q)
      (size_uniformBit_le k q) (depth_uniformBit_le k q)

@[simp] theorem uniformPort_depthAtMost (k : Nat) (q : Fin (outputWidth k)) :
    (uniformPortCircuit k q).DepthAtMost 12 := by
  simpa [uniformPortCircuit, uniformPortBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.compileAt_depthAtMost (uniformCompilerRadix k) (uniformSourceBudget k)
      (uniformSourceBudget_succ_le_radix k) 12 (uniformBit k q)
      (size_uniformBit_le k q) (depth_uniformBit_le k q)

@[simp] theorem uniformPort_gateCount (k : Nat) (q : Fin (outputWidth k)) :
    (uniformPortCircuit k q).gateCount =
      FixedDyadicCompiler.budget (uniformCompilerRadix k) 12 := rfl

theorem uniformCompilerRadix_le_polynomial (k : Nat) :
    uniformCompilerRadix k ≤ 2 * (uniformSourcePolynomial (operandWidth k) + 1) :=
  (uniformCompilerRadix_le k).trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (uniformSourceBudget_le_polynomial k) 1))

theorem uniformPortGateCount_le_polynomial (k : Nat) (q : Fin (outputWidth k)) :
    (uniformPortCircuit k q).gateCount ≤
      (2 * (uniformSourcePolynomial (operandWidth k) + 1)) ^ 13 := by
  rw [uniformPort_gateCount]
  unfold FixedDyadicCompiler.budget
  exact Nat.pow_le_pow_left (uniformCompilerRadix_le_polynomial k) 13

@[simp] theorem uniformPort_accepts (k : Nat) (q : Fin (outputWidth k))
    (input : Fin (columnSlots k) → Bool) :
    (uniformPortCircuit k q).Accepts input ↔ (uniformBit k q).eval input = true := by
  simpa [uniformPortCircuit, uniformPortBlock, FixedDyadicCompiler.compile] using
    FixedDyadicCompiler.accepts_compileAt (uniformCompilerRadix k) (uniformSourceBudget k) 12
      (uniformSourceBudget_succ_le_radix k) (uniformBit k q)
      (size_uniformBit_le k q) (depth_uniformBit_le k q) input

theorem uniformPorts_value (k : Nat) (input : Fin (columnSlots k) → Bool) :
    binaryValue (fun q : Fin (outputWidth k) =>
      (uniformPortCircuit k q).evaluation input (uniformPortCircuit k q).output) =
      binaryValue (fun q : Fin (operandWidth k) => input
        (Fin.cast (columnSlots_eq k).symm (q.castAdd (operandWidth k)))) *
      binaryValue (fun q : Fin (operandWidth k) => input
        (Fin.cast (columnSlots_eq k).symm (q.natAdd (operandWidth k)))) := by
  rw [show (fun q : Fin (outputWidth k) =>
      (uniformPortCircuit k q).evaluation input (uniformPortCircuit k q).output) =
      (fun q => (uniformBit k q).eval input) by
    funext q
    simpa [uniformPortCircuit, uniformPortBlock, FixedDyadicCompiler.compile] using
      FixedDyadicCompiler.evaluation_compileAt (uniformCompilerRadix k) (uniformSourceBudget k)
        (uniformSourceBudget_succ_le_radix k) 12 (uniformBit k q)
        (size_uniformBit_le k q) (depth_uniformBit_le k q) input]
  exact uniformBit_value k input

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitUniformIndexed
