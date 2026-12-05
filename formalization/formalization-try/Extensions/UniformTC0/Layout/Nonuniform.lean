module

public import Extensions.UniformTC0.Layout.Completion
public import Extensions.Structured.Completion
public import Extensions.Structured.Width
public import Extensions.UniformTC0.Totalization

@[expose] public section

/-!
# Nonuniform total evaluation on the tuple layout

This file transports the existing fixed-formula promise circuits along the
explicit tuple rank and conjoins the normalized validator.  The result is a
total nonuniform language theorem.  It deliberately makes no claim that the
circuit family has a timed direct-connection generator.
-/

namespace RV.Extensions.UniformTC0.Layout

open Structured ThresholdCircuit
open RV.Extensions.ThresholdCircuit
open Structured.Arithmetic

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- Rename an old fixed-layout evaluator to the arithmetic tuple coordinates. -/
def projectedEvaluator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (C : ThresholdCircuit (Fintype.card (Wire σ n (capacity k)))) :
    ThresholdCircuit (width σ n k) :=
  rename (fun i => rank (wireAddress order
    ((Fintype.equivFin (Wire σ n (capacity k))).symm i))) C

@[simp] theorem eval_projectedEvaluator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (C : ThresholdCircuit (Fintype.card (Wire σ n (capacity k))))
    (bits : Fin (width σ n k) → Bool) :
    (projectedEvaluator order C).eval bits = C.eval (project order bits) := by
  rw [projectedEvaluator, eval_rename]
  rfl

@[simp] theorem depth_projectedEvaluator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (C : ThresholdCircuit (Fintype.card (Wire σ n (capacity k)))) :
    (projectedEvaluator order C).depth = C.depth := by
  simp [projectedEvaluator]

@[simp] theorem size_projectedEvaluator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (C : ThresholdCircuit (Fintype.card (Wire σ n (capacity k)))) :
    (projectedEvaluator order C).size = C.size := by
  simp [projectedEvaluator]

/-- The per-width total predicate: canonical valid input, and the fixed formula
holds in the unchanged unrestricted-real semantics. -/
def NormalizedAccepts
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : MFOLTL σ (Fin n)) (k : Nat)
    (bits : Fin (width σ n k) → Bool) : Prop :=
  CanonicalPadding order bits ∧
    ∃ (x : FixedInput σ n (capacity k)) (hx : x.Valid),
      Represents order x bits ∧
        TemporalFormula.sat (x.toEvent hx) x.queryTime x.realValuation φ.val

/-- The normalized validator already forms a polynomial-size family in the new
exact bit width. -/
theorem validatorWidthFamily
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WidthFamilyTC0 (width σ n) (fun k bits => ValidImage order bits) := by
  obtain ⟨cv, ev, hv⟩ := NRA.validatorSizeBudget_poly σ n
  refine ⟨1 + max 2 NRA.validatorDepth, ev + 1, cv + 4, by omega, ?_⟩
  intro k
  let W := width σ n k
  let N := capacity k
  refine ⟨validator order, depth_validator_le order, ?_, validator_iff_validImage order⟩
  have hbudget : NRA.validatorSizeBudget σ n N ≤ cv * (N + 1) ^ ev := hv N
  have hNW : N + 1 ≤ W + 1 := Nat.add_le_add_right (capacity_le_width σ n k) 1
  have hp : (N + 1) ^ ev ≤ (W + 1) ^ ev := Nat.pow_le_pow_left hNW ev
  have hbase : 1 ≤ W + 1 := by omega
  have hpow : 1 ≤ (W + 1) ^ ev := Nat.one_le_pow ev (W + 1) hbase
  have hW : W ≤ (W + 1) ^ (ev + 1) := by
    rw [pow_succ]
    nlinarith
  have he : (W + 1) ^ ev ≤ (W + 1) ^ (ev + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hone : 1 ≤ (W + 1) ^ (ev + 1) := by
    exact Nat.one_le_pow (ev + 1) (W + 1) hbase
  have hs := size_validator_le (σ := σ) (n := n) (k := k) order
  change (validator order).size ≤ (cv + 4) * (W + 1) ^ (ev + 1)
  calc
    (validator order).size ≤ 2 + 2 * W + NRA.validatorSizeBudget σ n N := hs
    _ ≤ 2 + 2 * W + cv * (W + 1) ^ ev := by
      exact Nat.add_le_add_left
        (hbudget.trans (Nat.mul_le_mul_left cv hp)) (2 + 2 * W)
    _ ≤ (cv + 4) * (W + 1) ^ (ev + 1) := by
      nlinarith

/-- Fixed-formula legacy promise circuits remain polynomial after input leaves
are moved to tuple ranks. -/
theorem projectedPromiseFamily
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : MFOLTL σ (Fin n)) :
    ∃ d e c : Nat, 0 < c ∧ ∀ k, ∃ C : ThresholdCircuit (width σ n k),
      C.depth ≤ d ∧ C.size ≤ c * (width σ n k + 1) ^ e ∧
      ∀ (x : FixedInput σ n (capacity k)) (hx : x.Valid)
        (bits : Fin (width σ n k) → Bool),
        Represents order x bits →
          (C.eval bits = true ↔
            TemporalFormula.sat (x.toEvent hx) x.queryTime x.realValuation φ.val) := by
  obtain ⟨d, e, c, hc, hfamily⟩ := Structured.structuredDataTC0 order n φ
  let B := FixedInput.widthCoefficient order n
  refine ⟨d, 3 * e, c * (B + 1) ^ e,
    Nat.mul_pos hc (pow_pos (by omega) e), ?_⟩
  intro k
  obtain ⟨C, hd, hs, hcorrect⟩ := hfamily (capacity k)
  refine ⟨projectedEvaluator order C, by simpa using hd, ?_, ?_⟩
  · let W := width σ n k
    have hw : Fintype.card (Wire σ n (capacity k)) ≤
        B * (capacity k + 1) ^ 3 := by
      rw [wire_card_eq_encodedWidth σ order]
      exact FixedInput.encodedWidth_le_cubic order n (capacity k)
    have hNW : capacity k + 1 ≤ W + 1 :=
      Nat.add_le_add_right (capacity_le_width σ n k) 1
    have hp3 : (capacity k + 1) ^ 3 ≤ (W + 1) ^ 3 :=
      Nat.pow_le_pow_left hNW 3
    have hcube : 1 ≤ (W + 1) ^ 3 :=
      Nat.one_le_pow 3 (W + 1) (by omega)
    have hw' : Fintype.card (Wire σ n (capacity k)) + 1 ≤
        (B + 1) * (W + 1) ^ 3 := by
      have := hw.trans (Nat.mul_le_mul_left B hp3)
      nlinarith
    calc
      (projectedEvaluator order C).size = C.size := size_projectedEvaluator order C
      _ ≤ c * (Fintype.card (Wire σ n (capacity k)) + 1) ^ e := hs
      _ ≤ c * ((B + 1) * (W + 1) ^ 3) ^ e :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hw' e)
      _ = (c * (B + 1) ^ e) * (W + 1) ^ (3 * e) := by
        rw [mul_pow, ← pow_mul]
        ring
  · intro x hx bits hrep
    rw [eval_projectedEvaluator, hrep]
    exact hcorrect x hx

/-- Actual total constant-depth family for the normalized tuple language. -/
theorem normalizedWidthFamilyTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : MFOLTL σ (Fin n)) :
    WidthFamilyTC0 (width σ n) (NormalizedAccepts order φ) := by
  obtain ⟨dv, ev, cv, hcv, hV⟩ := validatorWidthFamily (σ := σ) (n := n) order
  obtain ⟨de, ee, ce, hce, hE⟩ := projectedPromiseFamily order φ
  refine ⟨1 + max dv de, ev + ee, 1 + cv + ce, by omega, ?_⟩
  intro k
  obtain ⟨V, hdV, hsV, hVcorrect⟩ := hV k
  obtain ⟨E, hdE, hsE, hEcorrect⟩ := hE k
  refine ⟨and2 V E, ?_, ?_, ?_⟩
  · exact (depth_and2_le V E).trans
      (Nat.add_le_add_left (max_le_max hdV hdE) 1)
  · rw [size_and2]
    exact combined_size_bound (width σ n k) ev ee cv ce V.size E.size hsV hsE
  · intro bits
    rw [eval_and2, hVcorrect]
    constructor
    · rintro ⟨⟨hpad, x, hx, hrep⟩, hEval⟩
      exact ⟨hpad, x, hx, hrep, (hEcorrect x hx bits hrep).mp hEval⟩
    · rintro ⟨hpad, x, hx, hrep, hsat⟩
      exact ⟨⟨hpad, x, hx, hrep⟩, (hEcorrect x hx bits hrep).mpr hsat⟩

/-- The fixed-formula normalized total language is in nonuniform TC0. -/
theorem normalized_inNonuniformTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : MFOLTL σ (Fin n)) :
    InNonuniformTC0 (NormalizedNRALanguage order φ) := by
  have h := inNonuniformTC0_of_widthFamily (width_injective σ n)
    (normalizedWidthFamilyTC0 order φ)
  unfold InNonuniformTC0 at h ⊢
  obtain ⟨d, e, c, hc, hfamily⟩ := h
  refine ⟨d, e, c, hc, ?_⟩
  intro L
  obtain ⟨C, hd, hs, hcorrect⟩ := hfamily L
  refine ⟨C, hd, hs, ?_⟩
  intro bits
  rw [hcorrect]
  constructor
  · rintro ⟨k, input, hbits, hpad, x, hx, hrep, hsat⟩
    exact ⟨k, input, x, hx, hbits, hpad, hrep, hsat⟩
  · rintro ⟨k, input, x, hx, hbits, hpad, hrep, hsat⟩
    exact ⟨k, input, hbits, hpad, x, hx, hrep, hsat⟩

end

end RV.Extensions.UniformTC0.Layout
