module

public import Extensions.Route3.Circuits

@[expose] public section

/-!
# Elementary nonuniform TC0 closures

All bounds below are witnesses for the concrete threshold-formula definition,
including the polynomial coefficient and exponent.
-/

namespace RV.Extensions

open ThresholdCircuit

theorem inNonuniformTC0_false :
    InNonuniformTC0 (fun _ => False) := by
  refine ⟨0, 0, 1, by decide, ?_⟩
  intro n
  refine ⟨.const false, by simp [ThresholdCircuit.depth],
    by simp [ThresholdCircuit.size], ?_⟩
  intro x
  simp [ThresholdCircuit.eval]

theorem inNonuniformTC0_true :
    InNonuniformTC0 (fun _ => True) := by
  refine ⟨0, 0, 1, by decide, ?_⟩
  intro n
  refine ⟨.const true, by simp [ThresholdCircuit.depth],
    by simp [ThresholdCircuit.size], ?_⟩
  intro x
  simp [ThresholdCircuit.eval]

theorem InNonuniformTC0.compl {L : List Bool → Prop}
    (hL : InNonuniformTC0 L) :
    InNonuniformTC0 (fun bits => ¬L bits) := by
  obtain ⟨d, k, c, hc, family⟩ := hL
  refine ⟨d + 1, k, c + c, by omega, ?_⟩
  intro n
  obtain ⟨C, hdepth, hsize, heval⟩ := family n
  refine ⟨.neg C, ?_, ?_, ?_⟩
  · simp only [ThresholdCircuit.depth]
    omega
  · simp only [ThresholdCircuit.size]
    let p := (n + 1) ^ k
    have hp : 0 < p := pow_pos (Nat.succ_pos n) k
    have hcp : 1 ≤ c * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hc hp).ne'
    calc
      1 + C.size ≤ 1 + c * p := Nat.add_le_add_left hsize 1
      _ ≤ c * p + c * p := Nat.add_le_add_right hcp (c * p)
      _ = (c + c) * (n + 1) ^ k := by simp [p, Nat.add_mul]
  · intro x
    simp only [ThresholdCircuit.eval, Bool.not_eq_true_eq_eq_false]
    rw [← Bool.not_eq_true, heval]

private theorem binary_size_bound
    (n k₁ k₂ c₁ c₂ s₁ s₂ : Nat)
    (hs₁ : s₁ ≤ c₁ * (n + 1) ^ k₁)
    (hs₂ : s₂ ≤ c₂ * (n + 1) ^ k₂) :
    1 + s₁ + s₂ ≤ (1 + c₁ + c₂) * (n + 1) ^ (k₁ + k₂) := by
  let q := n + 1
  let p := q ^ (k₁ + k₂)
  have hq : 1 ≤ q := by simp [q]
  have hp₁ : q ^ k₁ ≤ p := by
    exact pow_le_pow_right' hq (Nat.le_add_right k₁ k₂)
  have hp₂ : q ^ k₂ ≤ p := by
    exact pow_le_pow_right' hq (Nat.le_add_left k₂ k₁)
  have hs₁' : s₁ ≤ c₁ * p :=
    hs₁.trans (Nat.mul_le_mul_left c₁ hp₁)
  have hs₂' : s₂ ≤ c₂ * p :=
    hs₂.trans (Nat.mul_le_mul_left c₂ hp₂)
  have hp : 1 ≤ p := pow_le_pow_right' hq (Nat.zero_le _)
  calc
    1 + s₁ + s₂ ≤ 1 + c₁ * p + c₂ * p :=
      Nat.add_le_add (Nat.add_le_add_left hs₁' 1) hs₂'
    _ ≤ p + c₁ * p + c₂ * p := by omega
    _ = (1 + c₁ + c₂) * (n + 1) ^ (k₁ + k₂) := by
      simp [p, q, Nat.add_mul, Nat.add_assoc]

theorem InNonuniformTC0.and {L K : List Bool → Prop}
    (hL : InNonuniformTC0 L) (hK : InNonuniformTC0 K) :
    InNonuniformTC0 (fun bits => L bits ∧ K bits) := by
  obtain ⟨d₁, k₁, c₁, hc₁, family₁⟩ := hL
  obtain ⟨d₂, k₂, c₂, hc₂, family₂⟩ := hK
  refine ⟨1 + max d₁ d₂, k₁ + k₂, 1 + c₁ + c₂, by omega, ?_⟩
  intro n
  obtain ⟨C, hCd, hCs, hCe⟩ := family₁ n
  obtain ⟨D, hDd, hDs, hDe⟩ := family₂ n
  refine ⟨and2 C D, ?_, ?_, ?_⟩
  · exact (depth_and2_le C D).trans <|
      Nat.add_le_add_left (max_le_max hCd hDd) 1
  · rw [size_and2]
    exact binary_size_bound n k₁ k₂ c₁ c₂ C.size D.size hCs hDs
  · intro x
    simp only [eval_and2, hCe, hDe]

theorem InNonuniformTC0.or {L K : List Bool → Prop}
    (hL : InNonuniformTC0 L) (hK : InNonuniformTC0 K) :
    InNonuniformTC0 (fun bits => L bits ∨ K bits) := by
  obtain ⟨d₁, k₁, c₁, hc₁, family₁⟩ := hL
  obtain ⟨d₂, k₂, c₂, hc₂, family₂⟩ := hK
  refine ⟨1 + max d₁ d₂, k₁ + k₂, 1 + c₁ + c₂, by omega, ?_⟩
  intro n
  obtain ⟨C, hCd, hCs, hCe⟩ := family₁ n
  obtain ⟨D, hDd, hDs, hDe⟩ := family₂ n
  refine ⟨or2 C D, ?_, ?_, ?_⟩
  · exact (depth_or2_le C D).trans <|
      Nat.add_le_add_left (max_le_max hCd hDd) 1
  · rw [size_or2]
    exact binary_size_bound n k₁ k₂ c₁ c₂ C.size D.size hCs hDs
  · intro x
    simp only [eval_or2, hCe, hDe]

end RV.Extensions
