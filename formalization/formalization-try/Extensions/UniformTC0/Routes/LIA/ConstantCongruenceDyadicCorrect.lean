module

public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceFamily
public import Extensions.UniformTC0.LIA.CongruenceCircuit

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
open RV.Extensions ThresholdCircuit
open RV.Extensions.UniformTC0.Routes.Arithmetic
open IndexedCongruence

private theorem padded_sum (width pad modulus : Nat) (hm : 0 < modulus)
    (hpad : modulus ≤ 2^pad) (input : Fin width → Bool) :
    (∑ slot : Fin (width * 2^pad),
      if h : slot.val / 2^pad < width ∧ slot.val % 2^pad < 2^(slot.val / 2^pad)%modulus then
        if input ⟨slot.val / 2^pad, h.1⟩ then 1 else 0 else 0) =
      RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input := by
  have heq := Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin width × Fin (2^pad) =>
      if p.2.val < 2^p.1.val % modulus ∧ input p.1 = true then 1 else 0)
    (fun slot : Fin (width * 2^pad) =>
      if h : slot.val / 2^pad < width ∧ slot.val % 2^pad < 2^(slot.val / 2^pad)%modulus then
        if input ⟨slot.val / 2^pad, h.1⟩ then 1 else 0 else 0)
    (by
      rintro ⟨i,c⟩
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]
      have hp : 0 < 2^pad := by positivity
      have hdiv : (c.val + 2^pad * i.val) / 2^pad = i.val := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt c.isLt, zero_add]
      have hmod : (c.val + 2^pad * i.val) % 2^pad = c.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
      simp only [hdiv, hmod, i.isLt, true_and]
      by_cases hc : c.val < 2^i.val % modulus <;>
        by_cases hx : input i = true <;> simp [hc, hx])
  rw [← heq]
  rw [rectangular_replica_sum width (2^pad)
    (fun i : Fin width => 2^i.val % modulus)]
  · rfl
  · intro i
    exact (Nat.mod_lt _ hm).le.trans hpad
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
open RV.Extensions ThresholdCircuit

theorem weighted_eval (width pad modulus cutoff : Nat) (hm : 0 < modulus)
    (hpad : modulus ≤ 2^pad) (input : Fin width → Bool) :
    (weighted width pad modulus cutoff).eval input =
      decide (cutoff ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input) := by
  simp only [weighted, ThresholdCircuit.eval]
  congr 2
  have hs := padded_sum width pad modulus hm hpad input
  rw [← hs]
  apply Finset.sum_congr rfl
  intro slot _
  split
  · simp only [ThresholdCircuit.eval]
    congr 3
  · simp [ThresholdCircuit.eval]

 theorem equal_eval (width pad modulus value : Nat) (hm : 0 < modulus)
    (hpad : modulus ≤ 2^pad) (input : Fin width → Bool) :
    (equalCircuit width pad modulus value).eval input =
      decide (RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input = value) := by
  simp only [equalCircuit, ThresholdCircuit.eval, Fin.sum_univ_two]
  change decide (2 ≤ (if (weighted width pad modulus value).eval input then 1 else 0) +
    (if !(weighted width pad modulus (value+1)).eval input then 1 else 0)) = _
  simp only [weighted_eval width pad modulus value hm hpad,
    weighted_eval width pad modulus (value+1) hm hpad]
  by_cases hlo : value ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input <;>
    by_cases hhi : value+1 ≤ RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input <;>
      simp [hlo, hhi] <;> omega
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
open RV.Extensions ThresholdCircuit

 theorem root_eval_iff (width pad modulus residue : Nat) (hm : 0 < modulus)
    (hpad : modulus ≤ 2^pad) (input : Fin width → Bool) :
    (realize width pad modulus residue (.root)).eval input = true ↔
      RV.Extensions.UniformTC0.LIA.binaryValue input % modulus = residue % modulus := by
  change (ThresholdCircuit.orMany (fun slot : Fin (width * 2^pad + 1) =>
    if slot.val % modulus = residue % modulus then equalCircuit width pad modulus slot.val
    else .const false)).eval input = true ↔ _
  rw [ThresholdCircuit.eval_orMany]
  constructor
  · rintro ⟨slot, hs⟩
    by_cases hr : slot.val % modulus = residue % modulus
    · simp only [hr, ite_true] at hs
      rw [equal_eval width pad modulus slot.val hm hpad input] at hs
      have hv : RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input = slot.val :=
        of_decide_eq_true hs
      rw [← RV.Extensions.UniformTC0.LIA.reducedBinaryValue_mod, hv]
      exact hr
    · simp [hr, ThresholdCircuit.eval] at hs
  · intro hr
    have hsle := RV.Extensions.UniformTC0.LIA.reducedBinaryValue_le_weightSum (m := modulus) input
    have hwle := RV.Extensions.UniformTC0.LIA.congruenceWeight_sum_le (n := width) hm
    have hmP : modulus - 1 ≤ 2^pad := by omega
    have hmul : width * (modulus-1) ≤ width * 2^pad :=
      Nat.mul_le_mul_left width hmP
    have hslt : RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input <
        width * 2^pad + 1 := lt_of_le_of_lt (hsle.trans (hwle.trans hmul)) (by omega)
    let slot : Fin (width * 2^pad + 1) :=
      ⟨RV.Extensions.UniformTC0.LIA.reducedBinaryValue modulus input, hslt⟩
    refine ⟨slot, ?_⟩
    have hres : slot.val % modulus = residue % modulus := by
      dsimp [slot]
      rw [RV.Extensions.UniformTC0.LIA.reducedBinaryValue_mod]
      exact hr
    simp only [hres, ite_true]
    rw [equal_eval width pad modulus slot.val hm hpad input]
    simp [slot]
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic

namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
open RV.Extensions ThresholdCircuit
 theorem weighted_depth_le (width pad modulus cutoff : Nat) :
    (weighted width pad modulus cutoff).depth ≤ 1 := by
  change 1 + Finset.univ.sup (fun slot : Fin (width*2^pad) =>
    (if h : slot.val / 2^pad < width ∧ slot.val % 2^pad < 2^(slot.val / 2^pad)%modulus
      then (.input ⟨slot.val / 2^pad,h.1⟩ : ThresholdCircuit width) else .const false).depth) ≤ 1
  have hs : Finset.univ.sup (fun slot : Fin (width*2^pad) =>
      (if h : slot.val / 2^pad < width ∧ slot.val % 2^pad < 2^(slot.val / 2^pad)%modulus
       then (.input ⟨slot.val / 2^pad,h.1⟩ : ThresholdCircuit width) else .const false).depth) ≤ 0 := by
    apply Finset.sup_le
    intro slot _
    split <;> rfl
  omega
 theorem equal_depth_le (width pad modulus value : Nat) :
    (equalCircuit width pad modulus value).depth ≤ 3 := by
  change 1 + Finset.univ.sup (fun slot : Fin 2 =>
    (if slot.val = 0 then weighted width pad modulus value
     else .neg (weighted width pad modulus (value+1))).depth) ≤ 3
  have hs : Finset.univ.sup (fun slot : Fin 2 =>
      (if slot.val = 0 then weighted width pad modulus value
       else .neg (weighted width pad modulus (value+1))).depth) ≤ 2 := by
    apply Finset.sup_le
    intro slot _
    by_cases h : slot.val = 0
    · simp only [h, ite_true]
      exact (weighted_depth_le _ _ _ _).trans (by omega)
    · simp only [h, ite_false, ThresholdCircuit.depth]
      exact Nat.add_le_add_left (weighted_depth_le _ _ _ _) 1
  omega
 theorem root_depth_le (width pad modulus residue : Nat) :
    (realize width pad modulus residue (.root)).depth ≤ 4 := by
  change 1 + Finset.univ.sup (fun slot : Fin (width*2^pad+1) =>
    (if slot.val % modulus = residue % modulus then equalCircuit width pad modulus slot.val
     else .const false).depth) ≤ 4
  have hs : Finset.univ.sup (fun slot : Fin (width*2^pad+1) =>
      (if slot.val % modulus = residue % modulus then equalCircuit width pad modulus slot.val
       else .const false).depth) ≤ 3 := by
    apply Finset.sup_le
    intro slot _
    split
    · exact equal_depth_le _ _ _ _
    · simp [ThresholdCircuit.depth]
  omega
 theorem weighted_size (width pad modulus cutoff : Nat) :
    (weighted width pad modulus cutoff).size = 1 + width*2^pad := by
  simp only [weighted, ThresholdCircuit.size]
  congr 1
  calc
    (∑ slot : Fin (width*2^pad),
      (if h : slot.val / 2^pad < width ∧ slot.val % 2^pad < 2^(slot.val / 2^pad)%modulus
       then (.input ⟨slot.val / 2^pad,h.1⟩ : ThresholdCircuit width) else .const false).size) =
        ∑ _slot : Fin (width*2^pad), 1 := by
          apply Finset.sum_congr rfl
          intro slot _
          split <;> rfl
    _ = width*2^pad := by simp
 theorem equal_size (width pad modulus value : Nat) :
    (equalCircuit width pad modulus value).size = 2*(width*2^pad)+4 := by
  simp only [equalCircuit, ThresholdCircuit.size, Fin.sum_univ_two]
  have h0 : ((0 : Fin 2).val) = 0 := rfl
  have h1 : ((1 : Fin 2).val) = 1 := rfl
  rw [h0, h1]
  simp only [ite_true, one_ne_zero, ite_false, ThresholdCircuit.size]
  rw [weighted_size, weighted_size]
  omega
 theorem root_size_le (width pad modulus residue : Nat) :
    (realize width pad modulus residue (.root)).size ≤
      1 + (width*2^pad+1) * (2*(width*2^pad)+4) := by
  change 1 + ∑ slot : Fin (width*2^pad+1),
    (if slot.val % modulus = residue % modulus then equalCircuit width pad modulus slot.val
     else .const false).size ≤ _
  have hs : (∑ slot : Fin (width*2^pad+1),
      (if slot.val % modulus = residue % modulus then equalCircuit width pad modulus slot.val
       else .const false).size) ≤
      ∑ _slot : Fin (width*2^pad+1), (2*(width*2^pad)+4) := by
    apply Finset.sum_le_sum
    intro slot _
    split
    · rw [equal_size]
    · simp [ThresholdCircuit.size]
  simpa [Nat.add_le_add_iff_left] using hs
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
