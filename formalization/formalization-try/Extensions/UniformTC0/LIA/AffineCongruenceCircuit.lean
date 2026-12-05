module

public import Extensions.UniformTC0.LIA.SignedCongruence
public import Extensions.UniformTC0.LIA.Syntax

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions RV.Extensions.ThresholdCircuit

noncomputable section

attribute [local instance] Classical.propDecidable

namespace Affine

theorem eval_mod_congr {V : Type u} (p : Affine V) (m : Int)
    (ν μ : V → Int) (h : ∀ v, ν v % m = μ v % m) :
    p.eval ν % m = p.eval μ % m := by
  induction p with
  | const z => rfl
  | var v => exact h v
  | add p q ihp ihq => exact Int.ModEq.add ihp ihq
  | neg p ih => exact Int.ModEq.neg ih
  | smul c p ih => exact Int.ModEq.mul (Int.ModEq.refl c) ih

end Affine

namespace Congruence

theorem eval_iff_of_modEq {V : Type u} (c : Congruence V)
    (ν μ : V → Int) (h : ∀ v, ν v % (c.modulus : Int) = μ v % (c.modulus : Int)) :
    c.eval ν ↔ c.eval μ := by
  have he := Int.ModEq.sub (Affine.eval_mod_congr c.term _ ν μ h)
    (Int.ModEq.refl c.residue)
  change (c.modulus : Int) ∣ c.term.eval ν - c.residue ↔
    (c.modulus : Int) ∣ c.term.eval μ - c.residue
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  exact Iff.of_eq (congrArg (fun z : Int => z = 0) he)

end Congruence

/-- Enumerate only the fixed residue vector, not the unbounded input values. -/
def affineCongruenceCircuit {v w : Nat} (b : Nat) (c : Congruence (Fin v))
    (wire : Fin v → Fin (b + 1) → Fin w) : ThresholdCircuit w :=
  orMany (fun j : Fin (Fintype.card (Fin v → Fin c.modulus)) =>
    let residues := (Fintype.equivFin (Fin v → Fin c.modulus)).symm j
    and2 (.const (decide (c.eval (fun i => (residues i : Nat)))))
      (andMany (fun i : Fin v =>
        ThresholdCircuit.rename (wire i)
          (signedCongruenceCircuit b c.modulus (residues i)))))

theorem eval_affineCongruenceCircuit {v w b : Nat} (c : Congruence (Fin v))
    (wire : Fin v → Fin (b + 1) → Fin w) (input : Fin w → Bool) :
    (affineCongruenceCircuit b c wire).eval input = true ↔
      c.eval (fun i => signedMagnitudeValue (fun j => input (wire i j))) := by
  let ν : Fin v → Int := fun i => signedMagnitudeValue (fun j => input (wire i j))
  have hc : (0 : Int) < c.modulus := by exact_mod_cast c.positive
  have hbranch : ∀ (r : Fin v → Fin c.modulus),
      (∀ i, (ThresholdCircuit.rename (wire i)
        (signedCongruenceCircuit b c.modulus (r i))).eval input = true) ↔
      (∀ i, ν i % (c.modulus : Int) = (r i : Nat)) := by
    intro r
    simp only [ThresholdCircuit.eval_rename,
      eval_signedCongruenceCircuit_int c.positive, SignedMagnitudeIntCongruence]
    apply forall_congr'
    intro i
    rw [Int.emod_eq_of_lt (a := ((r i : Nat) : Int)) (by omega) (by exact_mod_cast (r i).isLt)]
  unfold affineCongruenceCircuit
  simp only [eval_orMany, eval_and2, ThresholdCircuit.eval, decide_eq_true_eq,
    eval_andMany]
  constructor
  · rintro ⟨j, hj, he⟩
    let r := (Fintype.equivFin (Fin v → Fin c.modulus)).symm j
    have hr := (hbranch r).mp he
    apply (c.eval_iff_of_modEq ν (fun i => (r i : Nat)) ?_).mpr hj
    intro i
    rw [Int.emod_eq_of_lt (a := ((r i : Nat) : Int)) (by omega) (by exact_mod_cast (r i).isLt)]
    exact hr i
  · intro h
    let r : Fin v → Fin c.modulus := fun i =>
      ⟨(ν i % (c.modulus : Int)).toNat, by
        have h₀ := Int.emod_nonneg (ν i) (ne_of_gt hc)
        have h₁ := Int.emod_lt_of_pos (ν i) hc
        omega⟩
    have hr : ∀ i, ν i % (c.modulus : Int) = (r i : Nat) := by
      intro i
      dsimp [r]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hc))]
    refine ⟨(Fintype.equivFin (Fin v → Fin c.modulus)) r, ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply]
      apply (c.eval_iff_of_modEq ν (fun i => (r i : Nat)) ?_).mp h
      intro i
      rw [Int.emod_eq_of_lt (a := ((r i : Nat) : Int)) (by omega) (by exact_mod_cast (r i).isLt)]
      exact hr i
    · simp only [Equiv.symm_apply_apply]
      exact (hbranch r).mpr hr

/-- The number of residue branches depends only on the fixed formula. -/
def affineCongruenceSizeCoefficient {v : Nat} (c : Congruence (Fin v)) : Nat :=
  1 + Fintype.card (Fin v → Fin c.modulus) *
    (3 + v * (8 + 2 * (1 + c.modulus * (4 + 2 * c.modulus))))

theorem depth_affineCongruenceCircuit_le {v w : Nat} (b : Nat)
    (c : Congruence (Fin v)) (wire : Fin v → Fin (b + 1) → Fin w) :
    (affineCongruenceCircuit b c wire).depth ≤ 9 := by
  unfold affineCongruenceCircuit
  rw [depth_orMany]
  dsimp only
  suffices Finset.univ.sup (fun j : Fin (Fintype.card (Fin v → Fin c.modulus)) =>
      (and2 (.const (decide (c.eval (fun i =>
        ((Fintype.equivFin (Fin v → Fin c.modulus)).symm j i : Nat)))))
        (andMany (fun i : Fin v => ThresholdCircuit.rename (wire i)
          (signedCongruenceCircuit b c.modulus
            ((Fintype.equivFin (Fin v → Fin c.modulus)).symm j i))))).depth) ≤ 8 by omega
  apply Finset.sup_le
  intro j _
  apply (depth_and2_le _ _).trans
  have ha : (andMany (fun i : Fin v => ThresholdCircuit.rename (wire i)
      (signedCongruenceCircuit b c.modulus
        ((Fintype.equivFin (Fin v → Fin c.modulus)).symm j i)))).depth ≤ 7 := by
    rw [depth_andMany]
    have hsup : Finset.univ.sup (fun i : Fin v =>
        (ThresholdCircuit.rename (wire i) (signedCongruenceCircuit b c.modulus
          ((Fintype.equivFin (Fin v → Fin c.modulus)).symm j i))).depth) ≤ 6 := by
      apply Finset.sup_le
      intro i _
      simpa using depth_signedCongruenceCircuit_le b c.modulus
        ((Fintype.equivFin (Fin v → Fin c.modulus)).symm j i)
    omega
  simp only [ThresholdCircuit.depth]
  omega

theorem size_affineCongruenceCircuit_poly {v w : Nat} (b : Nat)
    (c : Congruence (Fin v)) (wire : Fin v → Fin (b + 1) → Fin w) :
    (affineCongruenceCircuit b c wire).size ≤
      affineCongruenceSizeCoefficient c * (b + 1) ^ 2 := by
  let A := 8 + 2 * (1 + c.modulus * (4 + 2 * c.modulus))
  let Q := (b + 1) ^ 2
  have hQ : 1 ≤ Q := by
    have hp : 0 < (b + 1) ^ 2 := pow_pos (by omega) 2
    omega
  have hchild : ∀ r : Fin v → Fin c.modulus,
      (and2 (.const (decide (c.eval (fun i => (r i : Nat)))))
        (andMany (fun i : Fin v => ThresholdCircuit.rename (wire i)
          (signedCongruenceCircuit b c.modulus (r i))))).size ≤
        (3 + v * A) * Q := by
    intro r
    rw [size_and2, size_andMany]
    simp only [ThresholdCircuit.size, ThresholdCircuit.size_rename]
    have hs : (∑ i : Fin v, (signedCongruenceCircuit b c.modulus (r i)).size)
        ≤ v * (A * Q) := by
      calc
        _ ≤ ∑ _i : Fin v, A * Q := by
          apply Finset.sum_le_sum
          intro i _
          exact size_signedCongruenceCircuit_poly b c.modulus (r i) c.positive
        _ = _ := by simp
    calc
      1 + 1 + (1 + ∑ i : Fin v, (signedCongruenceCircuit b c.modulus (r i)).size)
        ≤ 3 * Q + v * (A * Q) := by omega
      _ = (3 + v * A) * Q := by ring
  unfold affineCongruenceCircuit
  rw [size_orMany]
  calc
    _ ≤ 1 + ∑ _j : Fin (Fintype.card (Fin v → Fin c.modulus)), (3 + v * A) * Q := by
      gcongr with j
      exact hchild _
    _ = 1 + Fintype.card (Fin v → Fin c.modulus) * ((3 + v * A) * Q) := by simp
    _ ≤ (1 + Fintype.card (Fin v → Fin c.modulus) * (3 + v * A)) * Q := by
      nlinarith
    _ = _ := rfl

end
end RV.Extensions.UniformTC0.LIA
