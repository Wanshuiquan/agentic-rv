module

public import Extensions.UniformTC0.LIA.CongruenceCircuit

@[expose] public section

/-!
# Signed-magnitude congruence circuits

A sign bit gates two natural fixed-modulus congruence circuits.  Magnitude bits
remain little endian.  The negative branch tests the additive inverse of the
target residue.
-/

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions
open RV.Extensions.ThresholdCircuit

noncomputable section

/-- The canonical natural representative of the negative of `residue`. -/
def negativeResidue (modulus residue : Nat) : Nat :=
  Int.toNat ((-(residue : Int)) % (modulus : Int))

/-- Negating both sides reverses a signed congruence. -/
theorem neg_emod_eq_iff (x r m : Int) :
    (-x) % m = r % m ↔ x % m = (-r) % m := by
  change -x ≡ r [ZMOD m] ↔ x ≡ -r [ZMOD m]
  constructor
  · intro h
    simpa only [neg_neg] using Int.ModEq.neg h
  · intro h
    simpa only [neg_neg] using Int.ModEq.neg h

/-- Natural remainder agrees with integer Euclidean remainder after casting. -/
theorem natCast_emod_eq (x m : Nat) :
    ((x % m : Nat) : Int) = (x : Int) % (m : Int) := by
  exact Int.natCast_emod x m

/-- The stored natural negative residue denotes the intended integer residue. -/
theorem negativeResidue_cast (modulus residue : Nat) (hm : 0 < modulus) :
    (negativeResidue modulus residue : Int) =
      (-(residue : Int)) % (modulus : Int) := by
  unfold negativeResidue
  rw [Int.toNat_of_nonneg]
  exact Int.emod_nonneg _ (by omega)

/-- Natural residue equality is exactly integer residue equality. -/
theorem nat_mod_eq_iff_int_emod (x r m : Nat) :
    x % m = r % m ↔
      (x : Int) % (m : Int) = (r : Int) % (m : Int) := by
  rw [← natCast_emod_eq, ← natCast_emod_eq]
  norm_cast

/-- The negative natural branch is the integer residue of the negated target. -/
theorem nat_mod_eq_negativeResidue_iff (x modulus residue : Nat)
    (hm : 0 < modulus) :
    x % modulus = negativeResidue modulus residue % modulus ↔
      (x : Int) % (modulus : Int) =
        (-(residue : Int)) % (modulus : Int) := by
  rw [nat_mod_eq_iff_int_emod, negativeResidue_cast modulus residue hm,
    Int.emod_emod]

/-- Feed the magnitude circuit from inputs following the leading sign bit. -/
def magnitudeCongruenceCircuit (n modulus residue : Nat) :
    ThresholdCircuit (n + 1) :=
  ThresholdCircuit.rename Fin.succ (congruenceCircuit n modulus residue)

@[simp] theorem eval_magnitudeCongruenceCircuit {n modulus residue : Nat}
    (x : Fin (n + 1) → Bool) :
    (magnitudeCongruenceCircuit n modulus residue).eval x = true ↔
      binaryValue (fun i : Fin n => x i.succ) % modulus = residue % modulus := by
  simp [magnitudeCongruenceCircuit]

/-- The first bit is the sign (`true` means negative); the remaining `n` bits
are the magnitude. -/
def signedCongruenceCircuit (n modulus residue : Nat) :
    ThresholdCircuit (n + 1) :=
  or2
    (and2 (.neg (.input 0))
      (magnitudeCongruenceCircuit n modulus residue))
    (and2 (.input 0)
      (magnitudeCongruenceCircuit n modulus (negativeResidue modulus residue)))

/-- Branch semantics for a signed-magnitude congruence test. -/
def SignedMagnitudeCongruence {n : Nat} (modulus residue : Nat)
    (x : Fin (n + 1) → Bool) : Prop :=
  if x 0 then
    binaryValue (fun i : Fin n => x i.succ) % modulus =
      negativeResidue modulus residue % modulus
  else
    binaryValue (fun i : Fin n => x i.succ) % modulus = residue % modulus

@[simp] theorem eval_signedCongruenceCircuit {n modulus residue : Nat}
    (x : Fin (n + 1) → Bool) :
    (signedCongruenceCircuit n modulus residue).eval x = true ↔
      SignedMagnitudeCongruence modulus residue x := by
  cases hs : x 0 <;>
    simp [signedCongruenceCircuit, SignedMagnitudeCongruence,
      ThresholdCircuit.eval, hs]

/-- The integer represented by a sign bit and magnitude bits. -/
def signedMagnitudeValue {n : Nat} (x : Fin (n + 1) → Bool) : Int :=
  if x 0 then -(binaryValue (fun i : Fin n => x i.succ) : Int)
  else (binaryValue (fun i : Fin n => x i.succ) : Int)

/-- Genuine integer congruence semantics for the signed-magnitude input. -/
def SignedMagnitudeIntCongruence {n : Nat} (modulus residue : Nat)
    (x : Fin (n + 1) → Bool) : Prop :=
  signedMagnitudeValue x % (modulus : Int) =
    (residue : Int) % (modulus : Int)

/-- The branch semantics is equivalent to genuine integer congruence. -/
theorem signedMagnitudeCongruence_iff_int {n modulus residue : Nat}
    (hm : 0 < modulus) (x : Fin (n + 1) → Bool) :
    SignedMagnitudeCongruence modulus residue x ↔
      SignedMagnitudeIntCongruence modulus residue x := by
  cases hs : x 0
  · simp only [SignedMagnitudeCongruence, signedMagnitudeValue,
      SignedMagnitudeIntCongruence, hs, Bool.false_eq_true, ↓reduceIte]
    exact nat_mod_eq_iff_int_emod _ _ _
  · simp only [SignedMagnitudeCongruence, signedMagnitudeValue,
      SignedMagnitudeIntCongruence, hs, ↓reduceIte]
    rw [nat_mod_eq_negativeResidue_iff _ modulus residue hm]
    exact (neg_emod_eq_iff
      (binaryValue (fun i : Fin n => x i.succ)) residue modulus).symm

/-- Thus the concrete sign-gated circuit decides integer congruence. -/
theorem eval_signedCongruenceCircuit_int {n modulus residue : Nat}
    (hm : 0 < modulus) (x : Fin (n + 1) → Bool) :
    (signedCongruenceCircuit n modulus residue).eval x = true ↔
      SignedMagnitudeIntCongruence modulus residue x := by
  rw [eval_signedCongruenceCircuit,
    signedMagnitudeCongruence_iff_int hm x]

/-- Divisibility form matching the LIA congruence syntax. -/
theorem signedMagnitudeIntCongruence_iff_dvd {n modulus residue : Nat}
    (x : Fin (n + 1) → Bool) :
    SignedMagnitudeIntCongruence modulus residue x ↔
      (modulus : Int) ∣ signedMagnitudeValue x - (residue : Int) := by
  unfold SignedMagnitudeIntCongruence
  rw [Int.dvd_iff_emod_eq_zero,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero]

@[simp] theorem size_magnitudeCongruenceCircuit (n modulus residue : Nat) :
    (magnitudeCongruenceCircuit n modulus residue).size =
      (congruenceCircuit n modulus residue).size := by
  simp [magnitudeCongruenceCircuit]

/-- The sign dispatch adds only six formula nodes. -/
theorem size_signedCongruenceCircuit (n modulus residue : Nat) :
    (signedCongruenceCircuit n modulus residue).size =
      6 + (congruenceCircuit n modulus residue).size +
        (congruenceCircuit n modulus (negativeResidue modulus residue)).size := by
  simp [signedCongruenceCircuit, size_or2, size_and2,
    ThresholdCircuit.size]
  omega

/-- The signed circuit retains constant depth. -/
theorem depth_signedCongruenceCircuit_le (n modulus residue : Nat) :
    (signedCongruenceCircuit n modulus residue).depth ≤ 6 := by
  unfold signedCongruenceCircuit
  refine (depth_or2_le _ _).trans ?_
  have hpos : (magnitudeCongruenceCircuit n modulus residue).depth ≤ 4 := by
    simpa [magnitudeCongruenceCircuit] using
      depth_congruenceCircuit_le n modulus residue
  have hneg :
      (magnitudeCongruenceCircuit n modulus
        (negativeResidue modulus residue)).depth ≤ 4 := by
    simpa [magnitudeCongruenceCircuit] using
      depth_congruenceCircuit_le n modulus (negativeResidue modulus residue)
  have hleft := depth_and2_le
    (.neg (.input (0 : Fin (n + 1))))
    (magnitudeCongruenceCircuit n modulus residue)
  have hright := depth_and2_le
    (.input (0 : Fin (n + 1)))
    (magnitudeCongruenceCircuit n modulus (negativeResidue modulus residue))
  simp only [ThresholdCircuit.depth] at hleft hright
  omega

/-- For fixed positive modulus, sign dispatch preserves a quadratic bound. -/
theorem size_signedCongruenceCircuit_poly (n modulus residue : Nat)
    (hm : 0 < modulus) :
    (signedCongruenceCircuit n modulus residue).size ≤
      (8 + 2 * (1 + modulus * (4 + 2 * modulus))) * (n + 1) ^ 2 := by
  rw [size_signedCongruenceCircuit]
  have hpos := size_congruenceCircuit_poly n modulus residue hm
  have hneg := size_congruenceCircuit_poly n modulus
    (negativeResidue modulus residue) hm
  have hone : 1 ≤ (n + 1) ^ 2 := by
    have hp : 0 < (n + 1) ^ 2 := pow_pos (by omega) 2
    omega
  let q := (n + 1) ^ 2
  let a := 1 + modulus * (4 + 2 * modulus)
  have hsix : 6 ≤ 8 * q := by
    dsimp [q]
    omega
  calc
    6 + (congruenceCircuit n modulus residue).size +
        (congruenceCircuit n modulus (negativeResidue modulus residue)).size ≤
      6 + a * q + a * q := by
        dsimp [a, q]
        omega
    _ ≤ 8 * q + a * q + a * q := by omega
    _ = (8 + 2 * a) * q := by ring

end

end RV.Extensions.UniformTC0.LIA

