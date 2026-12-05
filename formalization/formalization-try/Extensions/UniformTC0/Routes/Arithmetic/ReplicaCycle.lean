module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaPredicates

theorem replica_cycle_iff (m p n g a r k : Nat) (hm : 0 < m) (hp : 0 < p) (hr : r < p) :
    (n + m*a + k ≤ g ∧ ((m*p-1)*n+g) % (m*p) = (k+m*(a+r)) % (m*p)) ↔
    ∃ i : Nat, a ≤ i ∧ g = n+m*i+k ∧ (i-a)%p=r := by
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hstep : (m * p - 1) * n + n = (m * p) * n := by
    calc
      (m * p - 1) * n + n = (m * p - 1) * n + 1 * n := by rw [one_mul]
      _ = ((m * p - 1) + 1) * n := by rw [← Nat.add_mul]
      _ = (m * p) * n := by
        rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hmp)]
  have hMn : (m * p) * n ≡ 0 [MOD m * p] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact ⟨n, rfl⟩
  constructor
  · rintro ⟨hle, hmod_eq⟩
    let t := g - n - k
    have hnk : n + k ≤ g := by omega
    have hg : g = n + k + t := by
      dsimp [t]
      omega
    have htge : m * a ≤ t := by
      dsimp [t]
      omega
    have hL : (m * p - 1) * n + g = (m * p) * n + (k + t) := by
      calc
        (m * p - 1) * n + g = (m * p - 1) * n + (n + k + t) := by rw [hg]
        _ = ((m * p - 1) * n + n) + (k + t) := by ac_rfl
        _ = (m * p) * n + (k + t) := by rw [hstep]
    have hmod : (m * p - 1) * n + g ≡ k + m * (a + r) [MOD m * p] := by
      simpa only [Nat.ModEq] using hmod_eq
    have hmod1 : (m * p) * n + (k + t) ≡ k + m * (a + r) [MOD m * p] := by
      simpa [hL] using hmod
    have hA : (m * p) * n + (k + t) ≡ k + t [MOD m * p] := by
      have hrefl : k + t ≡ k + t [MOD m * p] := by rfl
      simpa using (Nat.ModEq.add hMn hrefl)
    have hkt : k + t ≡ k + m * (a + r) [MOD m * p] := by
      exact (hmod1.symm.trans hA).symm
    have htmod : t ≡ m * (a + r) [MOD m * p] :=
      Nat.ModEq.add_left_cancel' k hkt
    have htm : t ≡ m * (a + r) [MOD m] :=
      Nat.ModEq.of_dvd ⟨p, rfl⟩ htmod
    have hright0 : m * (a + r) ≡ 0 [MOD m] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨a + r, rfl⟩
    have hmt0 : t ≡ 0 [MOD m] := htm.trans hright0
    have hmt : m ∣ t := Nat.modEq_zero_iff_dvd.mp hmt0
    rcases hmt with ⟨i, hi⟩
    have htmod' : m * i ≡ m * (a + r) [MOD m * p] := by
      rw [hi] at htmod
      exact htmod
    have hi_mod : i ≡ a + r [MOD p] :=
      Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hm) htmod'
    have hai : a ≤ i := by
      have hmai : m * a ≤ m * i := by
        simpa [hi] using htge
      exact Nat.le_of_mul_le_mul_left hmai hm
    have hsubmod : i - a ≡ r [MOD p] := by
      have htmp : a + (i - a) ≡ a + r [MOD p] := by
        rw [Nat.add_sub_of_le hai]
        exact hi_mod
      exact Nat.ModEq.add_left_cancel' a htmp
    have hres : (i - a) % p = r := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hsubmod
    refine ⟨i, hai, ?_, hres⟩
    rw [hg, hi]
    ac_rfl
  · rintro ⟨i, hai, hg, hres⟩
    constructor
    · have hmul : m * a ≤ m * i := Nat.mul_le_mul_left m hai
      rw [hg]
      omega
    · have hsubmod : i - a ≡ r [MOD p] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hres
      have hi_mod : i ≡ a + r [MOD p] := by
        have h : a + (i - a) ≡ a + r [MOD p] := by
          have hrefl : a ≡ a [MOD p] := by rfl
          exact Nat.ModEq.add hrefl hsubmod
        simpa [Nat.add_sub_of_le hai] using h
      have hmi : m * i ≡ m * (a + r) [MOD m * p] :=
        Nat.ModEq.mul_left' m hi_mod
      have hkmi : k + m * i ≡ k + m * (a + r) [MOD m * p] := by
        have hrefl : k ≡ k [MOD m * p] := by rfl
        exact Nat.ModEq.add hrefl hmi
      have hsum : (m * p) * n + (k + m * i) ≡
          0 + (k + m * (a + r)) [MOD m * p] :=
        Nat.ModEq.add hMn hkmi
      have hcong : (m * p) * n + (k + m * i) ≡
          k + m * (a + r) [MOD m * p] := by
        simpa using hsum
      have hL : (m * p - 1) * n + g = (m * p) * n + (k + m * i) := by
        rw [hg]
        calc
          (m * p - 1) * n + (n + m * i + k) =
              ((m * p - 1) * n + n) + (m * i + k) := by ac_rfl
          _ = (m * p) * n + (m * i + k) := by rw [hstep]
          _ = (m * p) * n + (k + m * i) := by ac_rfl
      have hfinal : (m * p - 1) * n + g ≡ k + m * (a + r) [MOD m * p] := by
        rw [hL]
        exact hcong
      simpa only [Nat.ModEq] using hfinal

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceReplicaPredicates
