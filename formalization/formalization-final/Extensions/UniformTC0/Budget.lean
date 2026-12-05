module

public import Extensions.Route3.Circuits

@[expose] public section

namespace RV.Extensions.UniformTC0

theorem combined_size_bound (L k1 k2 c1 c2 s1 s2 : Nat)
    (h1 : s1 ≤ c1 * (L + 1) ^ k1)
    (h2 : s2 ≤ c2 * (L + 1) ^ k2) :
    1 + s1 + s2 ≤ (1 + c1 + c2) * (L + 1) ^ (k1 + k2) := by
  have hpow1 : 1 ≤ (L + 1) ^ k1 := by
    have hpos : 0 < (L + 1) ^ k1 := pow_pos (by omega) k1
    exact Nat.succ_le_of_lt hpos
  have hpow2 : 1 ≤ (L + 1) ^ k2 := by
    have hpos : 0 < (L + 1) ^ k2 := pow_pos (by omega) k2
    exact Nat.succ_le_of_lt hpos
  rw [pow_add]
  have hA : (L + 1) ^ k1 ≤ (L + 1) ^ k1 * (L + 1) ^ k2 := by
    calc
      (L + 1) ^ k1 = (L + 1) ^ k1 * 1 := by rw [Nat.mul_one]
      _ ≤ (L + 1) ^ k1 * (L + 1) ^ k2 := by gcongr
  have hB : (L + 1) ^ k2 ≤ (L + 1) ^ k1 * (L + 1) ^ k2 := by
    calc
      (L + 1) ^ k2 = 1 * (L + 1) ^ k2 := by rw [Nat.one_mul]
      _ ≤ (L + 1) ^ k1 * (L + 1) ^ k2 := by gcongr
  have hs1 : s1 ≤ c1 * ((L + 1) ^ k1 * (L + 1) ^ k2) := by
    calc
      s1 ≤ c1 * (L + 1) ^ k1 := h1
      _ ≤ c1 * ((L + 1) ^ k1 * (L + 1) ^ k2) := by gcongr
  have hs2 : s2 ≤ c2 * ((L + 1) ^ k1 * (L + 1) ^ k2) := by
    calc
      s2 ≤ c2 * (L + 1) ^ k2 := h2
      _ ≤ c2 * ((L + 1) ^ k1 * (L + 1) ^ k2) := by gcongr
  have hAB : 1 ≤ (L + 1) ^ k1 * (L + 1) ^ k2 := by
    calc
      1 = 1 * 1 := by rw [Nat.one_mul]
      _ ≤ (L + 1) ^ k1 * (L + 1) ^ k2 := by gcongr
  calc
    1 + s1 + s2
        ≤ (L + 1) ^ k1 * (L + 1) ^ k2
            + c1 * ((L + 1) ^ k1 * (L + 1) ^ k2)
            + c2 * ((L + 1) ^ k1 * (L + 1) ^ k2) := by
          exact Nat.add_le_add (Nat.add_le_add hAB hs1) hs2
    _ = (1 + c1 + c2) * ((L + 1) ^ k1 * (L + 1) ^ k2) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]

end RV.Extensions.UniformTC0
