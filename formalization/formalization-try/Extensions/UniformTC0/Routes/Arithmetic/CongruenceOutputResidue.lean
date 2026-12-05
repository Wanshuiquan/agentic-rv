module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceEdgeCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform

theorem output_residue_iff (base bound m residue g : Nat) (hm : 0 < m) :
    (base ≤ g ∧ g < base + 4*(bound+1) ∧ g%(4*m)=(base+4*(residue%m)+3)%(4*m))
      ↔ ∃ v : Fin (bound+1), v.val % m = residue % m ∧ g=base+4*v.val+3 := by
  constructor
  · rintro ⟨hbg, hgu, hmod⟩
    have hmod' : g ≡ base + 4 * (residue % m) + 3 [MOD 4 * m] := by
      simpa [Nat.ModEq] using hmod
    have h4mod : g ≡ base + 4 * (residue % m) + 3 [MOD 4] := by
      first
      | exact Nat.ModEq.of_dvd (show 4 ∣ 4 * m by exact ⟨m, rfl⟩) hmod'
      | exact Nat.ModEq.of_dvd hmod' (show 4 ∣ 4 * m by exact ⟨m, rfl⟩)
    have hzero : 4 * (residue % m) ≡ 0 [MOD 4] := by
      simp [Nat.ModEq]
    have hright : base + 4 * (residue % m) + 3 ≡ base + 3 [MOD 4] := by
      have h := ((Nat.ModEq.refl base).add hzero).add (Nat.ModEq.refl 3)
      simpa using h
    have h4 : g ≡ base + 3 [MOD 4] := h4mod.trans hright
    have htmp : base + (g - base) ≡ base + 3 [MOD 4] := by
      simpa [Nat.ModEq, Nat.add_sub_of_le hbg] using h4
    have hd : g - base ≡ 3 [MOD 4] := by
      first
      | exact Nat.ModEq.add_left_cancel' base htmp
      | exact (Nat.ModEq.add_left_cancel' base).mp htmp
      | exact Nat.ModEq.add_left_cancel' htmp base
    have hdmod : (g - base) % 4 = 3 := by
      simpa [Nat.ModEq] using hd
    let v := (g - base) / 4
    have hvlt : v < bound + 1 := by
      dsimp [v]
      omega
    have hv_eq : g = base + 4 * v + 3 := by
      dsimp [v]
      omega
    have hcong : base + 4 * v + 3 ≡ base + 4 * (residue % m) + 3 [MOD 4 * m] := by
      simpa [hv_eq] using hmod'
    have hcong_base :
        base + (4 * v + 3) ≡ base + (4 * (residue % m) + 3) [MOD 4 * m] := by
      simpa [Nat.add_assoc] using hcong
    have hcancel_base : 4 * v + 3 ≡ 4 * (residue % m) + 3 [MOD 4 * m] := by
      first
      | exact Nat.ModEq.add_left_cancel' base hcong_base
      | exact (Nat.ModEq.add_left_cancel' base).mp hcong_base
      | exact Nat.ModEq.add_left_cancel' hcong_base base
    have hcancel_base_left :
        3 + (4 * v) ≡ 3 + (4 * (residue % m)) [MOD 4 * m] := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcancel_base
    have hcancel3 : 4 * v ≡ 4 * (residue % m) [MOD 4 * m] := by
      first
      | exact Nat.ModEq.add_left_cancel' 3 hcancel_base_left
      | exact (Nat.ModEq.add_left_cancel' 3).mp hcancel_base_left
      | exact Nat.ModEq.add_left_cancel' hcancel_base_left 3
    have hme : v ≡ residue % m [MOD m] :=
      Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0) hcancel3
    have hvm : v % m = residue % m := by
      rw [Nat.ModEq] at hme
      simpa [Nat.mod_mod] using hme
    exact ⟨⟨v, hvlt⟩, hvm, hv_eq⟩
  · rintro ⟨v, hvmod, hg⟩
    subst g
    have hvlt : v.val < bound + 1 := v.isLt
    refine ⟨by omega, ?_, ?_⟩
    · omega
    · have hvME : v.val ≡ residue % m [MOD m] := by
        rw [Nat.ModEq]
        simpa [Nat.mod_mod] using hvmod
      have h4 : 4 * v.val ≡ 4 * (residue % m) [MOD 4 * m] :=
        Nat.ModEq.mul_left' 4 hvME
      have hcong :
          base + 4 * v.val + 3 ≡ base + 4 * (residue % m) + 3 [MOD 4 * m] := by
        have h := ((Nat.ModEq.refl base).add h4).add (Nat.ModEq.refl 3)
        simpa using h
      simpa [Nat.ModEq] using hcong

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
