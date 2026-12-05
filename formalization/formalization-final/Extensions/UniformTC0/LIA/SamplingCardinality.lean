module

public import Extensions.UniformTC0.LIA.CutSampling

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

/-- Sampling uses at most one residue interval plus one bounded neighborhood per cut. -/
theorem card_cutSamples_le (cuts : Finset Int) (m : Int) (hm : 0 < m) :
    (cutSamples cuts m).card ≤ m.toNat + cuts.card * (2 * m.toNat + 1) := by
  unfold cutSamples
  have hIco : (Finset.Ico (0 : Int) m).card = m.toNat := by
    rw [Int.card_Ico]
    simp
  have htoNat : (2 * m + 1).toNat = 2 * m.toNat + 1 := by
    omega
  have hIcc (a : Int) :
      (Finset.Icc (a - m) (a + m)).card = 2 * m.toNat + 1 := by
    rw [Int.card_Icc]
    have hsub : a + m + 1 - (a - m) = 2 * m + 1 := by
      ring
    rw [hsub, htoNat]
  have hbiUnion :
      (cuts.biUnion (fun a => Finset.Icc (a - m) (a + m))).card
        ≤ cuts.card * (2 * m.toNat + 1) := by
    calc
      (cuts.biUnion (fun a => Finset.Icc (a - m) (a + m))).card
          ≤ ∑ a ∈ cuts, (Finset.Icc (a - m) (a + m)).card :=
            Finset.card_biUnion_le
      _ = ∑ a ∈ cuts, (2 * m.toNat + 1) := by
            exact Finset.sum_congr rfl (fun a _ => hIcc a)
      _ = cuts.card * (2 * m.toNat + 1) := by
            simp
  calc
    (Finset.Ico (0 : Int) m ∪
        cuts.biUnion (fun a => Finset.Icc (a - m) (a + m))).card
        ≤ (Finset.Ico (0 : Int) m).card +
            (cuts.biUnion (fun a => Finset.Icc (a - m) (a + m))).card :=
          Finset.card_union_le _ _
    _ ≤ m.toNat + cuts.card * (2 * m.toNat + 1) := by
          apply add_le_add
          · exact le_of_eq hIco
          · exact hbiUnion

/-- Fixed-period sampling preserves a polynomial bound on the number of cuts. -/
theorem card_cutSamples_poly (cuts : Finset Int) (m : Int) (hm : 0 < m)
    (A c k : Nat) (hcuts : cuts.card ≤ c * (A + 1)^k) :
    (cutSamples cuts m).card ≤
      (m.toNat + c * (2 * m.toNat + 1)) * (A + 1)^k := by
  have hpow : 1 ≤ (A + 1)^k := Nat.one_le_pow k (A+1) (by omega)
  calc
    (cutSamples cuts m).card ≤ m.toNat + cuts.card * (2 * m.toNat + 1) :=
      card_cutSamples_le cuts m hm
    _ ≤ m.toNat * (A + 1)^k + (c * (A+1)^k) * (2 * m.toNat + 1) := by
      gcongr
      exact Nat.le_mul_of_pos_right _ hpow
    _ = (m.toNat + c * (2 * m.toNat + 1)) * (A + 1)^k := by ring

end RV.Extensions.UniformTC0.LIA
