module

public import Extensions.Structured.Wires

@[expose] public section

namespace RV.Extensions.Structured

namespace FixedInput

theorem ratWidth_monotone : Monotone ratWidth := by
  intro N M h
  simp only [ratWidth]
  omega

theorem rowWidth_monotone (σ : Vocabulary) (r : σ.Rel) :
    Monotone (fun N => rowWidth (σ := σ) N r) := by
  intro N M h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (ratWidth_monotone h)) 1

theorem timeWidth_monotone (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Monotone (timeWidth order) := by
  intro N M h
  unfold timeWidth
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (ratWidth_monotone h) 1
  · apply Finset.sum_le_sum
    intro r _
    exact Nat.mul_le_mul h (rowWidth_monotone σ (order r) h)

/-- The query field alone makes width strictly increase; all other fields are monotone. -/
theorem encodedWidth_strictMono (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) :
    StrictMono (encodedWidth order n) := by
  intro N M h
  have ht := Nat.mul_le_mul h.le (timeWidth_monotone σ order h.le)
  have hv := Nat.mul_le_mul_left n (ratWidth_monotone h.le)
  unfold encodedWidth
  omega

end FixedInput

/-- The actual circuit input width determines its capacity uniquely. -/
theorem wire_card_strictMono (σ : Vocabulary) (n : Nat) :
    StrictMono (fun N => Fintype.card (Wire σ n N)) := by
  let order : Fin (Fintype.card σ.Rel) ≃ σ.Rel := (Fintype.equivFin σ.Rel).symm
  intro N M h
  change Fintype.card (Wire σ n N) < Fintype.card (Wire σ n M)
  rw [wire_card_eq_encodedWidth σ order n N,wire_card_eq_encodedWidth σ order n M]
  exact FixedInput.encodedWidth_strictMono σ order n h

theorem wire_card_injective (σ : Vocabulary) (n : Nat) :
    Function.Injective (fun N => Fintype.card (Wire σ n N)) :=
  (wire_card_strictMono σ n).injective

@[simp] theorem wire_card_eq_iff (σ : Vocabulary) (n N M : Nat) :
    Fintype.card (Wire σ n N) = Fintype.card (Wire σ n M) ↔ N = M :=
  (wire_card_injective σ n).eq_iff

/-- Any length that is represented has exactly one capacity. -/
theorem existsUnique_capacity_iff (σ : Vocabulary) (n length : Nat) :
    (∃! N, Fintype.card (Wire σ n N) = length) ↔
      ∃ N, Fintype.card (Wire σ n N) = length := by
  constructor
  · exact ExistsUnique.exists
  · rintro ⟨N,hN⟩
    refine ⟨N,hN,?_⟩
    intro M hM
    exact wire_card_injective σ n (hM.trans hN.symm)

/-- Polynomial bounds in capacity are also bounds in actual serialized bit length. -/
theorem capacity_le_wire_card (σ : Vocabulary) (n N : Nat) :
    N ≤ Fintype.card (Wire σ n N) := by
  let order : Fin (Fintype.card σ.Rel) ≃ σ.Rel := (Fintype.equivFin σ.Rel).symm
  rw [wire_card_eq_encodedWidth σ order n N]
  unfold FixedInput.encodedWidth
  omega

end RV.Extensions.Structured
