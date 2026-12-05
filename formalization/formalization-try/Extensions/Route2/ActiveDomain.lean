module

public import Extensions.Route2.Encoding

@[expose] public section

namespace RV.Extensions

/-! # Finite support and active-domain bounds -/

/-- The real casts of all rational values stored in positive-arity row
coordinates. Nullary rows contribute the empty coordinate image. -/
noncomputable def RationalInput.dataSupport {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) : Finset ℝ :=
  (Finset.univ : Finset (Fin x.length)).biUnion fun i =>
    (Finset.univ : Finset σ.Rel).biUnion fun r =>
      (Finset.univ : Finset (Fin (x.snapshot i r).length)).biUnion fun row =>
        let b := (x.snapshot i r).get row
        (Finset.univ : Finset (Fin (σ.arity r))).image fun j =>
          ((b j).value : ℝ)

/-- All real values represented by the input: timestamps and row
coordinates. -/
noncomputable def RationalInput.valueSupport {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) : Finset ℝ :=
  (Finset.univ.image fun i : Fin x.length => ((x.time i).value : ℝ)) ∪
    x.dataSupport

@[simp] theorem RationalInput.mem_dataSupport_iff
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n) (z : ℝ) :
    z ∈ x.dataSupport ↔
      ∃ i : Fin x.length, ∃ r : σ.Rel,
        ∃ b ∈ x.snapshot i r, ∃ j : Fin (σ.arity r),
          ((b j).value : ℝ) = z := by
  classical
  simp only [RationalInput.dataSupport, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, r, row, j, hj⟩
    exact ⟨i, r, (x.snapshot i r).get row, List.get_mem _ _, j, hj⟩
  · rintro ⟨i, r, b, hb, j, hbj⟩
    obtain ⟨row, rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i, r, row, j, hbj⟩

@[simp] theorem RationalInput.mem_valueSupport_iff
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n) (z : ℝ) :
    z ∈ x.valueSupport ↔
      (∃ i : Fin x.length, ((x.time i).value : ℝ) = z) ∨
      ∃ i : Fin x.length, ∃ r : σ.Rel,
        ∃ b ∈ x.snapshot i r, ∃ j : Fin (σ.arity r),
          ((b j).value : ℝ) = z := by
  classical
  simp [RationalInput.valueSupport]

/-- The semantic active domain of the constructed event sequence is exactly
the finite support displayed by the rational input. -/
theorem RationalInput.activeDomain_eq_valueSupport
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n) :
    activeDomain x.toEvent = x.valueSupport := by
  classical
  ext z
  rw [mem_activeDomain, x.mem_valueSupport_iff]
  constructor
  · rintro (ht | hd)
    · exact Or.inl ((x.mem_toEvent_times_iff z).mp ht)
    · rw [mem_dataDomain] at hd
      rcases hd with ⟨t, ht, r, a, ha, j, haj⟩
      rcases (x.mem_toEvent_snapshot_iff t r a).mp ha with
        ⟨i, hit, b, hb, hba⟩
      exact Or.inr ⟨i, r, b, hb, j, (congrFun hba j).trans haj⟩
  · rintro (ht | hd)
    · exact Or.inl ((x.mem_toEvent_times_iff z).mpr ht)
    · rcases hd with ⟨i, r, b, hb, j, hbj⟩
      apply Or.inr
      rw [mem_dataDomain]
      let a : Fin (σ.arity r) → ℝ := fun k => ((b k).value : ℝ)
      refine ⟨((x.time i).value : ℝ), ?_, r, a, ?_, j, hbj⟩
      · exact (x.mem_toEvent_times_iff _).mpr ⟨i, rfl⟩
      · exact (x.mem_toEvent_snapshot_at_time_iff i r a).mpr ⟨b, hb, rfl⟩

/-- The number of distinct represented row-coordinate values is bounded by
the total number of positive-arity coordinate positions. Repeated rows only
decrease the left side; every nullary row contributes zero on the right. -/
theorem RationalInput.dataSupport_card_le
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n) :
    x.dataSupport.card ≤
      ∑ i : Fin x.length, ∑ r : σ.Rel,
        (x.snapshot i r).length * σ.arity r := by
  classical
  unfold RationalInput.dataSupport
  refine Finset.card_biUnion_le.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.card_biUnion_le.trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  calc
    ((Finset.univ : Finset (Fin (x.snapshot i r).length)).biUnion fun row =>
        (Finset.univ : Finset (Fin (σ.arity r))).image fun j =>
          (((x.snapshot i r).get row j).value : ℝ)).card
        ≤ ∑ row : Fin (x.snapshot i r).length,
            ((Finset.univ : Finset (Fin (σ.arity r))).image fun j =>
              (((x.snapshot i r).get row j).value : ℝ)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _row : Fin (x.snapshot i r).length, σ.arity r := by
      refine Finset.sum_le_sum fun row _ => ?_
      simpa using
        (Finset.card_image_le :
          ((Finset.univ : Finset (Fin (σ.arity r))).image fun j =>
            (((x.snapshot i r).get row j).value : ℝ)).card ≤
          (Finset.univ : Finset (Fin (σ.arity r))).card)
    _ = (x.snapshot i r).length * σ.arity r := by simp

/-- Explicit cardinality bound for the semantic active domain. The bound is
safe for nullary relations and does not count repeated nullary rows. -/
theorem RationalInput.activeDomain_card_le
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n) :
    (activeDomain x.toEvent).card ≤ x.length +
      ∑ i : Fin x.length, ∑ r : σ.Rel,
        (x.snapshot i r).length * σ.arity r := by
  classical
  rw [x.activeDomain_eq_valueSupport]
  unfold RationalInput.valueSupport
  have ht :
      ((Finset.univ : Finset (Fin x.length)).image fun i =>
        ((x.time i).value : ℝ)).card ≤ x.length := by
    simpa using
      (Finset.card_image_le :
        ((Finset.univ : Finset (Fin x.length)).image fun i =>
          ((x.time i).value : ℝ)).card ≤
        (Finset.univ : Finset (Fin x.length)).card)
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add ht x.dataSupport_card_le)

end RV.Extensions
