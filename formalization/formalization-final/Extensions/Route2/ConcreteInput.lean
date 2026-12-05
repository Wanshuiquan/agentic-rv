module

public import Extensions.Targets

@[expose] public section

namespace RV.Extensions

/-! # Concrete rational-input semantics

These lemmas expose the exact finite objects represented by `RationalInput`.
They are semantic bridge facts; they do not assume a parser or a circuit
implementation.
-/

@[simp] theorem BinaryRat.real_cast_value_eq_iff (p q : BinaryRat) :
    ((p.value : ℝ) = (q.value : ℝ)) ↔ p.value = q.value :=
  Rat.cast_inj

/-- Distinct rational timestamps remain distinct after embedding in `ℝ`. -/
theorem RationalInput.realTime_injective {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) :
    Function.Injective (fun i => ((x.time i).value : ℝ)) := by
  intro i j hij
  apply x.time_injective
  exact Rat.cast_inj.mp hij

/-- The concrete trace has exactly the timestamps stored in the input array. -/
@[simp] theorem RationalInput.mem_toEvent_times_iff {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) (t : ℝ) :
    t ∈ x.toEvent.times ↔
      ∃ i : Fin x.length, ((x.time i).value : ℝ) = t := by
  classical
  simp [RationalInput.toEvent]

/-- A concrete snapshot contains precisely a cast of a row selected by a
timestamp index whose rational timestamp casts to the queried real time. -/
theorem RationalInput.mem_toEvent_snapshot_iff {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) (t : ℝ) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) :
    a ∈ x.toEvent.snapshot t r ↔
      ∃ i : Fin x.length, ((x.time i).value : ℝ) = t ∧
        ∃ b ∈ x.snapshot i r,
          (fun j => ((b j).value : ℝ)) = a := by
  classical
  simp [RationalInput.toEvent]

/-- At an arbitrary real time, `Holds` is supported by one uniquely matching
input timestamp and one row from that timestamp's list. -/
theorem RationalInput.holds_toEvent_iff {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) (t : ℝ) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) :
    Holds x.toEvent t r a ↔
      ∃ i : Fin x.length, ((x.time i).value : ℝ) = t ∧
        ∃ b ∈ x.snapshot i r,
          (fun j => ((b j).value : ℝ)) = a := by
  rw [Holds, x.mem_toEvent_times_iff, x.mem_toEvent_snapshot_iff]
  constructor
  · rintro ⟨⟨i, hit⟩, j, hjt, b, hb, hba⟩
    have hji : j = i := x.realTime_injective (hjt.trans hit.symm)
    subst j
    exact ⟨i, hit, b, hb, hba⟩
  · rintro ⟨i, hit, b, hb, hba⟩
    exact ⟨⟨i, hit⟩, i, hit, b, hb, hba⟩

/-- At an indexed timestamp, injectivity removes the existential choice of
timestamp index from snapshot membership. -/
@[simp] theorem RationalInput.mem_toEvent_snapshot_at_time_iff
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n)
    (i : Fin x.length) (r : σ.Rel) (a : Fin (σ.arity r) → ℝ) :
    a ∈ x.toEvent.snapshot ((x.time i).value : ℝ) r ↔
      ∃ b ∈ x.snapshot i r, (fun j => ((b j).value : ℝ)) = a := by
  rw [x.mem_toEvent_snapshot_iff]
  constructor
  · rintro ⟨j, hj, b, hb, rfl⟩
    have hji : j = i := x.realTime_injective hj
    subst j
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨i, rfl, b, hb, rfl⟩

/-- `Holds` at an indexed timestamp is exactly indexed row membership, after
embedding every rational coordinate in `ℝ`. -/
@[simp] theorem RationalInput.holds_toEvent_at_time_iff
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n)
    (i : Fin x.length) (r : σ.Rel) (a : Fin (σ.arity r) → ℝ) :
    Holds x.toEvent ((x.time i).value : ℝ) r a ↔
      ∃ b ∈ x.snapshot i r, (fun j => ((b j).value : ℝ)) = a := by
  simp [Holds]

end RV.Extensions
