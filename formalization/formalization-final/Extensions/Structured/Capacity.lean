module

public import Extensions.Route2.InputSize

@[expose] public section

/-! Bounds for a polynomial-size rectangular binary encoding. Nullary facts
need a presence bit, not one slot for every repeated empty tuple. -/
namespace RV.Extensions.Structured

variable {σ : Vocabulary} {n : Nat}

private theorem member_length_le_flatten {α : Type} (xs : List (List α))
    (ys : List α) (h : ys ∈ xs) : ys.length ≤ xs.flatten.length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.flatten_cons, List.length_append]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

private theorem indexed_length_le_flatten {α : Type} {k : Nat}
    (f : Fin k → List α) (i : Fin k) :
    (f i).length ≤ (List.ofFn f).flatten.length :=
  member_length_le_flatten _ _ (by simp)

theorem time_count_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n) :
    x.length ≤ (x.encode order).length := by
  have := x.support_positions_le_encode_length order
  omega

theorem input_length_pos
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n) :
    0 < (x.encode order).length :=
  lt_of_lt_of_le x.nonempty (time_count_le_input_length order x)

theorem time_block_length_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n)
    (i : Fin x.length) :
    (x.timeEncoding order i).length ≤ (x.encode order).length := by
  have h := indexed_length_le_flatten (fun i => x.timeEncoding order i) i
  rw [x.encode_eq_blocks]
  simp only [List.length_append]
  omega

theorem relation_block_length_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n)
    (i : Fin x.length) (r : σ.Rel) :
    (x.relationEncoding i r).length ≤ (x.encode order).length := by
  have h := indexed_length_le_flatten
    (fun j => x.relationEncoding i (order j)) (order.symm r)
  simp only [Equiv.apply_symm_apply] at h
  have htime := time_block_length_le_input_length order x i
  simp only [RationalInput.timeEncoding, List.length_append] at htime
  omega

theorem positive_arity_rows_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n)
    (i : Fin x.length) (r : σ.Rel) (hr : 0 < σ.arity r) :
    (x.snapshot i r).length ≤ (x.encode order).length := by
  have h := x.rows_coordinates_le_relationEncoding_length i r
  have hm : (x.snapshot i r).length ≤ (x.snapshot i r).length * σ.arity r := by
    simpa using Nat.mul_le_mul_left (x.snapshot i r).length hr
  exact hm.trans (h.trans (relation_block_length_le_input_length order x i r))

/-- Keep at most one nullary row; retain all positive-arity rows. -/
def compactRows (r : σ.Rel) (rows : List (Fin (σ.arity r) → BinaryRat)) :=
  if σ.arity r = 0 then rows.take 1 else rows

theorem mem_compactRows_iff (r : σ.Rel)
    (rows : List (Fin (σ.arity r) → BinaryRat)) (a : Fin (σ.arity r) → BinaryRat) :
    a ∈ compactRows r rows ↔ a ∈ rows := by
  unfold compactRows
  split
  · rename_i hr
    have heq : ∀ b : Fin (σ.arity r) → BinaryRat, b = a := by
      intro b
      funext j
      have := j.isLt
      omega
    cases rows with
    | nil => simp
    | cons b bs => simp [heq b]
  · rfl

theorem compactRows_length_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n)
    (i : Fin x.length) (r : σ.Rel) :
    (compactRows r (x.snapshot i r)).length ≤ (x.encode order).length := by
  unfold compactRows
  split
  · have h := input_length_pos order x
    simp only [List.length_take]
    omega
  · rename_i hr
    exact positive_arity_rows_le_input_length order x i r (Nat.pos_of_ne_zero hr)

/-- This normalization preserves all facts, including nullary facts. -/
def compactInput (x : RationalInput σ n) : RationalInput σ n :=
  { x with snapshot := fun i r => compactRows r (x.snapshot i r) }

theorem compactInput_snapshot_iff (x : RationalInput σ n) (t : ℝ)
    (r : σ.Rel) (a : Fin (σ.arity r) → ℝ) :
    a ∈ (compactInput x).toEvent.snapshot t r ↔ a ∈ x.toEvent.snapshot t r := by
  rw [RationalInput.mem_toEvent_snapshot_iff, RationalInput.mem_toEvent_snapshot_iff]
  simp only [compactInput, mem_compactRows_iff]

theorem compactInput_times (x : RationalInput σ n) :
    (compactInput x).toEvent.times = x.toEvent.times := rfl

theorem compactInput_queryTime (x : RationalInput σ n) :
    (compactInput x).queryTime = x.queryTime := rfl

theorem compactInput_realValuation (x : RationalInput σ n) :
    (compactInput x).realValuation = x.realValuation := rfl

/-- Any numeric field uses at most the bit length of its full rational code. -/
theorem binaryRat_width_le_code (q : BinaryRat) :
    q.numerator.natAbs.bits.length ≤ q.encode.length ∧
      q.denominator.bits.length ≤ q.encode.length := by
  rw [BinaryRat.encode_length]
  omega

theorem timestamp_width_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n)
    (i : Fin x.length) :
    (x.time i).numerator.natAbs.bits.length ≤ (x.encode order).length ∧
      (x.time i).denominator.bits.length ≤ (x.encode order).length := by
  have ht := time_block_length_le_input_length order x i
  simp only [RationalInput.timeEncoding, List.length_append] at ht
  have h := binaryRat_width_le_code (x.time i)
  omega

theorem row_value_width_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n)
    (i : Fin x.length) (r : σ.Rel) (a : Fin (σ.arity r) → BinaryRat)
    (ha : a ∈ x.snapshot i r) (j : Fin (σ.arity r)) :
    (a j).numerator.natAbs.bits.length ≤ (x.encode order).length ∧
      (a j).denominator.bits.length ≤ (x.encode order).length := by
  have hrow := member_length_le_flatten
    ((x.snapshot i r).map RationalInput.rowEncoding) (RationalInput.rowEncoding a)
    (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hj := indexed_length_le_flatten (fun j => (a j).encode) j
  have hrel := relation_block_length_le_input_length order x i r
  simp only [RationalInput.relationEncoding, List.length_append] at hrel
  change (a j).encode.length ≤ (RationalInput.rowEncoding a).length at hj
  change (RationalInput.rowEncoding a).length ≤
    ((x.snapshot i r).map (fun a => RationalInput.rowEncoding a)).flatten.length at hrow
  have h := binaryRat_width_le_code (a j)
  omega

theorem free_value_width_le_input_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (x : RationalInput σ n)
    (i : Fin n) :
    (x.valuation i).numerator.natAbs.bits.length ≤ (x.encode order).length ∧
      (x.valuation i).denominator.bits.length ≤ (x.encode order).length := by
  have hi := indexed_length_le_flatten (fun i => (x.valuation i).encode) i
  have h := binaryRat_width_le_code (x.valuation i)
  rw [x.encode_eq_blocks]
  simp only [List.length_append]
  omega

end RV.Extensions.Structured
