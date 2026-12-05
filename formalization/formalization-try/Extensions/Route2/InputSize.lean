module

public import Extensions.Route2.RationalArithmetic

@[expose] public section

namespace RV.Extensions

/-! # Positive-arity support versus concrete input length -/

private theorem sum_le_flatten_ofFn_length {α : Type} {k : Nat}
    (weight : Fin k → Nat) (block : Fin k → List α)
    (h : ∀ i, weight i ≤ (block i).length) :
    (∑ i, weight i) ≤ (List.ofFn block).flatten.length := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_succ, List.ofFn_succ]
      simp only [List.flatten_cons, List.length_append]
      exact Nat.add_le_add (h 0)
        (ih (fun i => weight i.succ) (fun i => block i.succ) (fun i => h i.succ))

private theorem length_mul_le_flatten_map_length {α β : Type}
    (width : Nat) (xs : List α) (block : α → List β)
    (h : ∀ x ∈ xs, width ≤ (block x).length) :
    xs.length * width ≤ (xs.map block).flatten.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : width ≤ (block x).length := h x (by simp)
      have hxs : xs.length * width ≤ (xs.map block).flatten.length :=
        ih fun y hy => h y (by simp [hy])
      simp only [List.length_cons, List.map_cons, List.flatten_cons,
        List.length_append, Nat.succ_mul]
      omega

def RationalInput.rowEncoding {σ : Vocabulary} {r : σ.Rel}
    (a : Fin (σ.arity r) → BinaryRat) : List Bool :=
  (List.ofFn fun k : Fin (σ.arity r) => (a k).encode).flatten

def RationalInput.relationEncoding {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) (i : Fin x.length) (r : σ.Rel) : List Bool :=
  encodeNat (x.snapshot i r).length ++
    ((x.snapshot i r).map fun a => RationalInput.rowEncoding a).flatten

def RationalInput.timeEncoding {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) (i : Fin x.length) : List Bool :=
  (x.time i).encode ++
    (List.ofFn fun j : Fin (Fintype.card σ.Rel) =>
      x.relationEncoding i (order j)).flatten

theorem RationalInput.encode_eq_blocks {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    x.encode order = encodeNat x.length ++
      (List.ofFn fun i : Fin x.length => x.timeEncoding order i).flatten ++
      encodeNat x.query.val ++
      (List.ofFn fun i : Fin n => (x.valuation i).encode).flatten := by
  rfl

theorem RationalInput.rowEncoding_arity_le_length
    {σ : Vocabulary} {r : σ.Rel}
    (a : Fin (σ.arity r) → BinaryRat) :
    σ.arity r ≤ (RationalInput.rowEncoding a).length := by
  unfold RationalInput.rowEncoding
  simpa using sum_le_flatten_ofFn_length
    (fun _ : Fin (σ.arity r) => 1)
    (fun k => (a k).encode)
    (fun k => (a k).encode_length ▸ by omega)

theorem RationalInput.rows_coordinates_le_relationEncoding_length
    {σ : Vocabulary} {n : Nat} (x : RationalInput σ n)
    (i : Fin x.length) (r : σ.Rel) :
    (x.snapshot i r).length * σ.arity r ≤
      (x.relationEncoding i r).length := by
  unfold RationalInput.relationEncoding
  have hpayload :
      (x.snapshot i r).length * σ.arity r ≤
        ((x.snapshot i r).map fun a => RationalInput.rowEncoding a).flatten.length :=
    length_mul_le_flatten_map_length _ _ _
      (fun a _ => RationalInput.rowEncoding_arity_le_length a)
  simpa only [List.length_append] using
    hpayload.trans (Nat.le_add_left _ _)

theorem RationalInput.time_coordinates_le_timeEncoding_length
    {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) (i : Fin x.length) :
    1 + ∑ j : Fin (Fintype.card σ.Rel),
        (x.snapshot i (order j)).length * σ.arity (order j) ≤
      (x.timeEncoding order i).length := by
  unfold RationalInput.timeEncoding
  have htime : 1 ≤ (x.time i).encode.length := by
    rw [BinaryRat.encode_length]
    omega
  have hrelations := sum_le_flatten_ofFn_length
    (fun j : Fin (Fintype.card σ.Rel) =>
      (x.snapshot i (order j)).length * σ.arity (order j))
    (fun j => x.relationEncoding i (order j))
    (fun j => x.rows_coordinates_le_relationEncoding_length i (order j))
  simpa only [List.length_append] using Nat.add_le_add htime hrelations

/-- Every timestamp and every positive-arity row coordinate consumes at least
one bit in the concrete input. Nullary rows contribute zero to the left side,
so arbitrarily many repeated nullary facts do not invalidate the bound. -/
theorem RationalInput.support_positions_le_encode_length
    {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    x.length + ∑ i : Fin x.length, ∑ r : σ.Rel,
        (x.snapshot i r).length * σ.arity r ≤
      (x.encode order).length := by
  have hblocks := sum_le_flatten_ofFn_length
    (fun i : Fin x.length =>
      1 + ∑ j : Fin (Fintype.card σ.Rel),
        (x.snapshot i (order j)).length * σ.arity (order j))
    (fun i => x.timeEncoding order i)
    (fun i => x.time_coordinates_le_timeEncoding_length order i)
  have hsum :
      x.length + ∑ i : Fin x.length, ∑ j : Fin (Fintype.card σ.Rel),
          (x.snapshot i (order j)).length * σ.arity (order j) ≤
        (List.ofFn fun i : Fin x.length => x.timeEncoding order i).flatten.length := by
    simpa [Finset.sum_add_distrib] using hblocks
  have horder :
      (∑ i : Fin x.length, ∑ r : σ.Rel,
          (x.snapshot i r).length * σ.arity r) =
        ∑ i : Fin x.length, ∑ j : Fin (Fintype.card σ.Rel),
          (x.snapshot i (order j)).length * σ.arity (order j) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (order.sum_comp fun r : σ.Rel =>
      (x.snapshot i r).length * σ.arity r).symm
  rw [horder]
  rw [x.encode_eq_blocks]
  simp only [List.length_append]
  omega

/-- The semantic active domain is linearly bounded by the full concrete input
length, with no assumption on nullary-row multiplicities. -/
theorem RationalInput.activeDomain_card_le_encode_length
    {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : RationalInput σ n) :
    (activeDomain x.toEvent).card ≤ (x.encode order).length :=
  x.activeDomain_card_le.trans (x.support_positions_le_encode_length order)

end RV.Extensions
