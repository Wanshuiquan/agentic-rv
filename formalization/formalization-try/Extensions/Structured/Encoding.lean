module

public import Extensions.Route2.ConcreteInput

@[expose] public section

/-!
# Fixed-slot encoding of rational event sequences

The self-delimiting encoding in `Extensions.Targets` is convenient for stating
the original data-complexity problem, but its field boundaries depend on the
input.  This file gives an equivalent *typed* padded representation whose bit
positions depend only on a public capacity `N`, the fixed vocabulary, and the
fixed number of free variables.

Every rational cell is still an integer numerator over a positive natural
denominator.  Its sign and the low `N` bits of the numerator magnitude and
denominator occupy fixed positions.  `Fits` is the explicit promise that no
high bit was discarded.  No semantic predicate or formula answer is stored.
-/

namespace RV.Extensions.Structured

open RV.Extensions

/-- A rational fits in a width-`N` cell when both binary magnitudes use at most
`N` bits.  Denominator positivity is already part of `BinaryRat`. -/
def Fits (N : Nat) (q : BinaryRat) : Prop :=
  q.numerator.natAbs.bits.length ≤ N ∧ q.denominator.bits.length ≤ N

/-- The `i`th little-endian bit, padded with zero past the natural bit list. -/
def fixedNatBits (N value : Nat) : List Bool :=
  List.ofFn fun i : Fin N => value.bits.getD i.val false

/-- Sign, numerator magnitude, and denominator, each magnitude in exactly
`N` little-endian positions. -/
def fixedRatBits (N : Nat) (q : BinaryRat) : List Bool :=
  [decide (q.numerator < 0)] ++ fixedNatBits N q.numerator.natAbs ++
    fixedNatBits N q.denominator

def ratWidth (N : Nat) : Nat := 1 + 2 * N

@[simp] theorem fixedNatBits_length (N value : Nat) :
    (fixedNatBits N value).length = N := by
  simp [fixedNatBits]

@[simp] theorem fixedRatBits_length (N : Nat) (q : BinaryRat) :
    (fixedRatBits N q).length = ratWidth N := by
  simp [fixedRatBits, ratWidth]
  omega

/-- Canonical padding value. -/
def zeroRat : BinaryRat where
  numerator := 0
  denominator := 1
  positive := by omega

@[simp] theorem zeroRat_value : zeroRat.value = 0 := by
  norm_num [zeroRat, BinaryRat.value]

/-- A rectangular, typed input.  For each of `N` timestamp slots there are
`N` row slots for every fixed relation symbol.  Inactive cells are padding.
The query is a slot index and is serialized as a one-hot vector. -/
structure FixedInput (σ : Vocabulary) (n N : Nat) where
  timeActive : Fin N → Bool
  time : Fin N → BinaryRat
  rowActive : Fin N → (r : σ.Rel) → Fin N → Bool
  row : (i : Fin N) → (r : σ.Rel) → Fin N → Fin (σ.arity r) → BinaryRat
  query : Fin N
  valuation : Fin n → BinaryRat

namespace FixedInput

variable {σ : Vocabulary} {n N : Nat}

/-- Explicit validity checks for the typed padded layout.  These are exactly
the promises used by the semantic decoder. -/
structure Valid (x : FixedInput σ n N) : Prop where
  nonempty : ∃ i : Fin N, x.timeActive i = true
  timeFits : ∀ i, Fits N (x.time i)
  timeDistinct : ∀ i j, x.timeActive i = true → x.timeActive j = true →
    (x.time i).value = (x.time j).value → i = j
  rowOwner : ∀ i r j, x.rowActive i r j = true → x.timeActive i = true
  rowFits : ∀ i r j k, Fits N (x.row i r j k)
  queryActive : x.timeActive x.query = true
  valuationFits : ∀ v, Fits N (x.valuation v)

/-- Active timestamp values. -/
noncomputable def times (x : FixedInput σ n N) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun i => x.timeActive i = true).image
    (fun i => ((x.time i).value : ℝ))

/-- Active facts at a real timestamp.  This definition deliberately tolerates
inactive padding and only exposes rows whose owning time and row masks are on.
Validity makes the active timestamp owner unique. -/
noncomputable def facts (x : FixedInput σ n N) (t : ℝ) (r : σ.Rel) :
    Finset (Fin (σ.arity r) → ℝ) := by
  classical
  exact ((List.ofFn fun i : Fin N =>
    if x.timeActive i = true ∧ ((x.time i).value : ℝ) = t then
      (List.ofFn fun j : Fin N =>
        if x.rowActive i r j = true then
          [fun k => ((x.row i r j k).value : ℝ)]
        else []).flatten
    else []).flatten).toFinset

/-- Decode a valid padded input to the manuscript's event-sequence semantics. -/
noncomputable def toEvent (x : FixedInput σ n N) (h : x.Valid) :
    EventSequence σ := by
  classical
  exact {
    times := x.times
    nonempty := by
      obtain ⟨i, hi⟩ := h.nonempty
      refine ⟨((x.time i).value : ℝ), ?_⟩
      exact Finset.mem_image.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    snapshot := x.facts
  }

noncomputable def queryTime (x : FixedInput σ n N) : ℝ :=
  (x.time x.query).value

noncomputable def realValuation (x : FixedInput σ n N) : Fin n → ℝ :=
  fun v => (x.valuation v).value

@[simp] theorem queryTime_mem_times (x : FixedInput σ n N) (h : x.Valid) :
    x.queryTime ∈ (x.toEvent h).times := by
  exact Finset.mem_image.mpr ⟨x.query,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.queryActive⟩, rfl⟩

/-- Fixed-width serialization of one row slot. -/
def encodeRowSlot (x : FixedInput σ n N) (i : Fin N) (r : σ.Rel)
    (j : Fin N) : List Bool :=
  [x.rowActive i r j] ++
    (List.ofFn fun k : Fin (σ.arity r) => fixedRatBits N (x.row i r j k)).flatten

/-- Fixed-width serialization of one timestamp slot, in a fixed enumeration
of relation symbols. -/
def encodeTimeSlot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (i : Fin N) : List Bool :=
  [x.timeActive i] ++ fixedRatBits N (x.time i) ++
    (List.ofFn fun ri : Fin (Fintype.card σ.Rel) =>
      (List.ofFn fun j : Fin N => x.encodeRowSlot i (order ri) j).flatten).flatten

/-- The complete static layout.  Its length is independent of all field
contents. -/
def encode (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) : List Bool :=
  (List.ofFn fun i : Fin N => x.encodeTimeSlot order i).flatten ++
    (List.ofFn fun i : Fin N => decide (i = x.query)) ++
    (List.ofFn fun v : Fin n => fixedRatBits N (x.valuation v)).flatten

/-- Width of a row slot for relation `r`. -/
def rowWidth (N : Nat) (r : σ.Rel) : Nat :=
  1 + σ.arity r * ratWidth N

/-- Width of a timestamp slot for a chosen fixed vocabulary enumeration. -/
def timeWidth (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (N : Nat) : Nat :=
  1 + ratWidth N +
    ∑ ri : Fin (Fintype.card σ.Rel), N * rowWidth (σ := σ) N (order ri)

/-- Total serialized width. -/
def encodedWidth (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (n N : Nat) : Nat :=
  N * timeWidth order N + N + n * ratWidth N

@[simp] theorem encodeRowSlot_length
    (x : FixedInput σ n N) (i : Fin N) (r : σ.Rel) (j : Fin N) :
    (x.encodeRowSlot i r j).length = rowWidth (σ := σ) N r := by
  simp [encodeRowSlot, rowWidth, List.sum_ofFn]
  omega

@[simp] theorem encodeTimeSlot_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (i : Fin N) :
    (x.encodeTimeSlot order i).length = timeWidth order N := by
  simp [encodeTimeSlot, timeWidth, List.sum_ofFn]
  omega

@[simp] theorem encode_length
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) :
    (x.encode order).length = encodedWidth order n N := by
  simp [encode, encodedWidth, List.sum_ofFn]
  omega


/-- Schema-dependent coefficient for the cubic rectangular-layout bound. -/
def widthCoefficient (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (n : Nat) : Nat :=
  8 + 3 * n +
    ∑ ri : Fin (Fintype.card σ.Rel), (1 + 2 * σ.arity (order ri))

theorem ratWidth_le_cubic_base (N : Nat) :
    ratWidth N ≤ 3 * (N + 1) := by
  simp [ratWidth]
  omega

theorem rowWidth_le_linear (N : Nat) (r : σ.Rel) :
    rowWidth (σ := σ) N r ≤ (1 + 2 * σ.arity r) * (N + 1) := by
  simp [rowWidth, ratWidth]
  nlinarith

theorem timeWidth_le_quadratic
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (N : Nat) :
    timeWidth order N ≤
      (4 + ∑ ri : Fin (Fintype.card σ.Rel),
        (1 + 2 * σ.arity (order ri))) * (N + 1) ^ 2 := by
  have hhead : 1 + ratWidth N ≤ 4 * (N + 1) ^ 2 := by
    have := ratWidth_le_cubic_base N
    nlinarith
  have hrows :
      (∑ ri : Fin (Fintype.card σ.Rel),
        N * rowWidth (σ := σ) N (order ri)) ≤
      ∑ ri : Fin (Fintype.card σ.Rel),
        (1 + 2 * σ.arity (order ri)) * (N + 1) ^ 2 := by
    apply Finset.sum_le_sum
    intro ri _
    have hr := rowWidth_le_linear (σ := σ) N (order ri)
    nlinarith
  rw [timeWidth]
  calc
    1 + ratWidth N +
          ∑ ri : Fin (Fintype.card σ.Rel),
            N * rowWidth (σ := σ) N (order ri) ≤
        4 * (N + 1) ^ 2 +
          ∑ ri : Fin (Fintype.card σ.Rel),
            (1 + 2 * σ.arity (order ri)) * (N + 1) ^ 2 :=
      Nat.add_le_add hhead hrows
    _ = (4 + ∑ ri : Fin (Fintype.card σ.Rel),
          (1 + 2 * σ.arity (order ri))) * (N + 1) ^ 2 := by
      rw [← Finset.sum_mul]
      ring

/-- For fixed vocabulary and free-variable count, the static layout has cubic
size in its public capacity. -/
theorem encodedWidth_le_cubic
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n N : Nat) :
    encodedWidth order n N ≤ widthCoefficient order n * (N + 1) ^ 3 := by
  let S := ∑ ri : Fin (Fintype.card σ.Rel),
    (1 + 2 * σ.arity (order ri))
  let B := N + 1
  have ht := timeWidth_le_quadratic (σ := σ) order N
  have hr := ratWidth_le_cubic_base N
  have hB : B ≤ B ^ 3 := by
    dsimp [B]
    nlinarith
  have htbound : N * timeWidth order N ≤ (4 + S) * B ^ 3 := by
    calc
      N * timeWidth order N ≤ N * ((4 + S) * B ^ 2) := by
        exact Nat.mul_le_mul_left N (by simpa [S, B] using ht)
      _ = (4 + S) * (N * B ^ 2) := by ring
      _ ≤ (4 + S) * (B * B ^ 2) := by
        exact Nat.mul_le_mul_left (4 + S)
          (Nat.mul_le_mul_right (B ^ 2) (by simp [B]))
      _ = (4 + S) * B ^ 3 := by ring
  have hNB : N ≤ B := by simp [B]
  have hn : N ≤ B ^ 3 := hNB.trans hB
  have hf : n * ratWidth N ≤ 3 * n * B ^ 3 := by
    calc
      n * ratWidth N ≤ n * (3 * B) := by
        exact Nat.mul_le_mul_left n (by simpa [B] using hr)
      _ ≤ n * (3 * B ^ 3) := by
        exact Nat.mul_le_mul_left n (Nat.mul_le_mul_left 3 hB)
      _ = 3 * n * B ^ 3 := by ring
  calc
    encodedWidth order n N =
        N * timeWidth order N + N + n * ratWidth N := rfl
    _ ≤ (4 + S) * B ^ 3 + B ^ 3 + 3 * n * B ^ 3 :=
      Nat.add_le_add (Nat.add_le_add htbound hn) hf
    _ = (5 + 3 * n + S) * B ^ 3 := by ring
    _ ≤ widthCoefficient order n * (N + 1) ^ 3 := by
      apply Nat.mul_le_mul_right
      dsimp [widthCoefficient, S, B]
      omega

end FixedInput


/-! ## Transport from the original self-delimiting input -/

/-- Mask for an original timestamp inside a larger rectangular capacity. -/
def packedTimeActive {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (i : Fin N) : Bool :=
  decide (i.val < x.length)

/-- Padded timestamp cell. -/
def packedTime {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (i : Fin N) : BinaryRat :=
  if hi : i.val < x.length then x.time ⟨i.val, hi⟩ else zeroRat

/-- Mask for an original relation row inside a larger row capacity. -/
def packedRowActive {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (i : Fin N) (r : σ.Rel) (j : Fin N) : Bool :=
  if hi : i.val < x.length then
    decide (j.val < (x.snapshot ⟨i.val, hi⟩ r).length)
  else false

/-- Padded relation tuple. -/
def packedRow {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (i : Fin N) (r : σ.Rel) (j : Fin N)
    (k : Fin (σ.arity r)) : BinaryRat :=
  if hi : i.val < x.length then
    if hj : j.val < (x.snapshot ⟨i.val, hi⟩ r).length then
      (x.snapshot ⟨i.val, hi⟩ r).get ⟨j.val, hj⟩ k
    else zeroRat
  else zeroRat

/-- Pack an original input into capacity `N`.  The sole constructor premise is
the timestamp-slot bound; row and bit-width bounds are precisely the premises
of `pack_valid` below. -/
def pack {σ : Vocabulary} {n N : Nat} (x : RationalInput σ n)
    (hlength : x.length ≤ N) : FixedInput σ n N where
  timeActive := packedTimeActive x
  time := packedTime x
  rowActive := packedRowActive x
  row := packedRow x
  query := ⟨x.query.val, x.query.isLt.trans_le hlength⟩
  valuation := x.valuation

@[simp] theorem pack_timeActive {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (hlength : x.length ≤ N) (i : Fin N) :
    (pack x hlength).timeActive i = true ↔ i.val < x.length := by
  simp [pack, packedTimeActive]

@[simp] theorem pack_time_of_lt {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (hlength : x.length ≤ N) (i : Fin N)
    (hi : i.val < x.length) :
    (pack x hlength).time i = x.time ⟨i.val, hi⟩ := by
  simp [pack, packedTime, hi]

@[simp] theorem pack_rowActive {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (hlength : x.length ≤ N) (i : Fin N)
    (r : σ.Rel) (j : Fin N) :
    (pack x hlength).rowActive i r j = true ↔
      ∃ hi : i.val < x.length,
        j.val < (x.snapshot ⟨i.val, hi⟩ r).length := by
  simp only [pack, packedRowActive]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

@[simp] theorem pack_row_of_lt {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (hlength : x.length ≤ N) (i : Fin N)
    (r : σ.Rel) (j : Fin N) (k : Fin (σ.arity r))
    (hi : i.val < x.length)
    (hj : j.val < (x.snapshot ⟨i.val, hi⟩ r).length) :
    (pack x hlength).row i r j k =
      (x.snapshot ⟨i.val, hi⟩ r).get ⟨j.val, hj⟩ k := by
  simp [pack, packedRow, hi, hj]

/-- The capacity obligations needed to transport an original input.  The
separate capacity analysis bounds these quantities by the original bit length,
after semantically harmless duplicate removal for nullary relations. -/
structure PackBounds {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) : Prop where
  length : x.length ≤ N
  timeFits : ∀ i, Fits N (x.time i)
  rowCount : ∀ i r, (x.snapshot i r).length ≤ N
  rowFits : ∀ i r (j : Fin (x.snapshot i r).length) k,
    Fits N ((x.snapshot i r).get j k)
  valuationFits : ∀ v, Fits N (x.valuation v)

 theorem pack_valid {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (h : PackBounds (N := N) x) :
    (pack x h.length).Valid := by
  refine {
    nonempty := ⟨(pack x h.length).query, ?_⟩
    timeFits := ?_
    timeDistinct := ?_
    rowOwner := ?_
    rowFits := ?_
    queryActive := ?_
    valuationFits := ?_
  }
  · simp [pack, packedTimeActive]
  · intro i
    by_cases hi : i.val < x.length
    · simpa [pack_time_of_lt x h.length i hi] using h.timeFits ⟨i.val, hi⟩
    · have hN : 1 ≤ N := x.nonempty.trans_le h.length
      simp [pack, packedTime, hi, Fits, zeroRat, hN]
  · intro i j hi hj heq
    have hi' : i.val < x.length := (pack_timeActive x h.length i).mp hi
    have hj' : j.val < x.length := (pack_timeActive x h.length j).mp hj
    have hs : (⟨i.val, hi'⟩ : Fin x.length) = ⟨j.val, hj'⟩ := by
      apply x.time_injective
      simpa [pack_time_of_lt x h.length i hi',
        pack_time_of_lt x h.length j hj'] using heq
    have hv : i.val = j.val :=
      congrArg (fun z : Fin x.length => z.val) hs
    exact Fin.ext hv
  · intro i r j hij
    obtain ⟨hi, _⟩ := (pack_rowActive x h.length i r j).mp hij
    exact (pack_timeActive x h.length i).mpr hi
  · intro i r j k
    by_cases hi : i.val < x.length
    · by_cases hj : j.val < (x.snapshot ⟨i.val, hi⟩ r).length
      · simpa [pack_row_of_lt x h.length i r j k hi hj] using
          h.rowFits ⟨i.val, hi⟩ r ⟨j.val, hj⟩ k
      · have hN : 1 ≤ N := x.nonempty.trans_le h.length
        simp [pack, packedRow, hi, hj, Fits, zeroRat, hN]
    · have hN : 1 ≤ N := x.nonempty.trans_le h.length
      simp [pack, packedRow, hi, Fits, zeroRat, hN]
  · simp [pack, packedTimeActive]
  · exact h.valuationFits

@[simp] theorem pack_queryTime {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (h : PackBounds (N := N) x) :
    (pack x h.length).queryTime = x.queryTime := by
  simp [FixedInput.queryTime, RationalInput.queryTime, pack, packedTime]

@[simp] theorem pack_realValuation {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (h : PackBounds (N := N) x) :
    (pack x h.length).realValuation = x.realValuation := by
  rfl


private theorem FixedInput.mem_times_transport_iff
    {σ : Vocabulary} {n N : Nat} (x : FixedInput σ n N) (t : ℝ) :
    t ∈ x.times ↔
      ∃ i : Fin N, x.timeActive i = true ∧ ((x.time i).value : ℝ) = t := by
  simp [FixedInput.times]

private theorem FixedInput.mem_facts_transport_iff
    {σ : Vocabulary} {n N : Nat} (x : FixedInput σ n N)
    (t : ℝ) (r : σ.Rel) (a : Fin (σ.arity r) → ℝ) :
    a ∈ x.facts t r ↔
      ∃ i : Fin N, x.timeActive i = true ∧ ((x.time i).value : ℝ) = t ∧
        ∃ j : Fin N, x.rowActive i r j = true ∧
          (fun k => ((x.row i r j k).value : ℝ)) = a := by
  have h : a ∈ x.facts t r ↔
      ∃ i : Fin N,
        (x.timeActive i = true ∧ ((x.time i).value : ℝ) = t) ∧
          ∃ j : Fin N, x.rowActive i r j = true ∧
            a = (fun k => ((x.row i r j k).value : ℝ)) := by
    simp [FixedInput.facts]
  rw [h]
  constructor
  · rintro ⟨i, ⟨hi, hit⟩, j, hj, hrow⟩
    exact ⟨i, hi, hit, j, hj, hrow.symm⟩
  · rintro ⟨i, hi, hit, j, hj, hrow⟩
    exact ⟨i, ⟨hi, hit⟩, j, hj, hrow.symm⟩

/-- Packing preserves the exact timestamp set. -/
theorem pack_times {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (h : PackBounds (N := N) x) :
    (pack x h.length).times = x.toEvent.times := by
  classical
  ext t
  rw [FixedInput.mem_times_transport_iff, x.mem_toEvent_times_iff]
  constructor
  · rintro ⟨i, hi, hit⟩
    have hil : i.val < x.length := (pack_timeActive x h.length i).mp hi
    exact ⟨⟨i.val, hil⟩, by simpa [pack_time_of_lt x h.length i hil] using hit⟩
  · rintro ⟨i, hit⟩
    let iN : Fin N := ⟨i.val, i.isLt.trans_le h.length⟩
    refine ⟨iN, (pack_timeActive x h.length iN).mpr i.isLt, ?_⟩
    simpa [iN, pack_time_of_lt x h.length iN i.isLt] using hit

/-- Packing preserves every decoded relation snapshot. -/
theorem pack_facts {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (h : PackBounds (N := N) x)
    (t : ℝ) (r : σ.Rel) :
    (pack x h.length).facts t r = x.toEvent.snapshot t r := by
  classical
  ext a
  rw [FixedInput.mem_facts_transport_iff, x.mem_toEvent_snapshot_iff]
  constructor
  · rintro ⟨i, hi, hit, j, hj, hrow⟩
    have hil : i.val < x.length := (pack_timeActive x h.length i).mp hi
    obtain ⟨_hil, hjl⟩ := (pack_rowActive x h.length i r j).mp hj
    let ii : Fin x.length := ⟨i.val, hil⟩
    let jj : Fin (x.snapshot ii r).length := ⟨j.val, by simpa [ii] using hjl⟩
    refine ⟨ii, ?_, (x.snapshot ii r).get jj, List.get_mem _ _, ?_⟩
    · simpa [ii, pack_time_of_lt x h.length i hil] using hit
    · funext k
      have hk := congrFun hrow k
      simpa [ii, jj, pack_row_of_lt x h.length i r j k hil hjl] using hk
  · rintro ⟨i, hit, b, hb, hba⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
    let iN : Fin N := ⟨i.val, i.isLt.trans_le h.length⟩
    let jN : Fin N := ⟨j.val, j.isLt.trans_le (h.rowCount i r)⟩
    refine ⟨iN, (pack_timeActive x h.length iN).mpr i.isLt, ?_, jN, ?_, ?_⟩
    · simpa [iN, pack_time_of_lt x h.length iN i.isLt] using hit
    · apply (pack_rowActive x h.length iN r jN).mpr
      exact ⟨i.isLt, by simp [iN, jN]⟩
    · subst b
      funext k
      have hk := congrFun hba k
      simpa [iN, jN,
        pack_row_of_lt x h.length iN r jN k i.isLt j.isLt] using hk

theorem eventSequence_extensionality {σ : Vocabulary}
    (A B : EventSequence σ) (ht : A.times = B.times)
    (hs : A.snapshot = B.snapshot) : A = B := by
  cases A with
  | mk atimes anonempty asnapshot =>
    cases B with
    | mk btimes bnonempty bsnapshot =>
      simp only at ht hs
      subst btimes
      subst bsnapshot
      rfl

/-- The fixed-slot decoder denotes exactly the source event sequence. -/
theorem pack_toEvent {σ : Vocabulary} {n N : Nat}
    (x : RationalInput σ n) (h : PackBounds (N := N) x) :
    (pack x h.length).toEvent (pack_valid x h) = x.toEvent := by
  have ht : ((pack x h.length).toEvent (pack_valid x h)).times =
      x.toEvent.times := pack_times x h
  have hs : ((pack x h.length).toEvent (pack_valid x h)).snapshot =
      x.toEvent.snapshot := by
    funext t r
    exact pack_facts x h t r
  exact eventSequence_extensionality _ _ ht hs

end RV.Extensions.Structured
