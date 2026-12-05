module

public import CrvBase

@[expose] public section

namespace CRV

inductive LowerBound (K : Type u) where
  | negInf
  | finite (val : K) (strict : Bool)
  deriving Repr

inductive UpperBound (K : Type u) where
  | posInf
  | finite (val : K) (strict : Bool)
  deriving Repr

def LowerBound.satisfies {K : Type*} [LT K] [LE K] : LowerBound K → K → Prop
  | .negInf, _ => True
  | .finite l s, z => if s then l < z else l ≤ z

def UpperBound.satisfies {K : Type*} [LT K] [LE K] : UpperBound K → K → Prop
  | .posInf, _ => True
  | .finite u s, z => if s then z < u else z ≤ u

private def lowerKey {K : Type*} : LowerBound K → WithBot (K ×ₗ Bool)
  | .negInf => ⊥
  | .finite l s => (toLex (l, s) : K ×ₗ Bool)

private def upperKey {K : Type*} : UpperBound K → WithTop (K ×ₗ Boolᵒᵈ)
  | .posInf => ⊤
  | .finite u s => (toLex (u, OrderDual.toDual s) : K ×ₗ Boolᵒᵈ)

private theorem lowerKey_injective {K : Type*} : Function.Injective (lowerKey (K := K)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [lowerKey]

private theorem upperKey_injective {K : Type*} : Function.Injective (upperKey (K := K)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [upperKey]

section Bounds

variable {K : Type*} [LinearOrder K]

@[no_expose] instance : LinearOrder (LowerBound K) := LinearOrder.lift' lowerKey lowerKey_injective
@[no_expose] instance : LinearOrder (UpperBound K) := LinearOrder.lift' upperKey upperKey_injective

/-- At a tied endpoint, a strict lower bound is the larger bound. -/
def leLower (a b : LowerBound K) : Prop := a ≤ b

/-- At a tied endpoint, a strict upper bound is the smaller bound. -/
def leUpper (a b : UpperBound K) : Prop := a ≤ b

private theorem finite_le_lower {a b : K} {sa sb : Bool} :
    (LowerBound.finite a sa : LowerBound K) ≤ .finite b sb ↔
      a < b ∨ (a = b ∧ sa ≤ sb) := by
  change lowerKey (.finite a sa) ≤ lowerKey (.finite b sb) ↔ _
  rw [lowerKey, lowerKey, WithBot.coe_le_coe, Prod.Lex.toLex_le_toLex]

private theorem finite_le_upper {a b : K} {sa sb : Bool} :
    (UpperBound.finite a sa : UpperBound K) ≤ .finite b sb ↔
      a < b ∨ (a = b ∧ sb ≤ sa) := by
  change upperKey (.finite a sa) ≤ upperKey (.finite b sb) ↔ _
  rw [upperKey, upperKey, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
  rfl

theorem leLower_finite (a b : K) (sa sb : Bool) :
    leLower (.finite a sa) (.finite b sb) ↔ a < b ∨ (a = b ∧ sa ≤ sb) :=
  finite_le_lower

theorem leUpper_finite (a b : K) (sa sb : Bool) :
    leUpper (.finite a sa) (.finite b sb) ↔ a < b ∨ (a = b ∧ sb ≤ sa) :=
  finite_le_upper

@[simp] theorem leLower_negInf (a : LowerBound K) : leLower .negInf a := by
  change lowerKey .negInf ≤ lowerKey a
  exact bot_le

@[simp] theorem leUpper_posInf (a : UpperBound K) : leUpper a .posInf := by
  change upperKey a ≤ upperKey .posInf
  exact le_top

def maxLower (a b : LowerBound K) : LowerBound K := max a b
def minUpper (a b : UpperBound K) : UpperBound K := min a b

theorem maxLower_assoc (a b c : LowerBound K) :
    maxLower (maxLower a b) c = maxLower a (maxLower b c) := max_assoc a b c
theorem maxLower_comm (a b : LowerBound K) : maxLower a b = maxLower b a := max_comm a b
@[simp] theorem maxLower_left_id (a : LowerBound K) : maxLower .negInf a = a :=
  max_eq_right (leLower_negInf a)
@[simp] theorem maxLower_right_id (a : LowerBound K) : maxLower a .negInf = a :=
  max_eq_left (leLower_negInf a)

theorem minUpper_assoc (a b c : UpperBound K) :
    minUpper (minUpper a b) c = minUpper a (minUpper b c) := min_assoc a b c
theorem minUpper_comm (a b : UpperBound K) : minUpper a b = minUpper b a := min_comm a b
@[simp] theorem minUpper_left_id (a : UpperBound K) : minUpper .posInf a = a :=
  min_eq_right (leUpper_posInf a)
@[simp] theorem minUpper_right_id (a : UpperBound K) : minUpper a .posInf = a :=
  min_eq_left (leUpper_posInf a)

private theorem lower_satisfies_of_le {a b : LowerBound K} {z : K}
    (hab : a ≤ b) (hb : b.satisfies z) : a.satisfies z := by
  cases a with
  | negInf => trivial
  | finite a sa =>
    cases b with
    | negInf =>
      exact False.elim (WithBot.not_coe_le_bot (toLex (a, sa)) hab)
    | finite b sb =>
      rcases finite_le_lower.mp hab with hlt | ⟨rfl, hstrict⟩
      · have hb' : b ≤ z := by cases sb <;> simp [LowerBound.satisfies] at hb <;> first | exact hb | exact hb.le
        have ha' := hlt.trans_le hb'
        cases sa <;> simp [LowerBound.satisfies, ha', ha'.le]
      · cases sa <;> cases sb <;> simp_all [LowerBound.satisfies]
        · exact hb.le
        · exact ((by decide : ¬ true ≤ false) hstrict).elim

private theorem upper_satisfies_of_le {a b : UpperBound K} {z : K}
    (hab : a ≤ b) (ha : a.satisfies z) : b.satisfies z := by
  cases b with
  | posInf => trivial
  | finite b sb =>
    cases a with
    | posInf =>
      exact False.elim (WithTop.not_top_le_coe (toLex (b, OrderDual.toDual sb)) hab)
    | finite a sa =>
      rcases finite_le_upper.mp hab with hlt | ⟨rfl, hstrict⟩
      · have ha' : z ≤ a := by cases sa <;> simp [UpperBound.satisfies] at ha <;> first | exact ha | exact ha.le
        have hb' := ha'.trans_lt hlt
        cases sb <;> simp [UpperBound.satisfies, hb', hb'.le]
      · cases sa <;> cases sb <;> simp_all [UpperBound.satisfies]
        · exact ((by decide : ¬ true ≤ false) hstrict).elim
        · exact ha.le

theorem maxLower_satisfies (a b : LowerBound K) (z : K) :
    (maxLower a b).satisfies z ↔ a.satisfies z ∧ b.satisfies z := by
  constructor
  · intro h
    exact ⟨lower_satisfies_of_le (le_max_left a b) h, lower_satisfies_of_le (le_max_right a b) h⟩
  · rintro ⟨ha, hb⟩
    rcases le_total a b with h | h
    · simpa only [maxLower, max_eq_right h] using hb
    · simpa only [maxLower, max_eq_left h] using ha

theorem minUpper_satisfies (a b : UpperBound K) (z : K) :
    (minUpper a b).satisfies z ↔ a.satisfies z ∧ b.satisfies z := by
  constructor
  · intro h
    exact ⟨upper_satisfies_of_le (min_le_left a b) h, upper_satisfies_of_le (min_le_right a b) h⟩
  · rintro ⟨ha, hb⟩
    rcases le_total a b with h | h
    · simpa only [minUpper, min_eq_left h] using ha
    · simpa only [minUpper, min_eq_right h] using hb

theorem foldl_maxLower_satisfies (L : List (LowerBound K)) (z : K) :
    (∀ b ∈ L, b.satisfies z) ↔ (L.foldl maxLower .negInf).satisfies z := by
  suffices ∀ (start : LowerBound K), (L.foldl maxLower start).satisfies z ↔
      start.satisfies z ∧ (∀ b ∈ L, b.satisfies z) by
    simpa [LowerBound.satisfies] using (this .negInf).symm
  intro start
  induction L generalizing start with
  | nil => simp
  | cons b L ih =>
      simp only [List.foldl_cons, ih, maxLower_satisfies, List.forall_mem_cons, and_assoc]

theorem foldl_minUpper_satisfies (U : List (UpperBound K)) (z : K) :
    (∀ b ∈ U, b.satisfies z) ↔ (U.foldl minUpper .posInf).satisfies z := by
  suffices ∀ (start : UpperBound K), (U.foldl minUpper start).satisfies z ↔
      start.satisfies z ∧ (∀ b ∈ U, b.satisfies z) by
    simpa [UpperBound.satisfies] using (this .posInf).symm
  intro start
  induction U generalizing start with
  | nil => simp
  | cons b U ih =>
      simp only [List.foldl_cons, ih, minUpper_satisfies, List.forall_mem_cons, and_assoc]

end Bounds

/-- An exclusion lookup is needed only for a closed singleton. -/
def hellyDecideBounds {K : Type*} [LinearOrder K] (lo : LowerBound K) (hi : UpperBound K)
    (excluded : K → Bool) : Bool :=
  match lo, hi with
  | .negInf, _ => true
  | _, .posInf => true
  | .finite l ls, .finite u us =>
      if l < u then true else if u < l then false
      else if ls || us then false else !excluded l

def hellyDecideK {K : Type*} [LinearOrder K] (guards : Bool) (L : List (LowerBound K))
    (U : List (UpperBound K)) (E : List K) : Bool :=
  if guards then hellyDecideBounds (L.foldl maxLower .negInf) (U.foldl minUpper .posInf)
    (fun z => E.contains z)
  else false

def hellyDecideQ (guards : Bool) (L : List (LowerBound ℚ)) (U : List (UpperBound ℚ))
    (E : List ℚ) : Bool :=
  hellyDecideK guards L U E

def satisfiesConj (K : Type*) [LT K] [LE K] (L : List (LowerBound K))
    (U : List (UpperBound K)) (E : List K) (z : K) : Prop :=
  (∀ a ∈ L, a.satisfies z) ∧ (∀ a ∈ U, a.satisfies z) ∧ z ∉ E

section Correctness

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every gap contains a point outside the finite exclusion list. Increase the left
endpoint past each forbidden point below the upper endpoint before taking a midpoint. -/
private theorem exists_between_avoiding (E : List K) {l u : K} (h : l < u) :
    ∃ z, l < z ∧ z < u ∧ z ∉ E := by
  induction E generalizing l with
  | nil =>
      exact ⟨(l + u) / 2, left_lt_add_div_two.mpr h, add_div_two_lt_right.mpr h, by simp⟩
  | cons e E ih =>
      by_cases he : e < u
      · obtain ⟨z, hz, hzu, hn⟩ := ih (max_lt h he)
        have hne : z ≠ e := (lt_of_le_of_lt (le_max_right l e) hz).ne'
        exact ⟨z, lt_of_le_of_lt (le_max_left l e) hz, hzu, by simpa [hne] using hn⟩
      · obtain ⟨z, hzl, hzu, hn⟩ := ih h
        have hne : z ≠ e := (lt_of_lt_of_le hzu (le_of_not_gt he)).ne
        exact ⟨z, hzl, hzu, by simpa [hne] using hn⟩

private theorem hellyDecideBounds_iff (lo : LowerBound K) (hi : UpperBound K) (E : List K) :
    hellyDecideBounds lo hi (fun x => E.contains x) = true ↔
      ∃ z, lo.satisfies z ∧ hi.satisfies z ∧ z ∉ E := by
  cases lo with
  | negInf =>
      cases hi with
      | posInf =>
          obtain ⟨z, _, _, hn⟩ := exists_between_avoiding E (zero_lt_one : (0 : K) < 1)
          simp [hellyDecideBounds, LowerBound.satisfies, UpperBound.satisfies]
          exact ⟨z, hn⟩
      | finite u s =>
          obtain ⟨l, hl⟩ := exists_lt u
          obtain ⟨z, _, hz, hn⟩ := exists_between_avoiding E hl
          simp [hellyDecideBounds, LowerBound.satisfies]
          exact ⟨z, by cases s <;> simp [UpperBound.satisfies, hz, hz.le], hn⟩
  | finite l ls =>
      cases hi with
      | posInf =>
          obtain ⟨u, hu⟩ := exists_gt l
          obtain ⟨z, hz, _, hn⟩ := exists_between_avoiding E hu
          simp [hellyDecideBounds, UpperBound.satisfies]
          exact ⟨z, by cases ls <;> simp [LowerBound.satisfies, hz, hz.le], hn⟩
      | finite u us =>
          rcases lt_trichotomy l u with hlt | rfl | hgt
          · obtain ⟨z, hzl, hzu, hn⟩ := exists_between_avoiding E hlt
            simp [hellyDecideBounds, hlt]
            exact ⟨z, by cases ls <;> simp [LowerBound.satisfies, hzl, hzl.le],
              by cases us <;> simp [UpperBound.satisfies, hzu, hzu.le], hn⟩
          · cases ls <;> cases us <;>
              simp [hellyDecideBounds, LowerBound.satisfies, UpperBound.satisfies,
                List.contains_eq_mem]
            · constructor
              · intro hn; exact ⟨l, le_rfl, le_rfl, hn⟩
              · rintro ⟨z, hl, hu, hn⟩
                exact (le_antisymm hu hl : z = l) ▸ hn
            · intro z hl hu; exact (lt_of_le_of_lt hl hu).false.elim
            · intro z hl hu; exact (lt_of_lt_of_le hl hu).false.elim
            · intro z hl hu; exact (lt_trans hl hu).false.elim
          · simp [hellyDecideBounds, hgt, hgt.not_gt]
            intro z hl hu
            have hl' : l ≤ z := by cases ls <;> simp [LowerBound.satisfies] at hl <;> first | exact hl | exact hl.le
            have hu' : z ≤ u := by cases us <;> simp [UpperBound.satisfies] at hu <;> first | exact hu | exact hu.le
            exact (hgt.not_ge (hl'.trans hu')).elim

theorem hellyDecideK_iff_exists (guards : Bool) (L : List (LowerBound K))
    (U : List (UpperBound K)) (E : List K) :
    hellyDecideK guards L U E = true ↔ (guards = true ∧ ∃ z : K, satisfiesConj K L U E z) := by
  cases guards with
  | false => simp [hellyDecideK]
  | true =>
      simp only [hellyDecideK, ite_true, true_and, hellyDecideBounds_iff, satisfiesConj,
        foldl_maxLower_satisfies, foldl_minUpper_satisfies]

end Correctness

def castLower : LowerBound ℚ → LowerBound ℝ
  | .negInf => .negInf
  | .finite x s => .finite (x : ℝ) s

def castUpper : UpperBound ℚ → UpperBound ℝ
  | .posInf => .posInf
  | .finite x s => .finite (x : ℝ) s

abbrev satisfiesConjR := satisfiesConj ℝ

private theorem castLower_le (a b : LowerBound ℚ) : castLower a ≤ castLower b ↔ a ≤ b := by
  cases a with
  | negInf => exact iff_of_true (leLower_negInf _) (leLower_negInf _)
  | finite a sa =>
      cases b with
      | negInf =>
          exact iff_of_false (WithBot.not_coe_le_bot _) (WithBot.not_coe_le_bot _)
      | finite b sb => simp [castLower, finite_le_lower]

private theorem castUpper_le (a b : UpperBound ℚ) : castUpper a ≤ castUpper b ↔ a ≤ b := by
  cases b with
  | posInf => exact iff_of_true (leUpper_posInf _) (leUpper_posInf _)
  | finite b sb =>
      cases a with
      | posInf =>
          exact iff_of_false (WithTop.not_top_le_coe _) (WithTop.not_top_le_coe _)
      | finite a sa => simp [castUpper, finite_le_upper]

private theorem castLower_max (a b : LowerBound ℚ) :
    maxLower (castLower a) (castLower b) = castLower (maxLower a b) := by
  rcases le_total a b with h | h
  · simp only [maxLower, max_eq_right h, max_eq_right ((castLower_le a b).2 h)]
  · simp only [maxLower, max_eq_left h, max_eq_left ((castLower_le b a).2 h)]

private theorem castUpper_min (a b : UpperBound ℚ) :
    minUpper (castUpper a) (castUpper b) = castUpper (minUpper a b) := by
  rcases le_total a b with h | h
  · simp only [minUpper, min_eq_left h, min_eq_left ((castUpper_le a b).2 h)]
  · simp only [minUpper, min_eq_right h, min_eq_right ((castUpper_le b a).2 h)]

private theorem contains_cast (E : List ℚ) (x : ℚ) :
    (E.map (fun q : ℚ => (q : ℝ))).contains (x : ℝ) = E.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨e, he, hex⟩; simpa only [Rat.cast_inj.mp hex] using he
  · intro hx; exact ⟨x, hx, rfl⟩

private theorem hellyDecideBounds_cast (lo : LowerBound ℚ) (hi : UpperBound ℚ) (E : List ℚ) :
    hellyDecideBounds (castLower lo) (castUpper hi)
      (fun z => (E.map (fun q : ℚ => (q : ℝ))).contains z) =
    hellyDecideBounds lo hi (fun z => E.contains z) := by
  cases lo <;> cases hi <;>
    simp only [hellyDecideBounds, castLower, castUpper, Rat.cast_lt, contains_cast]

theorem hellyDecideQ_iff_exists_real (guards : Bool) (L : List (LowerBound ℚ))
    (U : List (UpperBound ℚ)) (E : List ℚ) :
    hellyDecideQ guards L U E = true ↔ (guards = true ∧ ∃ z : ℝ,
      satisfiesConjR (L.map castLower) (U.map castUpper) (E.map (fun x : ℚ => (x : ℝ))) z) := by
  rw [← hellyDecideK_iff_exists]
  have hl : (L.map castLower).foldl maxLower .negInf =
      castLower (L.foldl maxLower .negInf) := by
    simpa only [castLower] using (List.foldl_map_hom (g := castLower)
      (a := LowerBound.negInf) (l := L) castLower_max)
  have hu : (U.map castUpper).foldl minUpper .posInf =
      castUpper (U.foldl minUpper .posInf) := by
    simpa only [castUpper] using (List.foldl_map_hom (g := castUpper)
      (a := UpperBound.posInf) (l := U) castUpper_min)
  simp only [hellyDecideQ, hellyDecideK, hl, hu, hellyDecideBounds_cast]

end CRV
