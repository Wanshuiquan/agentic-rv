module

public import CrvBlock5.LiaSignSplit

@[expose] public section

namespace CRV

/-! # Discrete Integer 1D Helly RQC with `O(1)` Wide-Interval Exclusion Skip

Over `ℤ`, every finite interval intersection reduces to `l ≤ z ≤ u` (or half-infinite /
unbounded). By finite pigeonhole, if `excluded.length ≤ u - l` (i.e., `excluded.length < u - l + 1`)
or either side is unbounded, an avoiding integer witness exists unconditionally in `O(1)` time
without scanning `excluded`. Only narrow intervals (`u - l < excluded.length`) probe `excluded`.
-/

def satisfiesLiaConj (lowers uppers excluded : List Int) (z : Int) : Prop :=
  (∀ l ∈ lowers, l ≤ z) ∧ (∀ u ∈ uppers, z ≤ u) ∧ (∀ e ∈ excluded, z ≠ e)

def maxOptionInt (xs : List Int) : Option Int :=
  xs.foldl (fun acc x => match acc with | none => some x | some m => some (max m x)) none

def minOptionInt (xs : List Int) : Option Int :=
  xs.foldl (fun acc x => match acc with | none => some x | some m => some (min m x)) none

private theorem foldl_maxOptionInt_some (m : Int) (xs : List Int) :
    ∃ r, xs.foldl (fun acc x => match acc with | none => some x | some y => some (max y x)) (some m) = some r ∧
      (r = m ∨ r ∈ xs) ∧ m ≤ r ∧ (∀ x ∈ xs, x ≤ r) := by
  induction xs generalizing m with
  | nil => exact ⟨m, rfl, Or.inl rfl, le_rfl, by simp⟩
  | cons a xs ih =>
      simp only [List.foldl_cons]
      obtain ⟨r, hfold, hmem, hmr, hall⟩ := ih (max m a)
      refine ⟨r, hfold, ?_, (le_max_left m a).trans hmr, ?_⟩
      · rcases hmem with rfl | hmem
        · rcases max_choice m a with hm | ha
          · exact Or.inl hm
          · exact Or.inr (by simp [ha])
        · exact Or.inr (List.mem_cons_of_mem a hmem)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (le_max_right m x).trans hmr
        · exact hall x hx

private theorem foldl_minOptionInt_some (m : Int) (xs : List Int) :
    ∃ r, xs.foldl (fun acc x => match acc with | none => some x | some y => some (min y x)) (some m) = some r ∧
      (r = m ∨ r ∈ xs) ∧ r ≤ m ∧ (∀ x ∈ xs, r ≤ x) := by
  induction xs generalizing m with
  | nil => exact ⟨m, rfl, Or.inl rfl, le_rfl, by simp⟩
  | cons a xs ih =>
      simp only [List.foldl_cons]
      obtain ⟨r, hfold, hmem, hrm, hall⟩ := ih (min m a)
      refine ⟨r, hfold, ?_, hrm.trans (min_le_left m a), ?_⟩
      · rcases hmem with rfl | hmem
        · rcases min_choice m a with hm | ha
          · exact Or.inl hm
          · exact Or.inr (by simp [ha])
        · exact Or.inr (List.mem_cons_of_mem a hmem)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrm.trans (min_le_right m x)
        · exact hall x hx

theorem maxOptionInt_eq_none_iff (xs : List Int) : maxOptionInt xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [maxOptionInt]
  | cons a xs =>
      simp only [maxOptionInt, List.foldl_cons]
      obtain ⟨r, hfold, _⟩ := foldl_maxOptionInt_some a xs
      simp [hfold]

theorem minOptionInt_eq_none_iff (xs : List Int) : minOptionInt xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [minOptionInt]
  | cons a xs =>
      simp only [minOptionInt, List.foldl_cons]
      obtain ⟨r, hfold, _⟩ := foldl_minOptionInt_some a xs
      simp [hfold]

theorem maxOptionInt_eq_some {xs : List Int} {m : Int} (h : maxOptionInt xs = some m) :
    m ∈ xs ∧ ∀ x ∈ xs, x ≤ m := by
  cases xs with
  | nil => simp [maxOptionInt] at h
  | cons a xs =>
      simp only [maxOptionInt, List.foldl_cons] at h
      obtain ⟨r, hfold, hmem, hle, hall⟩ := foldl_maxOptionInt_some a xs
      rw [hfold] at h
      injection h with hr
      subst r
      refine ⟨?_, ?_⟩
      · rcases hmem with rfl | hmem
        · simp
        · simp [hmem]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact hall x hx

theorem minOptionInt_eq_some {xs : List Int} {m : Int} (h : minOptionInt xs = some m) :
    m ∈ xs ∧ ∀ x ∈ xs, m ≤ x := by
  cases xs with
  | nil => simp [minOptionInt] at h
  | cons a xs =>
      simp only [minOptionInt, List.foldl_cons] at h
      obtain ⟨r, hfold, hmem, hle, hall⟩ := foldl_minOptionInt_some a xs
      rw [hfold] at h
      injection h with hr
      subst r
      refine ⟨?_, ?_⟩
      · rcases hmem with rfl | hmem
        · simp
        · simp [hmem]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact hall x hx

theorem lower_all_iff_maxOption (lowers : List Int) (z : Int) :
    (∀ l ∈ lowers, l ≤ z) ↔ match maxOptionInt lowers with | none => True | some m => m ≤ z := by
  cases h : maxOptionInt lowers with
  | none =>
      have he : lowers = [] := (maxOptionInt_eq_none_iff lowers).mp h
      subst lowers
      simp
  | some m =>
      obtain ⟨hm, hall⟩ := maxOptionInt_eq_some h
      exact ⟨fun f => f m hm, fun hmz l hl => (hall l hl).trans hmz⟩

theorem upper_all_iff_minOption (uppers : List Int) (z : Int) :
    (∀ u ∈ uppers, z ≤ u) ↔ match minOptionInt uppers with | none => True | some m => z ≤ m := by
  cases h : minOptionInt uppers with
  | none =>
      have he : uppers = [] := (minOptionInt_eq_none_iff uppers).mp h
      subst uppers
      simp
  | some m =>
      obtain ⟨hm, hall⟩ := minOptionInt_eq_some h
      exact ⟨fun f => f m hm, fun hzm u hu => hzm.trans (hall u hu)⟩

private theorem exists_above_all (bound : Int) (E : List Int) :
    ∃ z : Int, bound ≤ z ∧ ∀ e ∈ E, z ≠ e := by
  cases h : maxOptionInt E with
  | none =>
      have he : E = [] := (maxOptionInt_eq_none_iff E).mp h
      subst E
      exact ⟨bound, le_rfl, by simp⟩
  | some m =>
      obtain ⟨_, hall⟩ := maxOptionInt_eq_some h
      refine ⟨max bound (m + 1), le_max_left _ _, ?_⟩
      intro e he hze
      have hem := hall e he
      omega

private theorem exists_below_all (bound : Int) (E : List Int) :
    ∃ z : Int, z ≤ bound ∧ ∀ e ∈ E, z ≠ e := by
  cases h : minOptionInt E with
  | none =>
      have he : E = [] := (minOptionInt_eq_none_iff E).mp h
      subst E
      exact ⟨bound, le_rfl, by simp⟩
  | some m =>
      obtain ⟨_, hall⟩ := minOptionInt_eq_some h
      refine ⟨min bound (m - 1), min_le_left _ _, ?_⟩
      intro e he hze
      have hem := hall e he
      omega

private theorem exists_int_interval_avoiding {l u : Int} {E : List Int}
    (hlu : l ≤ u) (hwide : (E.length : Int) ≤ u - l) :
    ∃ z : Int, l ≤ z ∧ z ≤ u ∧ ∀ e ∈ E, z ≠ e := by
  classical
  let count : Nat := (u - l + 1).toNat
  let candidates : List Int := (List.range count).map (fun k : Nat => l + (k : Int))
  have hnodup : candidates.Nodup := by
    apply List.Nodup.map
    · intro a b hab
      simp only at hab
      omega
    · exact List.nodup_range
  have hlen : candidates.length = count := by simp [candidates]
  have hcount_gt : E.length < candidates.length := by
    rw [hlen]
    omega
  have hcard : E.toFinset.card < candidates.toFinset.card := by
    have h1 : E.toFinset.card ≤ E.length := List.toFinset_card_le E
    have h2 : candidates.toFinset.card = candidates.length := List.toFinset_card_of_nodup hnodup
    omega
  obtain ⟨z, hzC, hzE⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hz_list : z ∈ candidates := List.mem_toFinset.mp hzC
  simp only [candidates, List.mem_map, List.mem_range] at hz_list
  rcases hz_list with ⟨k, hk, rfl⟩
  refine ⟨l + (k : Int), by omega, by omega, ?_⟩
  intro e he heq
  apply hzE
  rw [heq]
  exact List.mem_toFinset.mpr he

/-- `(verdict, probedExcluded)`. Note `probedExcluded = false` whenever the interval
is unbounded on either side or strictly wider than `excluded.length`. -/
def liaHellyDecideWithProbe (guards : Bool) (lowers uppers excluded : List Int) : Bool × Bool :=
  if !guards then
    (false, false)
  else
    match maxOptionInt lowers, minOptionInt uppers with
    | none, _ => (true, false)
    | _, none => (true, false)
    | some l, some u =>
        if u < l then
          (false, false)
        else if (excluded.length : Int) ≤ u - l then
          (true, false)
        else
          let count : Nat := (u - l + 1).toNat
          let sat := (List.range count).any (fun k : Nat => !excluded.contains (l + (k : Int)))
          (sat, true)

def liaHellyDecide (guards : Bool) (lowers uppers excluded : List Int) : Bool :=
  (liaHellyDecideWithProbe guards lowers uppers excluded).1

theorem liaHelly_skips_E_when_wide {guards : Bool} {lowers uppers excluded : List Int}
    (h : match maxOptionInt lowers, minOptionInt uppers with
         | none, _ => True
         | _, none => True
         | some l, some u => u < l ∨ (excluded.length : Int) ≤ u - l) :
    (liaHellyDecideWithProbe guards lowers uppers excluded).2 = false := by
  cases guards with
  | false => simp [liaHellyDecideWithProbe]
  | true =>
      simp only [liaHellyDecideWithProbe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hl : maxOptionInt lowers <;> cases hu : minOptionInt uppers <;>
        simp [hl, hu] at h ⊢
      · rcases h with hlt | hwide
        · simp [hlt]
        · split_ifs <;> rfl

theorem liaHellyDecide_iff_exists (guards : Bool) (lowers uppers excluded : List Int) :
    liaHellyDecide guards lowers uppers excluded = true ↔
      (guards = true ∧ ∃ z : Int, satisfiesLiaConj lowers uppers excluded z) := by
  cases guards with
  | false => simp [liaHellyDecide, liaHellyDecideWithProbe]
  | true =>
      simp only [liaHellyDecide, liaHellyDecideWithProbe, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, true_and]
      have rewrite_conj : ∀ z : Int, satisfiesLiaConj lowers uppers excluded z ↔
          ((match maxOptionInt lowers with | none => True | some l => l ≤ z) ∧
           (match minOptionInt uppers with | none => True | some u => z ≤ u) ∧
           (∀ e ∈ excluded, z ≠ e)) := by
        intro z
        simp only [satisfiesLiaConj, lower_all_iff_maxOption, upper_all_iff_minOption]
      simp only [rewrite_conj]
      cases maxOptionInt lowers with
      | none =>
          cases minOptionInt uppers with
          | none =>
              obtain ⟨z, _, hze⟩ := exists_above_all 0 excluded
              exact iff_of_true rfl ⟨z, trivial, trivial, hze⟩
          | some u =>
              obtain ⟨z, hzu, hze⟩ := exists_below_all u excluded
              exact iff_of_true rfl ⟨z, trivial, hzu, hze⟩
      | some l =>
          cases minOptionInt uppers with
          | none =>
              obtain ⟨z, hzl, hze⟩ := exists_above_all l excluded
              exact iff_of_true rfl ⟨z, hzl, trivial, hze⟩
          | some u =>
              by_cases hlt : u < l
              · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
                intro z ⟨hlz, hzu, _⟩
                omega
              · have hlu : l ≤ u := by omega
                by_cases hwide : (excluded.length : Int) ≤ u - l
                · simp only [hlt, ↓reduceIte, hwide, true_iff]
                  exact exists_int_interval_avoiding hlu hwide
                · simp only [hlt, ↓reduceIte, hwide, List.any_eq_true, List.mem_range,
                    Bool.not_eq_true', ne_eq]
                  constructor
                  · rintro ⟨k, hk, hnotmem⟩
                    refine ⟨l + (k : Int), by omega, by omega, ?_⟩
                    intro e he heq
                    have hmem : (l + (k : Int)) ∈ excluded := heq ▸ he
                    have htrue : excluded.contains (l + (k : Int)) = true :=
                      List.contains_iff_mem.mpr hmem
                    rw [hnotmem] at htrue
                    cases htrue
                  · rintro ⟨z, hlz, hzu, hze⟩
                    refine ⟨(z - l).toNat, by omega, ?_⟩
                    have hzk : l + ↑(z - l).toNat = z := by omega
                    rw [hzk]
                    by_contra hcon
                    have htrue : excluded.contains z = true := by
                      cases hc : excluded.contains z <;> simp_all
                    exact hze z (List.contains_iff_mem.mp htrue) rfl

end CRV
