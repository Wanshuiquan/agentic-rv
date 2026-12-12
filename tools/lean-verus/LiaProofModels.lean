module

public import CrvBlock5.LiaHelly
import all CrvBlock5.LiaHelly
@[expose] public section

namespace LeanVerus.LiaProofs

def seq_max_int (xs : List Int) : Int :=
  if (xs.length : Int) ≤ 1 then xs.headD 0
  else
    let m := seq_max_int xs.dropLast
    let last := xs.getLastD 0
    if m ≥ last then m else last
termination_by xs.length
decreasing_by simp only [List.length_dropLast]; omega

def seq_min_int (xs : List Int) : Int :=
  if (xs.length : Int) ≤ 1 then xs.headD 0
  else
    let m := seq_min_int xs.dropLast
    let last := xs.getLastD 0
    if m ≤ last then m else last
termination_by xs.length
decreasing_by simp only [List.length_dropLast]; omega

private theorem maxList_correct (xs : List Int) (hpos : xs ≠ []) :
    (∀ x ∈ xs, x ≤ seq_max_int xs) ∧ seq_max_int xs ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys a ih =>
    cases ys with
    | nil => simp [seq_max_int]
    | cons b ys =>
      have hlen : ¬ (((b :: ys) ++ [a]).length : Int) ≤ 1 := by simp
      rw [seq_max_int, ite_eq_right hlen, List.dropLast_concat, List.getLastD_concat]
      have h := ih (by simp)
      have hmax : (if seq_max_int (b :: ys) ≥ a then seq_max_int (b :: ys) else a) =
          max (seq_max_int (b :: ys)) a := by
        split_ifs with hle
        · exact (max_eq_left hle).symm
        · exact (max_eq_right (le_of_not_ge hle)).symm
      rw [hmax]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (h.1 _ hx).trans (le_max_left _ _)
        · simp only [List.mem_singleton] at hx
          exact hx ▸ le_max_right _ _
      · rcases max_choice (seq_max_int (b :: ys)) a with he | he
        · exact he.symm ▸ List.mem_append_left _ h.2
        · exact he.symm ▸ List.mem_append_right _ (List.mem_singleton_self a)

private theorem minList_correct (xs : List Int) (hpos : xs ≠ []) :
    (∀ x ∈ xs, seq_min_int xs ≤ x) ∧ seq_min_int xs ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys a ih =>
    cases ys with
    | nil => simp [seq_min_int]
    | cons b ys =>
      have hlen : ¬ (((b :: ys) ++ [a]).length : Int) ≤ 1 := by simp
      rw [seq_min_int, ite_eq_right hlen, List.dropLast_concat, List.getLastD_concat]
      have h := ih (by simp)
      have hmin : (if seq_min_int (b :: ys) ≤ a then seq_min_int (b :: ys) else a) =
          min (seq_min_int (b :: ys)) a := by
        split_ifs with hle
        · exact (min_eq_left hle).symm
        · exact (min_eq_right (le_of_not_ge hle)).symm
      rw [hmin]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (min_le_left _ _).trans (h.1 _ hx)
        · simp only [List.mem_singleton] at hx
          exact hx ▸ min_le_right _ _
      · rcases min_choice (seq_min_int (b :: ys)) a with he | he
        · exact he.symm ▸ List.mem_append_left _ h.2
        · exact he.symm ▸ List.mem_append_right _ (List.mem_singleton_self a)

/-- The nonempty Rust extremum view agrees with the option-valued Lean
extrema used to determine whether discrete Helly needs to scan exclusions. -/
theorem seqMax_value (xs : List Int) (hpos : xs ≠ []) :
    CRV.maxOptionInt xs = some (seq_max_int xs) := by
  cases hmax : CRV.maxOptionInt xs with
  | none => exact (hpos ((CRV.maxOptionInt_eq_none_iff xs).mp hmax)).elim
  | some m =>
    have leanCorrect := CRV.maxOptionInt_eq_some hmax
    have modelCorrect := maxList_correct xs hpos
    have he := le_antisymm (modelCorrect.1 m leanCorrect.1) (leanCorrect.2 _ modelCorrect.2)
    exact congrArg some he

theorem seqMin_value (xs : List Int) (hpos : xs ≠ []) :
    CRV.minOptionInt xs = some (seq_min_int xs) := by
  cases hmin : CRV.minOptionInt xs with
  | none => exact (hpos ((CRV.minOptionInt_eq_none_iff xs).mp hmin)).elim
  | some m =>
    have leanCorrect := CRV.minOptionInt_eq_some hmin
    have modelCorrect := minList_correct xs hpos
    have he := le_antisymm (leanCorrect.2 _ modelCorrect.2) (modelCorrect.1 m leanCorrect.1)
    exact congrArg some he

theorem lemma_seq_max_int_spec (xs : List Int) (hpos : (xs.length : Int) > 0) :
    (∀ i : Fin xs.length, xs.get i ≤ seq_max_int xs) ∧
    (∃ i : Fin xs.length, xs.get i = seq_max_int xs) := by
  have hn := List.length_pos_iff.mp (by exact_mod_cast hpos)
  have he := maxList_correct xs hn
  exact ⟨fun i => he.1 _ (List.get_mem _ _), List.mem_iff_get.mp he.2⟩

theorem lemma_seq_min_int_spec (xs : List Int) (hpos : (xs.length : Int) > 0) :
    (∀ i : Fin xs.length, seq_min_int xs ≤ xs.get i) ∧
    (∃ i : Fin xs.length, xs.get i = seq_min_int xs) := by
  have hn := List.length_pos_iff.mp (by exact_mod_cast hpos)
  have he := minList_correct xs hn
  exact ⟨fun i => he.1 _ (List.get_mem _ _), List.mem_iff_get.mp he.2⟩

theorem lemma_exists_above_all (bound : Int) (excl : List Int) :
    ∃ z, bound ≤ z ∧ ¬ z ∈ excl := by
  obtain ⟨z, hz, he⟩ := CRV.exists_above_all bound excl
  exact ⟨z, hz, fun hz' => he z hz' rfl⟩

theorem lemma_exists_below_all (bound : Int) (excl : List Int) :
    ∃ z, z ≤ bound ∧ ¬ z ∈ excl := by
  obtain ⟨z, hz, he⟩ := CRV.exists_below_all bound excl
  exact ⟨z, hz, fun hz' => he z hz' rfl⟩

theorem lemma_seq_pigeonhole (s excl : List Int) (hwide : (s.length : Int) > (excl.length : Int))
    (distinct : ∀ i j : Fin s.length, i < j → s.get i ≠ s.get j) :
    ∃ k : Fin s.length, ¬ s.get k ∈ excl := by
  have nodup : s.Nodup := List.pairwise_iff_get.mpr distinct
  by_contra hn
  push Not at hn
  have hsub : s ⊆ excl := by
    intro x h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
    exact hn i
  have hlen : s.length ≤ excl.length := nodup.length_le_of_subset hsub
  omega

theorem lemma_int_interval_pigeonhole (l u : Int) (excl : List Int)
    (hlu : l ≤ u) (hwide : (excl.length : Int) ≤ u - l) :
    ∃ z, l ≤ z ∧ z ≤ u ∧ ¬ z ∈ excl := by
  obtain ⟨z, hl, hu, he⟩ := CRV.exists_int_interval_avoiding hlu hwide
  exact ⟨z, hl, hu, fun hm => he z hm rfl⟩

end LeanVerus.LiaProofs
