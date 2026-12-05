module

public import CrvBase
public import CrvBlock2

@[expose] public section

namespace CrvBlock4

/-! A deterministic association-list multiset for exclusion points.  Zero
counts are not retained, so the representation remains proportional to the
number of live exclusions. -/

abbrev ExclCounts := List (ℚ × Nat)

def lookup (x : ℚ) : ExclCounts → Nat
  | [] => 0
  | (y, n) :: xs => if x = y then n else lookup x xs

def adjust (f : Nat → Nat) (x : ℚ) : ExclCounts → ExclCounts
  | [] =>
      let n := f 0
      if n = 0 then [] else [(x, n)]
  | (y, n) :: xs =>
      if x = y then
        let n' := f n
        if n' = 0 then xs else (y, n') :: xs
      else (y, n) :: adjust f x xs

def Unique : ExclCounts → Prop
  | [] => True
  | (x, _) :: xs => x ∉ xs.map Prod.fst ∧ Unique xs

def Positive : ExclCounts → Prop
  | [] => True
  | (_, n) :: xs => 0 < n ∧ Positive xs

def lookupVisits (x : ℚ) : ExclCounts → Nat
  | [] => 0
  | (y, _) :: xs => if x = y then 1 else 1 + lookupVisits x xs

def adjustVisits (f : Nat → Nat) (x : ℚ) : ExclCounts → Nat
  | [] => 1
  | (y, _) :: xs => if x = y then 1 else 1 + adjustVisits f x xs

theorem mem_adjust_keys {x z : ℚ} (f : Nat → Nat) (table : ExclCounts)
    (h : z ∈ (adjust f x table).map Prod.fst) :
    z = x ∨ z ∈ table.map Prod.fst := by
  induction table with
  | nil =>
    by_cases hz : f 0 = 0
    · simp [adjust, hz] at h
    · exact Or.inl (by simpa [adjust, hz] using h)
  | cons p table ih =>
    obtain ⟨y, n⟩ := p
    by_cases hxy : x = y
    · subst y
      by_cases hz : f n = 0
      · have ht : z ∈ table.map Prod.fst := by simpa [adjust, hz] using h
        exact Or.inr (List.mem_cons_of_mem _ ht)
      · simpa [adjust, hz] using Or.inr (a := z = x) h
    · simp only [adjust, hxy, ite_false, List.map_cons, List.mem_cons] at h ⊢
      rcases h with hz | hz
      · exact Or.inr (Or.inl hz)
      · exact (ih hz).imp id Or.inr

theorem adjust_unique (f : Nat → Nat) (x : ℚ) (table : ExclCounts)
    (hu : Unique table) : Unique (adjust f x table) := by
  induction table with
  | nil => by_cases h : f 0 = 0 <;> simp [Unique, adjust, h]
  | cons p table ih =>
      rcases p with ⟨y, n⟩
      rcases hu with ⟨hy, ht⟩
      by_cases hxy : x = y
      · subst x
        by_cases hz : f n = 0 <;> simp [Unique, adjust, hz, hy, ht]
      · simp only [adjust, hxy, ↓reduceIte, Unique]
        constructor
        · intro hm
          have hm' := mem_adjust_keys f table hm
          rcases hm' with rfl | hm'
          · exact hxy rfl
          · exact hy hm'
        · exact ih ht

theorem adjust_positive (f : Nat → Nat) (x : ℚ) (table : ExclCounts)
    (hp : Positive table) : Positive (adjust f x table) := by
  induction table with
  | nil => by_cases h : f 0 = 0 <;> simp [Positive, adjust, h, Nat.pos_of_ne_zero]
  | cons p table ih =>
    rcases p with ⟨y, n⟩
    rcases hp with ⟨hn, ht⟩
    by_cases hxy : x = y
    · subst x
      by_cases hz : f n = 0 <;> simp [Positive, adjust, hz, ht, Nat.pos_of_ne_zero]
    · simp only [adjust, hxy, ite_false, Positive]
      exact ⟨hn, ih ht⟩

theorem lookupVisits_le_length (x : ℚ) (table : ExclCounts) :
    lookupVisits x table ≤ table.length := by
  induction table with
  | nil => simp [lookupVisits]
  | cons p table ih =>
      rcases p with ⟨y, n⟩
      by_cases h : x = y <;> simp [lookupVisits, h]; omega

theorem adjustVisits_le_length_add_one (f : Nat → Nat) (x : ℚ)
    (table : ExclCounts) :
    adjustVisits f x table ≤ table.length + 1 := by
  induction table with
  | nil => simp [adjustVisits]
  | cons p table ih =>
      rcases p with ⟨y, n⟩
      by_cases h : x = y <;> simp [adjustVisits, h]; omega

theorem lookup_entry {x : ℚ} {n : Nat} (table : ExclCounts)
    (hu : Unique table) (hm : (x, n) ∈ table) : lookup x table = n := by
  induction table with
  | nil => simp at hm
  | cons p table ih =>
      rcases p with ⟨y, m⟩
      rcases hu with ⟨hy, ht⟩
      by_cases hxy : x = y
      · subst y
        rcases List.mem_cons.mp hm with h | hm
        · have hn' : n = m := congrArg Prod.snd h
          simp [lookup, hn']
        · exact (hy (List.mem_map.mpr ⟨(x, n), hm, rfl⟩)).elim
      · have hm' : (x, n) ∈ table := by simpa [hxy] using hm
        simp [lookup, hxy, ih ht hm']

theorem unique_keys_nodup (table : ExclCounts) (hu : Unique table) :
    (table.map Prod.fst).Nodup := by
  induction table with
  | nil => simp
  | cons p table ih =>
      rcases p with ⟨x, n⟩
      rcases hu with ⟨hx, ht⟩
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨hx, ih ht⟩

private theorem positive_entry {table : ExclCounts} {x : ℚ} {n : Nat}
    (hp : Positive table) (hm : (x, n) ∈ table) : 0 < n := by
  induction table with
  | nil => simp at hm
  | cons p table ih =>
    obtain ⟨y, m⟩ := p
    obtain ⟨hn, ht⟩ := hp
    rcases List.mem_cons.1 hm with he | hm
    · have hnm : n = m := congrArg Prod.snd he
      exact hnm ▸ hn
    · exact ih ht hm

theorem length_le_live (table : ExclCounts) (live : List ℚ) (hu : Unique table)
    (hp : Positive table)
    (hcount : ∀ x, lookup x table = live.count x) :
    table.length ≤ live.length := by
  have hsub : table.map Prod.fst ⊆ live := by
   intro x hx
   rcases List.mem_map.1 hx with ⟨p, hm, rfl⟩
   rcases p with ⟨x, n⟩
   have hn := positive_entry hp hm
   have hc := hcount x
   have hcnt : 0 < live.count x := by
    rw [← hc, lookup_entry table hu hm]
    exact hn
   exact (List.count_pos_iff.mp hcnt)
  have hk := (unique_keys_nodup table hu).length_le_of_subset hsub
  simpa using hk


theorem lookup_eq_zero_of_not_mem {x : ℚ} :
    ∀ table : ExclCounts, x ∉ table.map Prod.fst → lookup x table = 0 := by
  intro table
  induction table with
  | nil => simp [lookup]
  | cons p table ih =>
      rcases p with ⟨z, n⟩
      intro h
      have hzx : x ≠ z := by
        intro e
        apply h
        simp [e]
      simp [lookup, hzx, ih (fun hx => h (by simp [hx]))]

theorem lookup_adjust (f : Nat → Nat) (x y : ℚ) (table : ExclCounts)
    (hu : Unique table) :
    lookup y (adjust f x table) =
      if y = x then f (lookup y table) else lookup y table := by
  induction table with
  | nil =>
      by_cases h : y = x <;> by_cases hz : f 0 = 0 <;> simp [lookup, adjust, h, hz]
  | cons p table ih =>
      rcases p with ⟨z, n⟩
      rcases hu with ⟨huniq, hut⟩
      by_cases hxy : x = z
      · subst z
        by_cases hy : y = x
        · subst y
          have hx0 := lookup_eq_zero_of_not_mem table huniq
          by_cases hz : f n = 0 <;> simp [lookup, adjust, hz, hx0]
        · have hx0 := lookup_eq_zero_of_not_mem table huniq
          by_cases hz : f n = 0
          · simp [lookup, adjust, hy, hz]
          · simp [lookup, adjust, hy, hz]
      · by_cases hyz : y = z
        · subst y
          have hzx : z ≠ x := fun h => hxy h.symm
          simp [lookup, adjust, hxy, hzx]
        · simp [lookup, adjust, hxy, hyz, ih hut]

theorem lookup_adjust_same (f : Nat → Nat) (x : ℚ) (table : ExclCounts) :
    Unique table → lookup x (adjust f x table) = f (lookup x table) := by
  intro h
  simpa using lookup_adjust f x x table h

theorem lookup_adjust_other (f : Nat → Nat) {x y : ℚ} (h : y ≠ x)
    (table : ExclCounts) (hu : Unique table) :
    lookup y (adjust f x table) = lookup y table := by
  simpa [h] using lookup_adjust f x y table hu

theorem lookup_zero_absent (x : ℚ) (table : ExclCounts)
    (hu : Unique table) (h : lookup x table = 0) :
    lookup x (adjust (fun n => n + 1) x table) = 1 := by
  simpa [h] using lookup_adjust_same (fun n => n + 1) x table hu

end CrvBlock4
