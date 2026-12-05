module

public import CrvBase
public import CrvBlock1
public import CrvBlock2

@[expose] public section

namespace CRV

/-! One-dimensional linear arithmetic and the (finite) Boolean language used by
the sorted-cell construction.  The type parameter `V` is deliberately kept in
the syntax: later blocks use it for the ambient variable environment. -/
structure LinearAtom1D (K : Type*) where
  A : K
  B : K
  op : CmpOp
  deriving DecidableEq, Repr

namespace LinearAtom1D

def eval [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : LinearAtom1D K) (z : K) : Prop := a.op.eval (a.A * z) a.B

def root (a : LinearAtom1D ℚ) : Option ℚ :=
  if a.A = 0 then none else some (a.B / a.A)

end LinearAtom1D

inductive BoolLRA (K V : Type*) where
  | atom (a : LinearAtom1D K)
  | guard (b : Bool)
  | neg (p : BoolLRA K V)
  | conj (p q : BoolLRA K V)
  | disj (p q : BoolLRA K V)
  deriving Repr

namespace BoolLRA

def eval [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : K) : BoolLRA K V → Prop
  | .atom a => a.eval z
  | .guard b => b = true
  | .neg p => ¬ eval z p
  | .conj p q => eval z p ∧ eval z q
  | .disj p q => eval z p ∨ eval z q

def evalR (z : ℝ) : BoolLRA ℚ V → Prop
  | .atom a => a.op.eval ((a.A : ℝ) * z) (a.B : ℝ)
  | .guard b => b = true
  | .neg p => ¬ evalR z p
  | .conj p q => evalR z p ∧ evalR z q
  | .disj p q => evalR z p ∨ evalR z q

def evalBoolLRAQ (z : ℚ) (p : BoolLRA ℚ V) : Bool :=
  match p with
  | .atom a => decide (a.op.eval (a.A * z) a.B)
  | .guard b => b
  | .neg q => !(evalBoolLRAQ z q)
  | .conj q r => evalBoolLRAQ z q && evalBoolLRAQ z r
  | .disj q r => evalBoolLRAQ z q || evalBoolLRAQ z r

def evalBoolLRAR (z : ℝ) (p : BoolLRA ℚ V) : Prop :=
  evalR z p

def rootsOf : BoolLRA ℚ V → List ℚ
  | .atom a => a.root.toList
  | .guard _ => []
  | .neg p => rootsOf p
  | .conj p q => rootsOf p ++ rootsOf q
  | .disj p q => rootsOf p ++ rootsOf q

end BoolLRA

/-- Remove equal neighbors from a sorted list, retaining the first representative. -/
def dedupAfter [DecidableEq K] (prev : K) : List K → List K
  | [] => []
  | a :: as => if prev = a then dedupAfter prev as else a :: dedupAfter a as

def dedupSorted [DecidableEq K] : List K → List K
  | [] => []
  | a :: as => a :: dedupAfter a as

def sortDedup [LinearOrder K] (xs : List K) : List K :=
  dedupSorted (xs.mergeSort (fun a b => decide (a ≤ b)))

private theorem dedupAfter_sublist [DecidableEq K] (prev : K) (xs : List K) :
    (dedupAfter prev xs).Sublist xs := by
  induction xs generalizing prev with
  | nil => simp [dedupAfter]
  | cons a xs ih =>
      by_cases h : prev = a
      · simpa only [dedupAfter, ite_eq_left h] using (ih prev).cons a
      · simpa only [dedupAfter, ite_eq_right h] using (ih a).cons_cons a

private theorem mem_cons_dedupAfter [DecidableEq K] (p x : K) (xs : List K) :
    x ∈ p :: dedupAfter p xs ↔ x ∈ p :: xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
      by_cases h : p = a
      · subst a
        simpa [dedupAfter, List.mem_cons, or_assoc] using ih p
      · simp only [dedupAfter, ite_eq_right h, List.mem_cons] at ⊢
        specialize ih a
        simp only [List.mem_cons] at ih
        tauto

theorem mem_dedupSorted [DecidableEq K] {x : K} {xs : List K} :
    x ∈ dedupSorted xs ↔ x ∈ xs := by
  cases xs with
  | nil => rfl
  | cons a xs => exact mem_cons_dedupAfter a x xs

theorem mem_sortDedup [LinearOrder K] {x : K} {xs : List K} :
    x ∈ sortDedup xs ↔ x ∈ xs := by
  simp [sortDedup, mem_dedupSorted]

theorem sortDedup_length_le [LinearOrder K] (xs : List K) :
    (sortDedup xs).length ≤ xs.length := by
  unfold sortDedup
  rw [← List.length_mergeSort (le := fun a b => decide (a ≤ b)) xs]
  generalize xs.mergeSort (fun a b => decide (a ≤ b)) = ys
  cases ys with
  | nil => simp [dedupSorted]
  | cons a ys => exact ((dedupAfter_sublist a ys).cons_cons a).length_le

theorem dedupSorted_pairwise [LinearOrder K] {xs : List K}
    (hs : xs.Pairwise (· ≤ ·)) : (dedupSorted xs).Pairwise (· < ·) := by
  cases xs with
  | nil => simp [dedupSorted]
  | cons a xs =>
    change List.Pairwise (· < ·) (a :: dedupAfter a xs)
    induction xs generalizing a with
    | nil => simp [dedupAfter]
    | cons b xs ih =>
      obtain ⟨hb, htail⟩ := List.pairwise_cons.mp hs
      by_cases h : a = b
      · subst b
        simpa [dedupAfter] using ih a htail
      · simp only [dedupAfter, ite_eq_right h]
        have hab : a < b := lt_of_le_of_ne (hb b (by simp)) h
        have hbs := ih b htail
        refine List.pairwise_cons.mpr ⟨?_, hbs⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp hbs).1 x hx)

theorem sortDedup_pairwise [LinearOrder K] (xs : List K) :
    (sortDedup xs).Pairwise (· < ·) := by
  apply dedupSorted_pairwise
  exact List.sortedLE_mergeSort.pairwise

theorem sortDedup_nodup [LinearOrder K] (xs : List K) :
    (sortDedup xs).Nodup :=
  (sortDedup_pairwise xs).imp (fun h => h.ne)

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Samples strictly to the right of a root, except at subsequent roots themselves. -/
def sampleTailK (a : K) : List K → List K
  | [] => [a + 1]
  | b :: bs => (a + b) / 2 :: b :: sampleTailK b bs

def samplePointsK : List K → List K
  | [] => [0]
  | a :: as => (a - 1) :: a :: sampleTailK a as

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem samplePointsK_nonempty (rs : List K) : samplePointsK rs ≠ [] := by
  cases rs <;> simp [samplePointsK]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sampleTailK_length (a : K) (rs : List K) :
    (sampleTailK a rs).length = 2 * rs.length + 1 := by
  induction rs generalizing a with
  | nil => rfl
  | cons b rs ih => simp only [sampleTailK, List.length_cons, ih]; omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem samplePointsK_length (rs : List K) :
    (samplePointsK rs).length = 2 * rs.length + 1 := by
  cases rs with
  | nil => rfl
  | cons a rs => simp only [samplePointsK, List.length_cons, sampleTailK_length]; omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mem_sampleTailK_of_mem (a : K) {r : K} {rs : List K} (hr : r ∈ rs) :
    r ∈ sampleTailK a rs := by
  induction rs generalizing a with
  | nil => simp at hr
  | cons b rs ih =>
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [sampleTailK]
      · simp [sampleTailK, ih b hr]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_samplePointsK_of_mem {r : K} {rs : List K} (hr : r ∈ rs) :
    r ∈ samplePointsK rs := by
  cases rs with
  | nil => simp at hr
  | cons a rs =>
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [samplePointsK]
      · simp [samplePointsK, mem_sampleTailK_of_mem a hr]

private theorem sampleTailK_pairwise (a : K) (rs : List K) (hs : (a :: rs).Pairwise (· < ·)) :
    (a :: sampleTailK a rs).Pairwise (· < ·) := by
  induction rs generalizing a with
  | nil => simp [sampleTailK]
  | cons b rs ih =>
      obtain ⟨h, ht⟩ := List.pairwise_cons.mp hs
      have hab := h b (by simp)
      have ham : a < (a + b) / 2 := by linarith
      have hmb : (a + b) / 2 < b := by linarith
      have htail := ih b ht
      have hm : ∀ x ∈ b :: sampleTailK b rs, (a + b) / 2 < x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hmb
        · exact hmb.trans ((List.pairwise_cons.mp htail).1 x hx)
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hm, htail⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ham
      · exact ham.trans (hm x hx)

theorem samplePointsK_pairwise (rs : List K) (hs : rs.Pairwise (· < ·)) :
    (samplePointsK rs).Pairwise (· < ·) := by
  cases rs with
  | nil => simp [samplePointsK]
  | cons a rs =>
      have htail := sampleTailK_pairwise a rs hs
      refine List.pairwise_cons.mpr ⟨?_, htail⟩
      have ha : a - 1 < a := by linarith
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ha.trans ((List.pairwise_cons.mp htail).1 x hx)

omit [Field K] [IsStrictOrderedRing K] in
/-- Equality of the two strict comparisons with the same boundary gives equality
of every comparison, including the two equality-sensitive comparisons. -/
theorem CmpOp.eval_congr_cell (op : CmpOp) {x y r : K}
    (h : (x < r ↔ y < r) ∧ (r < x ↔ r < y)) :
    op.eval x r ↔ op.eval y r := by
  obtain ⟨hl, hr⟩ := h
  have hle : x ≤ r ↔ y ≤ r := by simpa only [not_lt] using not_congr hr
  have hge : r ≤ x ↔ r ≤ y := by simpa only [not_lt] using not_congr hl
  have he : x = r ↔ y = r := by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hge]
  cases op <;> simp [CmpOp.eval, hl, hr, hle, hge, he]

omit [Field K] [IsStrictOrderedRing K] in
private theorem sameCell_below {x y r : K} (hx : x < r) (hy : y < r) :
    (x < r ↔ y < r) ∧ (r < x ↔ r < y) := by simp [hx, hy, hx.not_gt, hy.not_gt]

omit [Field K] [IsStrictOrderedRing K] in
private theorem sameCell_above {x y r : K} (hx : r < x) (hy : r < y) :
    (x < r ↔ y < r) ∧ (r < x ↔ r < y) := by
  simp [hx, hy, hx.not_gt, hy.not_gt]

private theorem sampleTailK_cover (a : K) (rs : List K) (hs : (a :: rs).Pairwise (· < ·))
    {z : K} (haz : a < z) :
    ∃ w ∈ sampleTailK a rs, a < w ∧
      ∀ r ∈ rs, (z < r ↔ w < r) ∧ (r < z ↔ r < w) := by
  induction rs generalizing a with
  | nil => exact ⟨a + 1, by simp [sampleTailK], by linarith, by simp⟩
  | cons b bs ih =>
      have hab := (List.pairwise_cons.mp hs).1 b (by simp)
      have ht := (List.pairwise_cons.mp hs).2
      rcases lt_trichotomy z b with hzb | rfl | hbz
      · have ham : a < (a + b) / 2 := by linarith
        have hmb : (a + b) / 2 < b := by linarith
        refine ⟨(a + b) / 2, by simp [sampleTailK], ham, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sameCell_below hzb hmb
        · have hbr := (List.pairwise_cons.mp ht).1 r hr
          exact sameCell_below (hzb.trans hbr) (hmb.trans hbr)
      · exact ⟨z, by simp [sampleTailK], hab, by simp⟩
      · obtain ⟨w, hw, hbw, hc⟩ := ih b ht hbz
        refine ⟨w, by simp [sampleTailK, hw], hab.trans hbw, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sameCell_above hbz hbw
        · exact hc r hr

/-- Each real point has a sample with the same comparison to every boundary.
The two strict comparisons encode the open cells and the singleton cells. -/
theorem samplePointsK_cover (rs : List K) (hs : rs.Pairwise (· < ·)) (z : K) :
    ∃ w ∈ samplePointsK rs, ∀ r ∈ rs, (z < r ↔ w < r) ∧ (r < z ↔ r < w) := by
  cases rs with
  | nil => exact ⟨0, by simp [samplePointsK], by simp⟩
  | cons a rs =>
      rcases lt_trichotomy z a with hza | rfl | haz
      · have hsa : a - 1 < a := by linarith
        refine ⟨a - 1, by simp [samplePointsK], ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sameCell_below hza hsa
        · have h := (List.pairwise_cons.mp hs).1 r hr
          exact sameCell_below (hza.trans h) (hsa.trans h)
      · exact ⟨z, by simp [samplePointsK], by simp⟩
      · obtain ⟨w, hw, haw, hc⟩ := sampleTailK_cover a rs hs haz
        refine ⟨w, by simp [samplePointsK, hw], ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sameCell_above haz haw
        · exact hc r hr

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sampleTailK_origin (a : K) (rs : List K) {w : K}
    (hw : w ∈ sampleTailK a rs) :
    (∃ r ∈ a :: rs, w = r) ∨ (∃ r ∈ a :: rs, w = r + 1) ∨
      (∃ r ∈ a :: rs, ∃ t ∈ a :: rs, w = (r + t) / 2) := by
  induction rs generalizing a with
  | nil => exact Or.inr (Or.inl ⟨a, by simp, by simpa [sampleTailK] using hw⟩)
  | cons b rs ih =>
      rcases (show w = (a + b) / 2 ∨ w = b ∨ w ∈ sampleTailK b rs by
        simpa [sampleTailK] using hw) with h | h | h
      · exact Or.inr (Or.inr ⟨a, by simp, b, by simp, h⟩)
      · exact Or.inl ⟨b, by simp, h⟩
      · rcases ih b h with ⟨r, hr, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, t, ht, h⟩
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr, h⟩
        · exact Or.inr (Or.inl ⟨r, List.mem_cons_of_mem _ hr, h⟩)
        · exact Or.inr (Or.inr ⟨r, List.mem_cons_of_mem _ hr, t, List.mem_cons_of_mem _ ht, h⟩)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem samplePointsK_origin (rs : List K) {w : K} (hw : w ∈ samplePointsK rs) :
    (rs = [] ∧ w = 0) ∨ (∃ r ∈ rs, w = r) ∨ (∃ r ∈ rs, w = r - 1) ∨
      (∃ r ∈ rs, w = r + 1) ∨ (∃ r ∈ rs, ∃ t ∈ rs, w = (r + t) / 2) := by
  cases rs with
  | nil => exact Or.inl ⟨rfl, by simpa [samplePointsK] using hw⟩
  | cons a rs =>
      rcases (show w = a - 1 ∨ w = a ∨ w ∈ sampleTailK a rs by
        simpa [samplePointsK] using hw) with h | h | h
      · exact Or.inr (Or.inr (Or.inl ⟨a, by simp, h⟩))
      · exact Or.inr (Or.inl ⟨a, by simp, h⟩)
      · rcases sampleTailK_origin a rs h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- An atom is constant on every cell of a boundary set containing its root.
For an atom with zero coefficient, the boundary condition is vacuous. -/
theorem sorted_cell_sign_invariant (a : LinearAtom1D K) (rs : List K) {x y : K}
    (hroot : a.A ≠ 0 → a.B / a.A ∈ rs)
    (hc : ∀ r ∈ rs, (x < r ↔ y < r) ∧ (r < x ↔ r < y)) :
    a.eval x ↔ a.eval y := by
  rw [LinearAtom1D.eval, LinearAtom1D.eval, ← signSplit_sound, ← signSplit_sound]
  by_cases h : a.A = 0
  · simp [signSplitEval, h]
  · have hh := hc _ (hroot h)
    by_cases hpos : 0 < a.A
    · simpa [signSplitEval, hpos] using a.op.eval_congr_cell hh
    · simpa [signSplitEval, hpos, h] using a.op.rev.eval_congr_cell hh

end OrderedField

def samplePointsQ (rs : List ℚ) : List ℚ := samplePointsK (sortDedup rs)

theorem samplePointsQ_nonempty (rs : List ℚ) : samplePointsQ rs ≠ [] :=
  samplePointsK_nonempty _

theorem samplePointsQ_length (rs : List ℚ) :
    (samplePointsQ rs).length = 2 * (sortDedup rs).length + 1 :=
  samplePointsK_length _

theorem samplePointsQ_length_le (rs : List ℚ) :
    (samplePointsQ rs).length ≤ 2 * rs.length + 1 := by
  rw [samplePointsQ_length]
  have := sortDedup_length_le rs
  omega

theorem samplePointsQ_strictMono (rs : List ℚ) :
    List.Pairwise (· < ·) (samplePointsQ rs) :=
  samplePointsK_pairwise _ (sortDedup_pairwise rs)

theorem mem_samplePointsQ_of_mem (rs : List ℚ) {r : ℚ} (h : r ∈ rs) :
    r ∈ samplePointsQ rs :=
  mem_samplePointsK_of_mem (mem_sortDedup.mpr h)

def BoolLRA.cast : BoolLRA ℚ V → BoolLRA ℝ V
  | .atom a => .atom ⟨a.A, a.B, a.op⟩
  | .guard b => .guard b
  | .neg p => .neg p.cast
  | .conj p q => .conj p.cast q.cast
  | .disj p q => .disj p.cast q.cast

abbrev evalBoolLRAR (p : BoolLRA ℝ V) (z : ℝ) : Prop := p.eval z
abbrev evalBoolLRAQ (p : BoolLRA ℚ V) (z : ℚ) : Bool := p.evalBoolLRAQ z
abbrev rootsOf (p : BoolLRA ℚ V) : List ℚ := p.rootsOf

theorem BoolLRA.cast_eval (p : BoolLRA ℚ V) (z : ℝ) :
    p.cast.eval z ↔ p.evalR z := by
  induction p <;> simp [BoolLRA.cast, BoolLRA.eval, LinearAtom1D.eval, BoolLRA.evalR, *]

theorem CmpOp.ratCast_eval (op : CmpOp) (a b : ℚ) :
    op.eval (a : ℝ) (b : ℝ) ↔ op.eval a b := by
  cases op <;> simp [CmpOp.eval]

theorem BoolLRA.evalBoolLRAQ_iff (p : BoolLRA ℚ V) (z : ℚ) :
    p.evalBoolLRAQ z = true ↔ p.evalR (z : ℝ) := by
  induction p <;> simp [BoolLRA.evalBoolLRAQ, BoolLRA.evalR, ← Rat.cast_mul,
    CmpOp.ratCast_eval, Bool.eq_false_iff, *]

private theorem cast_sampleTailK (a : ℚ) (rs : List ℚ) :
    (sampleTailK a rs).map (fun q : ℚ => (q : ℝ)) =
      sampleTailK (a : ℝ) (rs.map fun q : ℚ => (q : ℝ)) := by
  induction rs generalizing a with
  | nil => norm_num [sampleTailK]
  | cons b rs ih => norm_num [sampleTailK, ih]

theorem cast_samplePointsK (rs : List ℚ) :
    (samplePointsK rs).map (fun q : ℚ => (q : ℝ)) =
      samplePointsK (rs.map fun q : ℚ => (q : ℝ)) := by
  cases rs <;> norm_num [samplePointsK, cast_sampleTailK]

theorem BoolLRA.evalR_congr_cell (p : BoolLRA ℚ V) (rs : List ℚ) {x y : ℝ}
    (hr : ∀ a ∈ p.rootsOf, a ∈ rs)
    (hc : ∀ a ∈ rs, (x < (a : ℝ) ↔ y < (a : ℝ)) ∧ ((a : ℝ) < x ↔ (a : ℝ) < y)) :
    p.evalR x ↔ p.evalR y := by
  induction p with
  | atom a =>
      change (LinearAtom1D.mk (a.A : ℝ) (a.B : ℝ) a.op).eval x ↔ _
      apply sorted_cell_sign_invariant _ (rs.map fun q : ℚ => (q : ℝ))
      · intro h
        change (a.A : ℝ) ≠ 0 at h
        have hq : a.A ≠ 0 := by exact_mod_cast h
        exact List.mem_map.mpr ⟨a.B / a.A, hr _ (by simp [BoolLRA.rootsOf, LinearAtom1D.root, hq]),
          Rat.cast_div ..⟩
      · intro r hr'
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
        exact hc q hq
  | guard b => rfl
  | neg p ih => exact not_congr (ih hr)
  | conj p q ihp ihq =>
      exact and_congr (ihp (fun a ha => hr a (List.mem_append_left _ ha)))
        (ihq (fun a ha => hr a (List.mem_append_right _ ha)))
  | disj p q ihp ihq =>
      exact or_congr (ihp (fun a ha => hr a (List.mem_append_left _ ha)))
        (ihq (fun a ha => hr a (List.mem_append_right _ ha)))

theorem sorted_cell_rqc_complete_Q_to_R_of_roots (p : BoolLRA ℚ V) (rs : List ℚ)
    (hr : ∀ a ∈ p.rootsOf, a ∈ rs) :
    (∃ z : ℝ, p.evalR z) ↔ (samplePointsQ rs).any (evalBoolLRAQ p) = true := by
  constructor
  · rintro ⟨z, hz⟩
    let b := sortDedup rs
    let br := b.map (fun q : ℚ => (q : ℝ))
    have hsorted : br.Pairwise (· < ·) := by
      simpa [br, b, List.pairwise_map, Function.onFun] using sortDedup_pairwise rs
    obtain ⟨w, hw, hc⟩ := samplePointsK_cover br hsorted z
    rw [← cast_samplePointsK b] at hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    refine List.any_eq_true.mpr ⟨q, hq, (p.evalBoolLRAQ_iff q).mpr ?_⟩
    exact (p.evalR_congr_cell rs hr (fun a ha => hc (a : ℝ)
      (List.mem_map.mpr ⟨a, mem_sortDedup.mpr ha, rfl⟩))).mp hz
  · intro h
    obtain ⟨q, _, hq⟩ := List.any_eq_true.mp h
    exact ⟨(q : ℝ), (p.evalBoolLRAQ_iff q).mp hq⟩

theorem sorted_cell_rqc_complete_Q_to_R (p : BoolLRA ℚ V) :
    (∃ z : ℝ, evalBoolLRAR p.cast z) ↔
      (samplePointsQ (rootsOf p)).any (evalBoolLRAQ p) = true := by
  simpa only [evalBoolLRAR, BoolLRA.cast_eval] using
    sorted_cell_rqc_complete_Q_to_R_of_roots p (rootsOf p) (fun _ h => h)

end CRV
