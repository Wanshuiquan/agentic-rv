module

public import CrvBase
public import CrvBlock2
public import CrvBlock4.DualScan
public import CrvBlock4.QueueCost
public import CrvBlock4.WindowChain

@[expose] public section

namespace CRV

def LowerBound.holdsReal (l : LowerBound ℚ) (x : ℝ) : Prop :=
  (castLower l).satisfies x

def UpperBound.holdsReal (u : UpperBound ℚ) (x : ℝ) : Prop :=
  (castUpper u).satisfies x

end CRV

namespace CrvBlock4

open RV CRV

/-! # Online Incremental Shared-Witness `Since` (`Q-CROSS` / §1)

Formalizes:
- `SharedSinceInput`, `boundsNonemptyQ`, `sharedSinceSpec`, and `sharedSinceSpec_iff_exists`;
- Algorithm 1A (`OneSidedSharedSinceDeque`): Dominance Lemma 1.1 (`oneSided_dominance`),
  4-step transition (prefix elevation to newest dominated timestamp, back dominance pop,
  front expiry, optional `constUpper` non-emptiness check), invariant preservation, correctness,
  and `≤ 3n` amortized queue work bound;
- Algorithm 1B (`TwoSidedSharedSince`): Helly pairwise decomposition (Theorem 1.2),
  suffix conflict cutoff `jCut` via `alphaLDeque` / `alphaUDeque` (Lemma 1.3),
  strict Step 1 (`α_i`) before Step 2 (`β_i`) separation for tied timestamps, and
  `pending -> mature` delayed activation for arbitrary intervals `I`.
-/

/-- Per-event constraints induced by `α(x) S_I β(x)`. -/
structure SharedSinceInput where
  ts : ℚ
  alphaGuard : Bool
  alphaLo : Option (LowerBound ℚ)
  alphaHi : Option (UpperBound ℚ)
  betaGuard : Bool
  betaLo : Option (LowerBound ℚ)
  betaHi : Option (UpperBound ℚ)
  deriving DecidableEq, Repr

def effectiveAlphaLo (e : SharedSinceInput) : LowerBound ℚ := e.alphaLo.getD .negInf
def effectiveAlphaHi (e : SharedSinceInput) : UpperBound ℚ := e.alphaHi.getD .posInf
def effectiveBetaLo (e : SharedSinceInput) : LowerBound ℚ := e.betaLo.getD .negInf
def effectiveBetaHi (e : SharedSinceInput) : UpperBound ℚ := e.betaHi.getD .posInf

/-- Computable non-emptiness test for a rational lower/upper bound pair over `ℝ`,
    correctly rejecting strict finite ties `(v, s1), (v, s2)` unless `s1 = false ∧ s2 = false`. -/
def boundsNonemptyQ (l : LowerBound ℚ) (u : UpperBound ℚ) : Bool :=
  match l, u with
  | .negInf, _ => true
  | _, .posInf => true
  | .finite lv ls, .finite uv us =>
      if lv < uv then true
      else if uv < lv then false
      else !(ls || us)

private theorem boundsNonemptyQ_eq_hellyDecideQ (l : LowerBound ℚ) (u : UpperBound ℚ) :
    boundsNonemptyQ l u = hellyDecideQ true [l] [u] [] := by
  cases l <;> cases u <;>
    simp [boundsNonemptyQ, hellyDecideQ, hellyDecideK, hellyDecideBounds]

theorem boundsNonemptyQ_iff_exists_real (l : LowerBound ℚ) (u : UpperBound ℚ) :
    boundsNonemptyQ l u = true ↔ ∃ x : ℝ, l.holdsReal x ∧ u.holdsReal x := by
  rw [boundsNonemptyQ_eq_hellyDecideQ, hellyDecideQ_iff_exists_real]
  simp [satisfiesConjR, satisfiesConj, LowerBound.holdsReal, UpperBound.holdsReal]

theorem boundsNonemptyQ_anti_left {l₁ l₂ : LowerBound ℚ} (hl : l₁ ≤ l₂) (u : UpperBound ℚ)
    (h : boundsNonemptyQ l₂ u = true) : boundsNonemptyQ l₁ u = true := by
  rw [boundsNonemptyQ_iff_exists_real] at h ⊢
  obtain ⟨x, hl2, hu⟩ := h
  have hmax : maxLower (castLower l₁) (castLower l₂) = castLower l₂ := by
    have hle : castLower l₁ ≤ castLower l₂ := by
      cases l₁ with
      | negInf => exact leLower_negInf _
      | finite a sa =>
        cases l₂ with
        | negInf =>
          have hbot : LowerBound.finite a sa = .negInf := le_antisymm hl (leLower_negInf _)
          cases hbot
        | finite b sb =>
          change leLower (.finite a sa) (.finite b sb) at hl
          rw [leLower_finite] at hl
          change leLower (castLower (.finite a sa)) (castLower (.finite b sb))
          simp only [castLower]
          rw [leLower_finite]
          rcases hl with hlt | ⟨rfl, hs⟩
          · exact Or.inl (by exact_mod_cast hlt)
          · exact Or.inr ⟨rfl, hs⟩
    exact max_eq_right hle
  have hsat := (maxLower_satisfies (castLower l₁) (castLower l₂) x).mp (by rw [hmax]; exact hl2)
  exact ⟨x, hsat.1, hu⟩

theorem boundsNonemptyQ_mono_right {u₁ u₂ : UpperBound ℚ} (hu : u₁ ≤ u₂) (l : LowerBound ℚ)
    (h : boundsNonemptyQ l u₁ = true) : boundsNonemptyQ l u₂ = true := by
  rw [boundsNonemptyQ_iff_exists_real] at h ⊢
  obtain ⟨x, hl, hu1⟩ := h
  have hmin : minUpper (castUpper u₁) (castUpper u₂) = castUpper u₁ := by
    have hle : castUpper u₁ ≤ castUpper u₂ := by
      cases u₂ with
      | posInf => exact leUpper_posInf _
      | finite b sb =>
        cases u₁ with
        | posInf =>
          have htop_le : UpperBound.finite b sb ≤ UpperBound.posInf := leUpper_posInf _
          have htop : UpperBound.posInf = .finite b sb := le_antisymm hu htop_le
          cases htop
        | finite a sa =>
          change leUpper (.finite a sa) (.finite b sb) at hu
          rw [leUpper_finite] at hu
          change leUpper (castUpper (.finite a sa)) (castUpper (.finite b sb))
          simp only [castUpper]
          rw [leUpper_finite]
          rcases hu with hlt | ⟨rfl, hs⟩
          · exact Or.inl (by exact_mod_cast hlt)
          · exact Or.inr ⟨rfl, hs⟩
    exact min_eq_left hle
  have hsat := (minUpper_satisfies (castUpper u₁) (castUpper u₂) x).mp (by rw [hmin]; exact hu1)
  exact ⟨x, hl, hsat.2⟩

@[simp] theorem boundsNonemptyQ_negInf (u : UpperBound ℚ) :
    boundsNonemptyQ .negInf u = true := rfl

@[simp] theorem boundsNonemptyQ_posInf (l : LowerBound ℚ) :
    boundsNonemptyQ l .posInf = true := by cases l <;> rfl

def alphaValid (e : SharedSinceInput) : Bool :=
  e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) (effectiveAlphaHi e)

def betaValid (e : SharedSinceInput) : Bool :=
  e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) (effectiveBetaHi e)

def alphaHolds (e : SharedSinceInput) (x : ℝ) : Prop :=
  e.alphaGuard = true ∧ (effectiveAlphaLo e).holdsReal x ∧ (effectiveAlphaHi e).holdsReal x

def betaHolds (e : SharedSinceInput) (x : ℝ) : Prop :=
  e.betaGuard = true ∧ (effectiveBetaLo e).holdsReal x ∧ (effectiveBetaHi e).holdsReal x

theorem alphaValid_iff_exists (e : SharedSinceInput) :
    alphaValid e = true ↔ ∃ x : ℝ, alphaHolds e x := by
  simp only [alphaValid, Bool.and_eq_true, boundsNonemptyQ_iff_exists_real, alphaHolds]
  constructor
  · rintro ⟨hg, x, hl, hu⟩; exact ⟨x, hg, hl, hu⟩
  · rintro ⟨x, hg, hl, hu⟩; exact ⟨hg, x, hl, hu⟩

theorem betaValid_iff_exists (e : SharedSinceInput) :
    betaValid e = true ↔ ∃ x : ℝ, betaHolds e x := by
  simp only [betaValid, Bool.and_eq_true, boundsNonemptyQ_iff_exists_real, betaHolds]
  constructor
  · rintro ⟨hg, x, hl, hu⟩; exact ⟨x, hg, hl, hu⟩
  · rintro ⟨x, hg, hl, hu⟩; exact ⟨hg, x, hl, hu⟩

def anchorValidAt (I : RV.Interval) (hist : List SharedSinceInput) (j : Nat) : Bool :=
  match hist.getLast?, hist[j]? with
  | some lastEv, some anchorEv =>
      let suffix := hist.drop (j + 1)
      let lo := (suffix.map effectiveAlphaLo).foldl maxLower (effectiveBetaLo anchorEv)
      let hi := (suffix.map effectiveAlphaHi).foldl minUpper (effectiveBetaHi anchorEv)
      containsQ I (lastEv.ts - anchorEv.ts) &&
      anchorEv.betaGuard &&
      suffix.all (fun e => e.alphaGuard) &&
      boundsNonemptyQ lo hi
  | _, _ => false

/-- Reference semantics for `∃ x ∈ ℝ, α(x) S_I β(x)` over `hist`. -/
def sharedSinceSpec (I : RV.Interval) (hist : List SharedSinceInput) : Bool :=
  (List.range hist.length).any (anchorValidAt I hist)

private theorem foldl_maxLower_cons (b : LowerBound ℚ) (ls : List (LowerBound ℚ)) :
    ls.foldl maxLower b = (b :: ls).foldl maxLower .negInf := by
  simp [List.foldl_cons, maxLower_left_id]

private theorem foldl_minUpper_cons (u : UpperBound ℚ) (us : List (UpperBound ℚ)) :
    us.foldl minUpper u = (u :: us).foldl minUpper .posInf := by
  simp [List.foldl_cons, minUpper_left_id]

private theorem boundsNonemptyQ_foldl_iff (L : List (LowerBound ℚ)) (U : List (UpperBound ℚ)) :
    boundsNonemptyQ (L.foldl maxLower .negInf) (U.foldl minUpper .posInf) = true ↔
      ∃ x : ℝ, (∀ l ∈ L, l.holdsReal x) ∧ (∀ u ∈ U, u.holdsReal x) := by
  have h1 : boundsNonemptyQ (L.foldl maxLower .negInf) (U.foldl minUpper .posInf) =
      hellyDecideQ true L U [] := by
    simp [boundsNonemptyQ_eq_hellyDecideQ, hellyDecideQ, hellyDecideK]
  rw [h1, hellyDecideQ_iff_exists_real]
  simp [satisfiesConjR, satisfiesConj, LowerBound.holdsReal, UpperBound.holdsReal]

private theorem drop_mem_iff_idx {α : Type} (xs : List α) (j : Nat) (P : α → Prop) :
    (∀ e ∈ xs.drop (j + 1), P e) ↔ ∀ (k : Nat) (hk : k < xs.length), j < k → P xs[k] := by
  constructor
  · intro h k hk hjk
    have hmem : xs[k] ∈ xs.drop (j + 1) := by
      have hk' : k - (j + 1) < (xs.drop (j + 1)).length := by simp; omega
      have heq : (xs.drop (j + 1))[k - (j + 1)] = xs[k] := by
        rw [List.getElem_drop]
        congr 1
        omega
      rw [← heq]
      exact List.getElem_mem hk'
    exact h _ hmem
  · intro h e he
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he
    rw [List.getElem_drop]
    have hlt : j + 1 + m < xs.length := by simp at hm; omega
    exact h (j + 1 + m) hlt (by omega)

theorem sharedSinceSpec_iff_exists (I : RV.Interval) (hist : List SharedSinceInput) :
    sharedSinceSpec I hist = true ↔
      ∃ (j : Nat) (hj : j < hist.length) (hne : 0 < hist.length),
        containsQ I (hist[hist.length - 1].ts - hist[j].ts) = true ∧
        ∃ x : ℝ, betaHolds hist[j] x ∧
          ∀ (k : Nat) (hk : k < hist.length), j < k → alphaHolds hist[k] x := by
  unfold sharedSinceSpec
  rw [List.any_eq_true]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, hanc⟩
    have hne : 0 < hist.length := Nat.zero_lt_of_lt hj
    have hlast : hist.getLast? = some hist[hist.length - 1] := by
      rw [List.getLast?_eq_getElem?]
      simp [hne]
    have hj_some : hist[j]? = some hist[j] := by simp [hj]
    simp only [anchorValidAt, hlast, hj_some, Bool.and_eq_true] at hanc
    rcases hanc with ⟨⟨⟨hI, hbg⟩, halpha⟩, hnonempty⟩
    rw [foldl_maxLower_cons, foldl_minUpper_cons, boundsNonemptyQ_foldl_iff] at hnonempty
    obtain ⟨x, hL, hU⟩ := hnonempty
    refine ⟨j, hj, hne, hI, x, ⟨hbg, hL _ (by simp), hU _ (by simp)⟩, ?_⟩
    have hall_g := (drop_mem_iff_idx hist j (fun e => e.alphaGuard = true)).mp
      (List.all_eq_true.mp halpha)
    have hall_l := (drop_mem_iff_idx hist j (fun e => (effectiveAlphaLo e).holdsReal x)).mp
      (fun e he => hL _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
    have hall_u := (drop_mem_iff_idx hist j (fun e => (effectiveAlphaHi e).holdsReal x)).mp
      (fun e he => hU _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
    intro k hk hjk
    exact ⟨hall_g k hk hjk, hall_l k hk hjk, hall_u k hk hjk⟩
  · rintro ⟨j, hj, hne, hI, x, ⟨hbg, hbl, hbu⟩, hα⟩
    refine ⟨j, hj, ?_⟩
    have hlast : hist.getLast? = some hist[hist.length - 1] := by
      rw [List.getLast?_eq_getElem?]
      simp [hne]
    have hj_some : hist[j]? = some hist[j] := by simp [hj]
    simp only [anchorValidAt, hlast, hj_some, Bool.and_eq_true]
    refine ⟨⟨⟨hI, hbg⟩, List.all_eq_true.mpr ?_⟩, ?_⟩
    · exact (drop_mem_iff_idx hist j (fun e => e.alphaGuard = true)).mpr
        (fun k hk hjk => (hα k hk hjk).1)
    · rw [foldl_maxLower_cons, foldl_minUpper_cons, boundsNonemptyQ_foldl_iff]
      refine ⟨x, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hbl
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
          exact (drop_mem_iff_idx hist j (fun e => (effectiveAlphaLo e).holdsReal x)).mpr
            (fun k hk hjk => (hα k hk hjk).2.1) e he
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hbu
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
          exact (drop_mem_iff_idx hist j (fun e => (effectiveAlphaHi e).holdsReal x)).mpr
            (fun k hk hjk => (hα k hk hjk).2.2) e he

/-! ## Shared Interval Monotonicity & Prefix/Suffix Helpers -/

private theorem upper_at_anti (I : RV.Interval) {a b : ℚ} (h : a ≤ b)
    (hb : upperOkQ I b = true) : upperOkQ I a = true :=
  (upperOkQ_iff ..).2 (upperOk_anti I (by exact_mod_cast h) ((upperOkQ_iff ..).1 hb))

private theorem lower_at_mono (I : RV.Interval) {a b : ℚ} (h : a ≤ b)
    (ha : lowerOkQ I a = true) : lowerOkQ I b = true :=
  (lowerOkQ_iff ..).2 (lowerOk_mono I (by exact_mod_cast h) ((lowerOkQ_iff ..).1 ha))

private theorem upper_zero_of_wellFormed (I : RV.Interval) (hI : I.WellFormed) :
    upperOkQ I 0 = true := by
  obtain ⟨hl, x, hx⟩ := hI
  obtain ⟨hlo, hup⟩ := (contains_iff_lowerOk_and_upperOk I x).1 hx
  have hl' : (0 : ℝ) ≤ (I.left : ℝ) := by exact_mod_cast hl
  have hix : (I.left : ℝ) ≤ x := by
    unfold CRV.Interval.lowerOk at hlo
    cases he : I.leftOpen
    · exact (show (I.left : ℝ) < x by simpa only [he] using hlo).le
    · simpa only [he] using hlo
  apply (upperOkQ_iff I 0).2
  simpa only [Rat.cast_zero] using upperOk_anti I (hl'.trans hix) hup

private theorem dropWhile_not_eq_filter {α : Type} (ok : α → Bool) (xs : List α)
    (h : xs.Pairwise (fun a b => ok a = true → ok b = true)) :
    xs.dropWhile (fun a => !ok a) = xs.filter ok := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    cases ha : ok a
    · simpa [List.dropWhile, ha] using ih h.2
    · have hxs : xs.filter ok = xs := List.filter_eq_self.2 (fun b hb => h.1 b hb ha)
      simp [List.dropWhile, ha, hxs]

private theorem takeWhile_eq_filter {α : Type} (ok : α → Bool) (xs : List α)
    (h : xs.Pairwise (fun a b => ok b = true → ok a = true)) :
    xs.takeWhile ok = xs.filter ok := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    cases ha : ok a
    · have hnil : xs.filter ok = [] := List.filter_eq_nil_iff.2 fun b hb hok => by
        have := h.1 b hb hok
        simp [ha] at this
      simp [List.takeWhile, ha, hnil]
    · simp [List.takeWhile, ha, ih h.2]

private theorem dropWhile_eq_filter_not {α : Type} (ok : α → Bool) (xs : List α)
    (h : xs.Pairwise (fun a b => ok b = true → ok a = true)) :
    xs.dropWhile ok = xs.filter (fun a => !ok a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    cases ha : ok a
    · have hxs : xs.filter (fun x => !ok x) = xs :=
        List.filter_eq_self.2 fun b hb => by
          by_cases hok : ok b = true
          · have := h.1 b hb hok; simp [ha] at this
          · simp [hok]
      simp [List.dropWhile, ha, hxs]
    · simp [List.dropWhile, ha, ih h.2]

/-! ## Algorithm 1A: `OneSidedSharedSinceDeque` -/

private theorem foldl_maxLower_mono (ells : List (LowerBound ℚ)) {L₁ L₂ : LowerBound ℚ}
    (h : L₂ ≤ L₁) : ells.foldl maxLower L₂ ≤ ells.foldl maxLower L₁ := by
  induction ells generalizing L₁ L₂ with
  | nil => exact h
  | cons e es ih => exact ih (max_le_max h le_rfl)

/-- **Dominance Lemma 1.1**: if anchor `j₂` is at least as recent as `j₁` (`t₁ ≤ t₂`)
    and has a looser-or-equal lower bound (`L₂ ≤ L₁`), then `j₂` dominates `j₁` across
    all future query times and all future `α` suffixes and upper bounds. -/
theorem oneSided_dominance (I : RV.Interval) {t₁ t₂ t_future : ℚ}
    (ht : t₁ ≤ t₂) (_hf : t₂ ≤ t_future)
    {L₁ L₂ : LowerBound ℚ} (hL : L₂ ≤ L₁) (U : UpperBound ℚ)
    (ells : List (LowerBound ℚ)) :
    (upperOkQ I (t_future - t₁) = true → upperOkQ I (t_future - t₂) = true) ∧
    (boundsNonemptyQ (ells.foldl maxLower L₁) U = true →
      boundsNonemptyQ (ells.foldl maxLower L₂) U = true) :=
  ⟨fun hu => upper_at_anti I (sub_le_sub_left ht t_future) hu,
   fun hb => boundsNonemptyQ_anti_left (foldl_maxLower_mono ells hL) U hb⟩

/-- Monotonic one-sided lower-bound deque (`deque` sorted with non-decreasing timestamps
    and strictly increasing lower bounds from front to back). -/
structure OneSidedSharedSinceDeque where
  deque : List (ℚ × LowerBound ℚ)
  deriving DecidableEq, Repr

namespace OneSidedSharedSinceDeque

def empty : OneSidedSharedSinceDeque := ⟨[]⟩

def prefixElevate (ell : LowerBound ℚ) (q : List (ℚ × LowerBound ℚ)) :
    List (ℚ × LowerBound ℚ) :=
  let dom := q.takeWhile (fun p => decide (p.2 ≤ ell))
  let rest := q.dropWhile (fun p => decide (p.2 ≤ ell))
  match dom.getLast? with
  | none => rest
  | some (tsNewest, _) => (tsNewest, ell) :: rest

def backDominancePush (q : List (ℚ × LowerBound ℚ)) (p : ℚ × LowerBound ℚ) :
    List (ℚ × LowerBound ℚ) :=
  (q.reverse.dropWhile (fun b => decide (p.2 ≤ b.2))).reverse ++ [p]

def update (I : RV.Interval) (constUpper : UpperBound ℚ)
    (st : OneSidedSharedSinceDeque) (e : SharedSinceInput) : OneSidedSharedSinceDeque :=
  let ell := effectiveAlphaLo e
  let alphaOk := e.alphaGuard && boundsNonemptyQ ell constUpper
  let q1 := if alphaOk then prefixElevate ell st.deque else []
  let b := effectiveBetaLo e
  let betaOk := e.betaGuard && boundsNonemptyQ b constUpper
  let q2 := if betaOk then backDominancePush q1 (e.ts, b) else q1
  let q3 := q2.dropWhile (fun p => !upperOkQ I (e.ts - p.1))
  ⟨q3⟩

def decideState (constUpper : UpperBound ℚ) (st : OneSidedSharedSinceDeque) : Bool :=
  match st.deque.head? with
  | none => false
  | some (_, lMin) => boundsNonemptyQ lMin constUpper

def step (I : RV.Interval) (constUpper : UpperBound ℚ := .posInf)
    (st : OneSidedSharedSinceDeque) (e : SharedSinceInput) :
    Bool × OneSidedSharedSinceDeque :=
  let next := update I constUpper st e
  (decideState constUpper next, next)

def stepWork (I : RV.Interval) (constUpper : UpperBound ℚ)
    (st : OneSidedSharedSinceDeque) (e : SharedSinceInput) : Nat :=
  let ell := effectiveAlphaLo e
  let alphaOk := e.alphaGuard && boundsNonemptyQ ell constUpper
  let domLen := (st.deque.takeWhile (fun p => decide (p.2 ≤ ell))).length
  let w1 := if alphaOk then domLen else st.deque.length
  let q1 := if alphaOk then prefixElevate ell st.deque else []
  let b := effectiveBetaLo e
  let betaOk := e.betaGuard && boundsNonemptyQ b constUpper
  let backPopped := (q1.reverse.takeWhile (fun p => decide (b ≤ p.2))).length
  let w2 := if betaOk then backPopped + 1 else 0
  let q2 := if betaOk then backDominancePush q1 (e.ts, b) else q1
  let w3 := (q2.takeWhile (fun p => !upperOkQ I (e.ts - p.1))).length
  w1 + w2 + w3

def runWork (I : RV.Interval) (constUpper : UpperBound ℚ := .posInf) :
    OneSidedSharedSinceDeque → List SharedSinceInput → Nat × OneSidedSharedSinceDeque
  | st, [] => (0, st)
  | st, e :: es =>
      let r := runWork I constUpper (update I constUpper st e) es
      (stepWork I constUpper st e + r.1, r.2)

private theorem prefixElevate_len_add (ell : LowerBound ℚ) (q : List (ℚ × LowerBound ℚ)) :
    (q.takeWhile (fun p => decide (p.2 ≤ ell))).length + (prefixElevate ell q).length ≤
      q.length + 1 := by
  have hlen :
      (q.takeWhile (fun p => decide (p.2 ≤ ell))).length +
        (q.dropWhile (fun p => decide (p.2 ≤ ell))).length = q.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  unfold prefixElevate
  cases h : (q.takeWhile (fun p => decide (p.2 ≤ ell))).getLast? with
  | none =>
    simp only [h]
    omega
  | some _ =>
    simp only [h, List.length_cons]
    omega

private theorem backDominancePush_len_add (q : List (ℚ × LowerBound ℚ)) (p : ℚ × LowerBound ℚ) :
    (q.reverse.takeWhile (fun b => decide (p.2 ≤ b.2))).length + 1 + (backDominancePush q p).length =
      q.length + 2 := by
  have hlen :
      (q.reverse.takeWhile (fun b => decide (p.2 ≤ b.2))).length +
        (q.reverse.dropWhile (fun b => decide (p.2 ≤ b.2))).length = q.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile, List.length_reverse]
  simp only [backDominancePush, List.length_append, List.length_reverse, List.length_singleton]
  omega

private theorem stepWork_potential (I : RV.Interval) (constUpper : UpperBound ℚ)
    (st : OneSidedSharedSinceDeque) (e : SharedSinceInput) :
    stepWork I constUpper st e + (update I constUpper st e).deque.length ≤ st.deque.length + 3 := by
  unfold stepWork update
  dsimp only
  have hw1 :
      (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
        then (st.deque.takeWhile (fun p => decide (p.2 ≤ effectiveAlphaLo e))).length
        else st.deque.length) +
      (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
        then prefixElevate (effectiveAlphaLo e) st.deque else []).length ≤ st.deque.length + 1 := by
    cases h : (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper)
    · simp
    · simpa using prefixElevate_len_add (effectiveAlphaLo e) st.deque
  have hw2 :
      (if (e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper) = true
        then ((if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
                then prefixElevate (effectiveAlphaLo e) st.deque else []).reverse.takeWhile
                (fun p => decide (effectiveBetaLo e ≤ p.2))).length + 1
        else 0) +
      (if (e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper) = true
        then backDominancePush
          (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
            then prefixElevate (effectiveAlphaLo e) st.deque else [])
          (e.ts, effectiveBetaLo e)
        else
          (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
            then prefixElevate (effectiveAlphaLo e) st.deque else [])).length ≤
      (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
        then prefixElevate (effectiveAlphaLo e) st.deque else []).length + 2 := by
    cases h : (e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper)
    · simp
    · simp only [↓reduceIte]
      have heq := backDominancePush_len_add
        (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
          then prefixElevate (effectiveAlphaLo e) st.deque else [])
        (e.ts, effectiveBetaLo e)
      dsimp only at heq
      omega
  have hw3 :
      ((if (e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper) = true
          then backDominancePush
            (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
              then prefixElevate (effectiveAlphaLo e) st.deque else [])
            (e.ts, effectiveBetaLo e)
          else
            (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
              then prefixElevate (effectiveAlphaLo e) st.deque else [])).takeWhile
          (fun p => !upperOkQ I (e.ts - p.1))).length +
      ((if (e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper) = true
          then backDominancePush
            (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
              then prefixElevate (effectiveAlphaLo e) st.deque else [])
            (e.ts, effectiveBetaLo e)
          else
            (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
              then prefixElevate (effectiveAlphaLo e) st.deque else [])).dropWhile
          (fun p => !upperOkQ I (e.ts - p.1))).length =
      (if (e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper) = true
        then backDominancePush
          (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
            then prefixElevate (effectiveAlphaLo e) st.deque else [])
          (e.ts, effectiveBetaLo e)
        else
          (if (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) = true
            then prefixElevate (effectiveAlphaLo e) st.deque else [])).length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  omega

private theorem runWork_potential (I : RV.Interval) (constUpper : UpperBound ℚ)
    (st : OneSidedSharedSinceDeque) (hist : List SharedSinceInput) :
    (runWork I constUpper st hist).1 + (runWork I constUpper st hist).2.deque.length ≤
      st.deque.length + 3 * hist.length := by
  induction hist generalizing st with
  | nil => simp [runWork]
  | cons e es ih =>
    simp only [runWork, List.length_cons]
    have h1 := stepWork_potential I constUpper st e
    have h2 := ih (update I constUpper st e)
    omega

theorem oneSidedSharedSince_amortized_bound (I : RV.Interval)
    (constUpper : UpperBound ℚ := .posInf) (hist : List SharedSinceInput) :
    (runWork I constUpper empty hist).1 ≤ 3 * hist.length := by
  have h := runWork_potential I constUpper empty hist
  simp only [empty, List.length_nil, Nat.zero_add] at h
  dsimp only [empty]
  omega

/-! ### Invariant and Exactness of `OneSidedSharedSinceDeque` -/

def liveOneSidedAnchors (constUpper : UpperBound ℚ) :
    List SharedSinceInput → List (ℚ × LowerBound ℚ)
  | [] => []
  | e :: hist =>
      let rest := liveOneSidedAnchors constUpper hist
      let cur :=
        if e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper &&
           hist.all (fun a => a.alphaGuard && boundsNonemptyQ (effectiveAlphaLo a) constUpper)
        then [(e.ts, (hist.map effectiveAlphaLo).foldl maxLower (effectiveBetaLo e))]
        else []
      cur ++ rest

private theorem liveOneSidedAnchors_snoc (constUpper : UpperBound ℚ)
    (hist : List SharedSinceInput) (e : SharedSinceInput) :
    let ell := effectiveAlphaLo e
    let alphaOk := e.alphaGuard && boundsNonemptyQ ell constUpper
    let b := effectiveBetaLo e
    let betaOk := e.betaGuard && boundsNonemptyQ b constUpper
    liveOneSidedAnchors constUpper (hist ++ [e]) =
      (if alphaOk then (liveOneSidedAnchors constUpper hist).map (fun p => (p.1, maxLower p.2 ell))
       else []) ++
      (if betaOk then [(e.ts, b)] else []) := by
  induction hist with
  | nil =>
    simp only [List.nil_append, liveOneSidedAnchors, List.all_nil, Bool.and_true, List.map_nil,
      List.foldl_nil]
    split <;> split <;> simp
  | cons a hist ih =>
    simp only [List.cons_append, liveOneSidedAnchors, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    cases ha : (a.alphaGuard && boundsNonemptyQ (effectiveAlphaLo a) constUpper) <;>
      cases he : (e.alphaGuard && boundsNonemptyQ (effectiveAlphaLo e) constUpper) <;>
      cases hb : (a.betaGuard && boundsNonemptyQ (effectiveBetaLo a) constUpper) <;>
      cases hall : hist.all (fun x => x.alphaGuard && boundsNonemptyQ (effectiveAlphaLo x) constUpper) <;>
      cases hbe : (e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper) <;>
      simp

private theorem liveOneSidedAnchors_sublist_times (constUpper : UpperBound ℚ)
    (hist : List SharedSinceInput) :
    ((liveOneSidedAnchors constUpper hist).map Prod.fst).Sublist (hist.map SharedSinceInput.ts) := by
  induction hist with
  | nil => simp [liveOneSidedAnchors]
  | cons e hist ih =>
    rw [liveOneSidedAnchors]
    split
    · simpa using ih.cons_cons e.ts
    · simpa using ih.cons e.ts

private theorem liveOneSidedAnchors_mono (constUpper : UpperBound ℚ)
    (hist : List SharedSinceInput) (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) :
    (liveOneSidedAnchors constUpper hist).Pairwise (fun a b => a.1 ≤ b.1) := by
  have hts : (hist.map SharedSinceInput.ts).Pairwise (· ≤ ·) := List.pairwise_map.mpr hm
  have hsub := hts.sublist (liveOneSidedAnchors_sublist_times constUpper hist)
  exact List.pairwise_map.mp hsub

def oneSidedChain : List (ℚ × LowerBound ℚ) → List (ℚ × LowerBound ℚ) :=
  windowChain (β := (LowerBound ℚ)ᵒᵈ)

private theorem oneSidedChain_nil : oneSidedChain [] = [] := rfl

private theorem oneSidedChain_sublist (xs : List (ℚ × LowerBound ℚ)) :
    (oneSidedChain xs).Sublist xs := by
  let xs' : List (ℚ × (LowerBound ℚ)ᵒᵈ) := xs
  exact windowChain_sublist (β := (LowerBound ℚ)ᵒᵈ) xs'

private theorem oneSidedChain_covers (xs : List (ℚ × LowerBound ℚ))
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) (a : ℚ × LowerBound ℚ) (ha : a ∈ xs) :
    ∃ b ∈ oneSidedChain xs, a.1 ≤ b.1 ∧ b.2 ≤ a.2 := by
  let xs' : List (ℚ × (LowerBound ℚ)ᵒᵈ) := xs
  let a' : ℚ × (LowerBound ℚ)ᵒᵈ := a
  obtain ⟨b, hb, h1, h2⟩ := windowChain_covers (β := (LowerBound ℚ)ᵒᵈ) xs' hm a' ha
  let b' : ℚ × LowerBound ℚ := (b.1, OrderDual.ofDual b.2)
  exact ⟨b', hb, h1, h2⟩

private theorem oneSidedChain_increasing (xs : List (ℚ × LowerBound ℚ)) :
    (oneSidedChain xs).Pairwise (fun a b => a.2 < b.2) := by
  let xs' : List (ℚ × (LowerBound ℚ)ᵒᵈ) := xs
  have h := windowChain_decreasing (β := (LowerBound ℚ)ᵒᵈ) xs'
  change (oneSidedChain xs).Pairwise
    (fun a b => OrderDual.toDual b.2 < OrderDual.toDual a.2) at h
  exact h.imp fun hab => (OrderDual.toDual_lt_toDual (α := LowerBound ℚ)).mp hab

private theorem prefixElevate_all_ge (ell : LowerBound ℚ) (xs : List (ℚ × LowerBound ℚ))
    (hs : xs.Pairwise (fun a b => a.2 < b.2)) :
    ∀ q ∈ prefixElevate ell xs, ell ≤ q.2 := by
  unfold prefixElevate
  have hpair : xs.Pairwise (fun a b => decide (b.2 ≤ ell) = true → decide (a.2 ≤ ell) = true) :=
    hs.imp fun hab h => decide_eq_true (hab.le.trans (of_decide_eq_true h))
  rw [dropWhile_eq_filter_not _ xs hpair]
  intro q hq
  cases hg : (xs.takeWhile (fun p => decide (p.2 ≤ ell))).getLast? with
  | none =>
    simp only [hg] at hq
    have hnot := (List.mem_filter.mp hq).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hnot
    exact hnot.le
  | some p =>
    simp only [hg, List.mem_cons, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le] at hq
    rcases hq with rfl | ⟨_, hgt⟩
    · exact le_rfl
    · exact hgt.le

private theorem prefixElevate_filter_lt_self (ell b : LowerBound ℚ) (hb : b ≤ ell)
    (xs : List (ℚ × LowerBound ℚ)) (hs : xs.Pairwise (fun x y => x.2 < y.2)) :
    (prefixElevate ell xs).filter (fun q => decide (q.2 < b)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q hq hlt
  have hge := prefixElevate_all_ge ell xs hs q hq
  have hlt' : q.2 < b := of_decide_eq_true hlt
  exact (not_le_of_gt (hlt'.trans_le hb)) hge

private theorem prefixElevate_increasing (ell : LowerBound ℚ) (xs : List (ℚ × LowerBound ℚ))
    (hs : xs.Pairwise (fun a b => a.2 < b.2)) :
    (prefixElevate ell xs).Pairwise (fun a b => a.2 < b.2) := by
  unfold prefixElevate
  have hpair : xs.Pairwise (fun a b => decide (b.2 ≤ ell) = true → decide (a.2 ≤ ell) = true) :=
    hs.imp fun hab h => decide_eq_true (hab.le.trans (of_decide_eq_true h))
  rw [dropWhile_eq_filter_not _ xs hpair]
  have hrest_pw : (xs.filter fun a => !decide (a.2 ≤ ell)).Pairwise (fun a b => a.2 < b.2) :=
    hs.filter _
  dsimp only
  cases hg : (xs.takeWhile (fun p => decide (p.2 ≤ ell))).getLast? with
  | none => exact hrest_pw
  | some p =>
    rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_, hrest_pw⟩
    have hnot := (List.mem_filter.mp hq).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hnot
    exact hnot

private theorem prefixElevate_mono_times (ell : LowerBound ℚ) (xs : List (ℚ × LowerBound ℚ))
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (hs : xs.Pairwise (fun a b => a.2 < b.2)) :
    (prefixElevate ell xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold prefixElevate
  have hpair : xs.Pairwise (fun a b => decide (b.2 ≤ ell) = true → decide (a.2 ≤ ell) = true) :=
    hs.imp fun hab h => decide_eq_true (hab.le.trans (of_decide_eq_true h))
  rw [dropWhile_eq_filter_not _ xs hpair]
  have hrest_pw : (xs.filter fun a => !decide (a.2 ≤ ell)).Pairwise (fun a b => a.1 ≤ b.1) :=
    hm.filter _
  dsimp only
  cases hg : (xs.takeWhile (fun p => decide (p.2 ≤ ell))).getLast? with
  | none => exact hrest_pw
  | some p =>
    rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_, hrest_pw⟩
    have hmem_p : p ∈ xs :=
      List.takeWhile_subset _ (List.mem_of_getLast? hg)
    have hmem_q : q ∈ xs := (List.mem_filter.mp hq).1
    have hnot_q := (List.mem_filter.mp hq).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hnot_q
    have hp_le : p.2 ≤ ell := by
      have hp_tw := List.mem_takeWhile_imp (List.mem_of_getLast? hg)
      exact of_decide_eq_true hp_tw
    have hpq_lt : p.2 < q.2 := hp_le.trans_lt hnot_q
    -- Use index order of p in xs vs q in xs
    obtain ⟨ip, hip, hpeq⟩ := List.mem_iff_getElem.mp hmem_p
    obtain ⟨iq, hiq, hqeq⟩ := List.mem_iff_getElem.mp hmem_q
    have hlt_idx : ip < iq := by
      by_contra hge
      have hle_idx : iq ≤ ip := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle_idx with rfl | hlt'
      · rw [← hpeq, ← hqeq] at hpq_lt
        exact (lt_irrefl _ hpq_lt)
      · have hqp : xs[iq].2 < xs[ip].2 := (List.pairwise_iff_getElem.mp hs) iq ip hiq hip hlt'
        rw [hpeq, hqeq] at hqp
        exact (lt_asymm hpq_lt hqp)
    have hts := (List.pairwise_iff_getElem.mp hm) ip iq hip hiq hlt_idx
    rwa [hpeq, hqeq] at hts

private theorem windowChain_append_oneSided (xs : List (ℚ × LowerBound ℚ))
    (p : ℚ × LowerBound ℚ) :
    oneSidedChain (xs ++ [p]) =
      (oneSidedChain xs).filter (fun q => decide (q.2 < p.2)) ++ [p] := by
  let xs' : List (ℚ × (LowerBound ℚ)ᵒᵈ) := xs
  let p' : ℚ × (LowerBound ℚ)ᵒᵈ := p
  have happ := windowChain_append (β := (LowerBound ℚ)ᵒᵈ) xs' p'
  change oneSidedChain (xs ++ [p]) =
    (oneSidedChain xs).filter
      (fun q => decide (OrderDual.toDual p.2 < OrderDual.toDual q.2)) ++ [p] at happ
  rw [happ]
  congr 1

private theorem windowChain_map_maxLower (ell : LowerBound ℚ) (xs : List (ℚ × LowerBound ℚ)) :
    oneSidedChain (xs.map (fun p => (p.1, maxLower p.2 ell))) =
      prefixElevate ell (oneSidedChain xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, oneSidedChain_nil]
    rfl
  | append_singleton xs p ih =>
    rw [List.map_append, List.map_singleton, windowChain_append_oneSided, ih,
      windowChain_append_oneSided]
    let wc := oneSidedChain xs
    have hs : wc.Pairwise (fun a b => a.2 < b.2) := oneSidedChain_increasing xs
    change (prefixElevate ell wc).filter (fun q => decide (q.2 < maxLower p.2 ell)) ++
        [(p.1, maxLower p.2 ell)] =
      prefixElevate ell (wc.filter (fun q => decide (q.2 < p.2)) ++ [p])
    by_cases hle : p.2 ≤ ell
    · have hmax : maxLower p.2 ell = ell := max_eq_right hle
      rw [hmax, prefixElevate_filter_lt_self ell ell le_rfl wc hs, List.nil_append]
      unfold prefixElevate
      have hall : ∀ q ∈ wc.filter (fun q => decide (q.2 < p.2)) ++ [p], q.2 ≤ ell := by
        intro q hq
        simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq] at hq
        rcases hq with ⟨_, hlt⟩ | rfl
        · exact hlt.le.trans hle
        · exact hle
      have htw : (wc.filter (fun q => decide (q.2 < p.2)) ++ [p]).takeWhile
          (fun x => decide (x.2 ≤ ell)) = wc.filter (fun q => decide (q.2 < p.2)) ++ [p] :=
        List.takeWhile_eq_self_iff.mpr fun q hq => decide_eq_true (hall q hq)
      have hdw : (wc.filter (fun q => decide (q.2 < p.2)) ++ [p]).dropWhile
          (fun x => decide (x.2 ≤ ell)) = [] :=
        List.dropWhile_eq_nil_iff.mpr fun q hq => decide_eq_true (hall q hq)
      rw [htw, hdw]
      dsimp only
      rw [List.getLast?_concat]
    · have hlt : ell < p.2 := lt_of_not_ge hle
      have hmax : maxLower p.2 ell = p.2 := max_eq_left hlt.le
      rw [hmax]
      let A := wc.filter (fun q => decide (q.2 < p.2))
      have hA_pw : A.Pairwise (fun a b => a.2 < b.2) := hs.filter _
      have hAp_pw : (A ++ [p]).Pairwise (fun a b => a.2 < b.2) := by
        rw [List.pairwise_append]
        refine ⟨hA_pw, by simp, fun q hq b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        exact of_decide_eq_true (List.mem_filter.mp hq).2
      have hpair_wc : wc.Pairwise (fun a b => decide (b.2 ≤ ell) = true → decide (a.2 ≤ ell) = true) :=
        hs.imp fun hab h => decide_eq_true (hab.le.trans (of_decide_eq_true h))
      have hpair_Ap : (A ++ [p]).Pairwise
          (fun a b => decide (b.2 ≤ ell) = true → decide (a.2 ≤ ell) = true) :=
        hAp_pw.imp fun hab h => decide_eq_true (hab.le.trans (of_decide_eq_true h))
      have hdom_eq : (A ++ [p]).takeWhile (fun x => decide (x.2 ≤ ell)) =
          wc.takeWhile (fun x => decide (x.2 ≤ ell)) := by
        rw [takeWhile_eq_filter _ _ hpair_Ap, takeWhile_eq_filter _ _ hpair_wc,
          List.filter_append]
        have hp_no : [p].filter (fun x => decide (x.2 ≤ ell)) = [] := by simp [hle]
        rw [hp_no, List.append_nil]
        dsimp only [A]
        rw [List.filter_filter]
        apply List.filter_congr
        intro q _
        by_cases hql : q.2 ≤ ell
        · simp [hql, hql.trans_lt hlt]
        · simp [hql]
      have hrest_eq : (A ++ [p]).dropWhile (fun x => decide (x.2 ≤ ell)) =
          (wc.dropWhile (fun x => decide (x.2 ≤ ell))).filter (fun q => decide (q.2 < p.2)) ++
            [p] := by
        rw [dropWhile_eq_filter_not _ _ hpair_Ap, dropWhile_eq_filter_not _ _ hpair_wc,
          List.filter_append]
        have hp_yes : [p].filter (fun x => !decide (x.2 ≤ ell)) = [p] := by simp [hle]
        rw [hp_yes]
        congr 1
        dsimp only [A]
        rw [List.filter_filter, List.filter_filter]
        apply List.filter_congr
        intro q _
        exact Bool.and_comm _ _
      change (prefixElevate ell wc).filter (fun q => decide (q.2 < p.2)) ++ [p] =
        prefixElevate ell (A ++ [p])
      unfold prefixElevate
      rw [hdom_eq, hrest_eq]
      cases hg : (wc.takeWhile (fun x => decide (x.2 ≤ ell))).getLast? with
      | none => simp [hg]
      | some d =>
        have hlt_dp : decide (ell < p.2) = true := decide_eq_true hlt
        simp only [hg, List.filter_cons, hlt_dp, ↓reduceIte]
        rfl

private theorem prefixElevate_filter_upper (I : RV.Interval) (ell : LowerBound ℚ)
    (prev now : ℚ) (hnow : prev ≤ now) (xs : List (ℚ × LowerBound ℚ))
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (hs : xs.Pairwise (fun a b => a.2 < b.2)) :
    (prefixElevate ell (xs.filter (fun p => upperOkQ I (prev - p.1)))).filter
        (fun p => upperOkQ I (now - p.1)) =
      (prefixElevate ell xs).filter (fun p => upperOkQ I (now - p.1)) := by
  let okPrev := fun p : ℚ × LowerBound ℚ => upperOkQ I (prev - p.1)
  let okNow := fun p : ℚ × LowerBound ℚ => upperOkQ I (now - p.1)
  have hanti : ∀ p, okNow p = true → okPrev p = true := fun p h =>
    upper_at_anti I (sub_le_sub_right hnow p.1) h
  have hpair_prev : xs.Pairwise (fun a b => (!okPrev b) = true → (!okPrev a) = true) :=
    hm.imp fun {a b} hab h => by
      by_cases hb : okPrev b = true
      · simp [hb] at h
      · by_cases ha : okPrev a = true
        · exact (hb (upper_at_anti I (sub_le_sub_left hab prev) ha)).elim
        · simp [ha]
  let exp := xs.takeWhile (fun p => !okPrev p)
  let act := xs.dropWhile (fun p => !okPrev p)
  have hsplit : exp ++ act = xs := List.takeWhile_append_dropWhile
  have hact_eq : act = xs.filter okPrev := dropWhile_not_eq_filter okPrev xs
    (hm.imp fun {_ _} hab ha => upper_at_anti I (sub_le_sub_left hab prev) ha)
  have hexp_eq : exp = xs.filter (fun p => !okPrev p) := takeWhile_eq_filter _ xs hpair_prev
  have hexp_noNow : ∀ p ∈ exp, okNow p = false := by
    intro p hp
    rw [hexp_eq, List.mem_filter] at hp
    cases hn : okNow p
    · rfl
    · have hp' := hanti p hn
      simp [hp'] at hp
  have hs_ea : (exp ++ act).Pairwise (fun a b => a.2 < b.2) := hsplit ▸ hs
  have hs_act : act.Pairwise (fun a b => a.2 < b.2) := (List.pairwise_append.mp hs_ea).2.1
  have hpair_ell_xs : xs.Pairwise (fun a b => decide (b.2 ≤ ell) = true → decide (a.2 ≤ ell) = true) :=
    hs.imp fun hab h => decide_eq_true (hab.le.trans (of_decide_eq_true h))
  have hpair_ell_act : act.Pairwise (fun a b => decide (b.2 ≤ ell) = true → decide (a.2 ≤ ell) = true) :=
    hs_act.imp fun hab h => decide_eq_true (hab.le.trans (of_decide_eq_true h))
  rw [← hact_eq]
  cases hdomA : act.takeWhile (fun p => decide (p.2 ≤ ell)) with
  | nil =>
    have hact_no_le : ∀ a ∈ act, ell < a.2 := by
      intro a ha
      have htw_filt : act.takeWhile (fun p => decide (p.2 ≤ ell)) =
          act.filter (fun p => decide (p.2 ≤ ell)) := takeWhile_eq_filter _ _ hpair_ell_act
      rw [hdomA] at htw_filt
      by_contra hle
      have hle' : a.2 ≤ ell := le_of_not_gt hle
      have hmem : a ∈ act.filter (fun p => decide (p.2 ≤ ell)) :=
        List.mem_filter.mpr ⟨ha, decide_eq_true hle'⟩
      rw [← htw_filt] at hmem
      exact List.not_mem_nil hmem
    have hpe_act : prefixElevate ell act = act := by
      unfold prefixElevate
      dsimp only
      rw [hdomA, List.getLast?_nil]
      rw [dropWhile_eq_filter_not _ _ hpair_ell_act]
      exact List.filter_eq_self.mpr fun a ha => by
        simp [not_le.mpr (hact_no_le a ha)]
    rw [hpe_act]
    unfold prefixElevate
    have hdom_xs_eq : xs.takeWhile (fun p => decide (p.2 ≤ ell)) =
        exp.filter (fun p => decide (p.2 ≤ ell)) := by
      rw [takeWhile_eq_filter _ _ hpair_ell_xs, ← hsplit, List.filter_append]
      have hnil : act.filter (fun p => decide (p.2 ≤ ell)) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha hle =>
          (not_le_of_gt (hact_no_le a ha)) (of_decide_eq_true hle)
      rw [hnil, List.append_nil]
    have hrest_xs_eq : xs.dropWhile (fun p => decide (p.2 ≤ ell)) =
        exp.filter (fun p => !decide (p.2 ≤ ell)) ++ act := by
      rw [dropWhile_eq_filter_not _ _ hpair_ell_xs, ← hsplit, List.filter_append]
      congr 1
      exact List.filter_eq_self.mpr fun a ha => by simp [not_le.mpr (hact_no_le a ha)]
    rw [hdom_xs_eq, hrest_xs_eq]
    dsimp only
    cases hg : (exp.filter (fun p => decide (p.2 ≤ ell))).getLast? with
    | none =>
      rw [List.filter_append]
      have hexp_nil : (exp.filter (fun p => !decide (p.2 ≤ ell))).filter okNow = [] :=
        List.filter_eq_nil_iff.mpr fun q hq => by
          have := hexp_noNow q (List.mem_filter.mp hq).1
          simp [this]
      rw [hexp_nil, List.nil_append]
    | some d =>
      have hd_exp : d ∈ exp := (List.mem_filter.mp (List.mem_of_getLast? hg)).1
      have hd_noNow : okNow (d.1, ell) = false := hexp_noNow d hd_exp
      dsimp only [okNow] at hd_noNow
      simp only [List.filter_cons, hd_noNow, Bool.false_eq_true, ↓reduceIte, List.filter_append]
      have hexp_nil : (exp.filter (fun p => !decide (p.2 ≤ ell))).filter okNow = [] :=
        List.filter_eq_nil_iff.mpr fun q hq => by
          have := hexp_noNow q (List.mem_filter.mp hq).1
          simp [this]
      rw [hexp_nil, List.nil_append]
  | cons d0 ds =>
    have hd0_tw : d0 ∈ act.takeWhile (fun p => decide (p.2 ≤ ell)) := by
      rw [hdomA]
      exact List.mem_cons_self
    have hd0_mem : d0 ∈ act := List.takeWhile_subset _ hd0_tw
    have hd0_le : d0.2 ≤ ell :=
      of_decide_eq_true (List.mem_takeWhile_imp (p := fun p : ℚ × LowerBound ℚ => decide (p.2 ≤ ell)) hd0_tw)
    have hexp_all_le : ∀ x ∈ exp, x.2 ≤ ell := by
      intro x hx
      have hxd0 : x.2 < d0.2 := (List.pairwise_append.mp hs_ea).2.2 x hx d0 hd0_mem
      exact hxd0.le.trans hd0_le
    have hdom_xs_eq : xs.takeWhile (fun p => decide (p.2 ≤ ell)) =
        exp ++ act.takeWhile (fun p => decide (p.2 ≤ ell)) := by
      rw [takeWhile_eq_filter _ _ hpair_ell_xs, ← hsplit, List.filter_append,
        takeWhile_eq_filter _ _ hpair_ell_act]
      congr 1
      exact List.filter_eq_self.mpr fun x hx => decide_eq_true (hexp_all_le x hx)
    have hrest_xs_eq : xs.dropWhile (fun p => decide (p.2 ≤ ell)) =
        act.dropWhile (fun p => decide (p.2 ≤ ell)) := by
      rw [dropWhile_eq_filter_not _ _ hpair_ell_xs, ← hsplit, List.filter_append,
        dropWhile_eq_filter_not _ _ hpair_ell_act]
      have hexp_nil : exp.filter (fun p => !decide (p.2 ≤ ell)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx hnot => by
          have := decide_eq_true (hexp_all_le x hx)
          simp [this] at hnot
      rw [hexp_nil, List.nil_append]
    have hlast_eq : (exp ++ (d0 :: ds)).getLast? = (d0 :: ds).getLast? := by
      exact List.getLast?_append_of_ne_nil exp (List.cons_ne_nil d0 ds)
    have hpe_eq : prefixElevate ell act = prefixElevate ell xs := by
      unfold prefixElevate
      dsimp only
      rw [hdom_xs_eq, hrest_xs_eq, hdomA, hlast_eq]
    rw [hpe_eq]

private theorem pushChain_oneSided (xs : List (ℚ × LowerBound ℚ)) (p : ℚ × LowerBound ℚ) :
    OneSidedSharedSinceDeque.backDominancePush (oneSidedChain xs) p =
      oneSidedChain (xs ++ [p]) := by
  let ok := fun b : ℚ × LowerBound ℚ => decide (b.2 < p.2)
  have he : (fun b : ℚ × LowerBound ℚ => decide (p.2 ≤ b.2)) = (fun b => !ok b) := by
    funext b
    by_cases h : p.2 ≤ b.2 <;> simp [h, ok, lt_of_not_ge, not_lt_of_ge]
  have h := (oneSidedChain_increasing xs).reverse
  have hpair : (oneSidedChain xs).reverse.Pairwise
      (fun a b => ok a = true → ok b = true) := by
    apply h.imp
    intro a b hab ha
    exact decide_eq_true (lt_trans hab (of_decide_eq_true ha))
  unfold OneSidedSharedSinceDeque.backDominancePush
  rw [he, dropWhile_not_eq_filter ok _ hpair, List.filter_reverse, List.reverse_reverse,
    windowChain_append_oneSided]

private theorem backDominancePush_filter_upper (I : RV.Interval) (now : ℚ)
    (q : List (ℚ × LowerBound ℚ)) (p : ℚ × LowerBound ℚ)
    (hs : q.Pairwise (fun a b => a.2 < b.2))
    (hp_ok : upperOkQ I (now - p.1) = true) :
    (OneSidedSharedSinceDeque.backDominancePush q p).filter (fun x => upperOkQ I (now - x.1)) =
      OneSidedSharedSinceDeque.backDominancePush
        (q.filter (fun x => upperOkQ I (now - x.1))) p := by
  have hbd : ∀ xs : List (ℚ × LowerBound ℚ), xs.Pairwise (fun a b => a.2 < b.2) →
      OneSidedSharedSinceDeque.backDominancePush xs p =
        xs.filter (fun b => decide (b.2 < p.2)) ++ [p] := by
    intro xs hxs
    let ok := fun b : ℚ × LowerBound ℚ => decide (b.2 < p.2)
    have he : (fun b : ℚ × LowerBound ℚ => decide (p.2 ≤ b.2)) = (fun b => !ok b) := by
      funext b
      by_cases h : p.2 ≤ b.2 <;> simp [h, ok, lt_of_not_ge, not_lt_of_ge]
    have hpair : xs.reverse.Pairwise (fun a b => ok a = true → ok b = true) := by
      apply hxs.reverse.imp
      intro a b hab ha
      exact decide_eq_true (lt_trans hab (of_decide_eq_true ha))
    rw [OneSidedSharedSinceDeque.backDominancePush, he, dropWhile_not_eq_filter ok _ hpair,
      List.filter_reverse, List.reverse_reverse]
  rw [hbd q hs, hbd (q.filter _) (hs.filter _), List.filter_append]
  simp only [List.filter_cons, List.filter_nil, hp_ok, ↓reduceIte]
  congr 1
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

def OneSidedInvariant (I : RV.Interval) (constUpper : UpperBound ℚ)
    (hist : List SharedSinceInput) (st : OneSidedSharedSinceDeque) : Prop :=
  let latest := (hist.getLast?.map SharedSinceInput.ts).getD 0
  st.deque =
    (oneSidedChain (liveOneSidedAnchors constUpper hist)).filter
      (fun p => upperOkQ I (latest - p.1))

@[simp] theorem oneSided_empty_inv (I : RV.Interval) (constUpper : UpperBound ℚ) :
    OneSidedInvariant I constUpper [] OneSidedSharedSinceDeque.empty := by
  simp [OneSidedInvariant, OneSidedSharedSinceDeque.empty, liveOneSidedAnchors,
    oneSidedChain_nil]

theorem oneSidedSharedSince_inv_preserved (I : RV.Interval) (constUpper : UpperBound ℚ)
    (hI : I.WellFormed) (hist : List SharedSinceInput) (st : OneSidedSharedSinceDeque)
    (e : SharedSinceInput) (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts))
    (ht : ∀ x ∈ hist, x.ts ≤ e.ts) (h : OneSidedInvariant I constUpper hist st) :
    OneSidedInvariant I constUpper (hist ++ [e])
      (OneSidedSharedSinceDeque.step I constUpper st e).2 := by
  let ell := effectiveAlphaLo e
  let alphaOk := e.alphaGuard && boundsNonemptyQ ell constUpper
  let b := effectiveBetaLo e
  let betaOk := e.betaGuard && boundsNonemptyQ b constUpper
  let ys := liveOneSidedAnchors constUpper hist
  have hys_mono : ys.Pairwise (fun a b => a.1 ≤ b.1) := liveOneSidedAnchors_mono constUpper hist hm
  have hwc_mono : (oneSidedChain ys).Pairwise (fun a b => a.1 ≤ b.1) :=
    hys_mono.sublist (oneSidedChain_sublist _)
  have hwc_inc : (oneSidedChain ys).Pairwise (fun a b => a.2 < b.2) :=
    oneSidedChain_increasing ys
  have hst_eq : st.deque = (oneSidedChain ys).filter
      (fun p => upperOkQ I ((hist.getLast?.map SharedSinceInput.ts).getD 0 - p.1)) := h
  have hm_next : (hist ++ [e]).Pairwise (fun a b => a.ts ≤ b.ts) := List.pairwise_append.2
    ⟨hm, by simp, fun a ha x hx => (List.mem_singleton.mp hx).symm ▸ ht a ha⟩
  have hys_next_mono : (liveOneSidedAnchors constUpper (hist ++ [e])).Pairwise (fun a b => a.1 ≤ b.1) :=
    liveOneSidedAnchors_mono constUpper (hist ++ [e]) hm_next
  have hwc_next_mono :
      (oneSidedChain (liveOneSidedAnchors constUpper (hist ++ [e]))).Pairwise
        (fun a b => a.1 ≤ b.1) :=
    hys_next_mono.sublist (oneSidedChain_sublist _)
  -- Step 1 equality after filtering by upperOkQ at e.ts
  let q1 := if alphaOk then OneSidedSharedSinceDeque.prefixElevate ell st.deque else []
  let ys1 := if alphaOk then ys.map (fun p => (p.1, maxLower p.2 ell)) else []
  have hq1_eq : q1.filter (fun p => upperOkQ I (e.ts - p.1)) =
      (oneSidedChain ys1).filter (fun p => upperOkQ I (e.ts - p.1)) := by
    cases ha : alphaOk
    · simp [q1, ys1, ha, oneSidedChain_nil]
    · simp only [q1, ys1, ha, ↓reduceIte]
      have hmap : oneSidedChain (ys.map (fun p => (p.1, maxLower p.2 ell))) =
          OneSidedSharedSinceDeque.prefixElevate ell (oneSidedChain ys) :=
        windowChain_map_maxLower ell ys
      have hfilt_congr := congrArg (List.filter (fun p : ℚ × LowerBound ℚ => upperOkQ I (e.ts - p.1))) hmap
      rw [hfilt_congr, hst_eq]
      cases hh : hist.getLast? with
      | none =>
        have hemp : hist = [] := List.getLast?_eq_none_iff.mp hh
        have hys0 : ys = [] := by simp [ys, hemp, liveOneSidedAnchors]
        simp [hys0, oneSidedChain_nil, OneSidedSharedSinceDeque.prefixElevate]
      | some x =>
        have hlatest : x.ts ≤ e.ts := ht x (List.mem_of_getLast? hh)
        exact prefixElevate_filter_upper I ell x.ts e.ts hlatest _ hwc_mono hwc_inc
  have hq1_mono : q1.Pairwise (fun a b => a.1 ≤ b.1) := by
    cases ha : alphaOk
    · simp [q1, ha]
    · simp only [q1, ha, ↓reduceIte]
      apply OneSidedSharedSinceDeque.prefixElevate_mono_times
      · exact hst_eq ▸ (hwc_mono.filter _)
      · exact hst_eq ▸ (hwc_inc.filter _)
  have hq1_inc : q1.Pairwise (fun a b => a.2 < b.2) := by
    cases ha : alphaOk
    · simp [q1, ha]
    · simp only [q1, ha, ↓reduceIte]
      exact OneSidedSharedSinceDeque.prefixElevate_increasing ell _ (hst_eq ▸ (hwc_inc.filter _))
  -- Step 2 equality after filtering by upperOkQ at e.ts
  let q2 := if betaOk then OneSidedSharedSinceDeque.backDominancePush q1 (e.ts, b) else q1
  have hq2_mono : q2.Pairwise (fun a b => a.1 ≤ b.1) := by
    cases hb : betaOk
    · simpa [q2, hb] using hq1_mono
    · simp only [q2, hb, ↓reduceIte, OneSidedSharedSinceDeque.backDominancePush]
      rw [List.pairwise_append]
      refine ⟨(hq1_mono.sublist (List.reverse_sublist.mp ?_)), by simp, fun a ha x hx => ?_⟩
      · simpa using (List.dropWhile_sublist (p := fun b_1 : ℚ × LowerBound ℚ => decide (b ≤ b_1.2))).reverse
      · rw [List.mem_singleton.mp hx]
        have ha_q1 : a ∈ q1 := by
          have hsub : (List.dropWhile (fun b_1 : ℚ × LowerBound ℚ => decide (b ≤ b_1.2))
              q1.reverse).reverse.Sublist q1.reverse.reverse :=
            (List.dropWhile_sublist _).reverse
          rw [List.reverse_reverse] at hsub
          exact hsub.subset ha
        cases ha' : alphaOk
        · simp [q1, ha'] at ha_q1
        · simp only [q1, ha', ↓reduceIte] at ha_q1
          have hdom_mem : ∀ z ∈ OneSidedSharedSinceDeque.prefixElevate ell st.deque, z.1 ≤ e.ts := by
            intro z hz
            unfold OneSidedSharedSinceDeque.prefixElevate at hz
            dsimp only at hz
            cases hg : (st.deque.takeWhile (fun p => decide (p.2 ≤ ell))).getLast? with
            | none =>
              simp only [hg] at hz
              have hzm : z ∈ st.deque := List.dropWhile_subset _ hz
              have hzm_wc : z ∈ oneSidedChain ys := by
                rw [hst_eq] at hzm
                exact (List.mem_filter.mp hzm).1
              have hzm_ys : z ∈ ys := (oneSidedChain_sublist ys).subset hzm_wc
              obtain ⟨ev, hev, heq⟩ := List.mem_map.mp ((liveOneSidedAnchors_sublist_times constUpper hist).subset
                (List.mem_map.mpr ⟨z, hzm_ys, rfl⟩))
              rw [← heq]
              exact ht ev hev
            | some d =>
              simp only [hg, List.mem_cons] at hz
              rcases hz with rfl | hz
              · have hm1 : d ∈ st.deque := List.takeWhile_subset _ (List.mem_of_getLast? hg)
                have hm1_wc : d ∈ oneSidedChain ys := by
                  rw [hst_eq] at hm1
                  exact (List.mem_filter.mp hm1).1
                have hys1 := (oneSidedChain_sublist ys).subset hm1_wc
                obtain ⟨ev, hev, heq⟩ := List.mem_map.mp ((liveOneSidedAnchors_sublist_times constUpper hist).subset
                  (List.mem_map.mpr ⟨d, hys1, rfl⟩))
                change d.1 ≤ e.ts
                rw [← heq]
                exact ht ev hev
              · have hm2 : z ∈ st.deque := List.dropWhile_subset _ hz
                have hm2_wc : z ∈ oneSidedChain ys := by
                  rw [hst_eq] at hm2
                  exact (List.mem_filter.mp hm2).1
                have hys2 := (oneSidedChain_sublist ys).subset hm2_wc
                obtain ⟨ev, hev, heq⟩ := List.mem_map.mp ((liveOneSidedAnchors_sublist_times constUpper hist).subset
                  (List.mem_map.mpr ⟨z, hys2, rfl⟩))
                rw [← heq]
                exact ht ev hev
          exact hdom_mem a ha_q1
  have hzero : upperOkQ I (e.ts - e.ts) = true := by
    simpa only [sub_self] using upper_zero_of_wellFormed I hI
  have hq3_eq : q2.dropWhile (fun p => !upperOkQ I (e.ts - p.1)) =
      q2.filter (fun p => upperOkQ I (e.ts - p.1)) :=
    dropWhile_not_eq_filter _ q2
      (hq2_mono.imp fun hab ha => upper_at_anti I (sub_le_sub_left hab e.ts) ha)
  change OneSidedInvariant I constUpper (hist ++ [e]) (OneSidedSharedSinceDeque.update I constUpper st e)
  unfold OneSidedInvariant OneSidedSharedSinceDeque.update
  simp only [List.getLast?_concat, Option.map_some, Option.getD_some]
  change q2.dropWhile (fun p => !upperOkQ I (e.ts - p.1)) = _
  rw [hq3_eq, liveOneSidedAnchors_snoc]
  change q2.filter (fun p => upperOkQ I (e.ts - p.1)) =
    (oneSidedChain (ys1 ++ if betaOk then [(e.ts, b)] else [])).filter
      (fun p => upperOkQ I (e.ts - p.1))
  cases hb : betaOk
  · simp only [q2, hb, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact hq1_eq
  · simp only [q2, hb, ↓reduceIte]
    have hbd_ys := (backDominancePush_filter_upper I e.ts
      (oneSidedChain ys1) (e.ts, b) (oneSidedChain_increasing ys1) hzero).symm
    rw [backDominancePush_filter_upper I e.ts q1 (e.ts, b) hq1_inc hzero, hq1_eq, hbd_ys,
      pushChain_oneSided ys1 (e.ts, b)]

private theorem head_decideState_iff (constUpper : UpperBound ℚ)
    (xs : List (ℚ × LowerBound ℚ)) (hinc : xs.Pairwise (fun a b => a.2 < b.2)) :
    (match xs.head? with | none => false | some (_, lMin) => boundsNonemptyQ lMin constUpper) = true ↔
      ∃ p ∈ xs, boundsNonemptyQ p.2 constUpper = true := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.pairwise_cons] at hinc
    simp only [List.head?_cons, List.mem_cons]
    constructor
    · intro h; exact ⟨a, Or.inl rfl, h⟩
    · rintro ⟨p, rfl | hp, hpb⟩
      · exact hpb
      · exact boundsNonemptyQ_anti_left (hinc.1 p hp).le constUpper hpb

private theorem liveOneSidedAnchors_mem (constUpper : UpperBound ℚ)
    (hist : List SharedSinceInput) (p : ℚ × LowerBound ℚ) :
    p ∈ liveOneSidedAnchors constUpper hist ↔
      ∃ (j : Nat) (hj : j < hist.length),
        p.1 = hist[j].ts ∧
        p.2 = ((hist.drop (j + 1)).map effectiveAlphaLo).foldl maxLower (effectiveBetaLo hist[j]) ∧
        hist[j].betaGuard = true ∧
        boundsNonemptyQ (effectiveBetaLo hist[j]) constUpper = true ∧
        ∀ (k : Nat) (hk : k < hist.length), j < k →
          hist[k].alphaGuard = true ∧
          boundsNonemptyQ (effectiveAlphaLo hist[k]) constUpper = true := by
  induction hist generalizing p with
  | nil => simp [liveOneSidedAnchors]
  | cons e hist ih =>
    rw [liveOneSidedAnchors]
    have hsplit : p ∈ (if e.betaGuard && boundsNonemptyQ (effectiveBetaLo e) constUpper &&
          hist.all (fun a => a.alphaGuard && boundsNonemptyQ (effectiveAlphaLo a) constUpper)
        then [(e.ts, (hist.map effectiveAlphaLo).foldl maxLower (effectiveBetaLo e))]
        else []) ++ liveOneSidedAnchors constUpper hist ↔
        (e.betaGuard = true ∧ boundsNonemptyQ (effectiveBetaLo e) constUpper = true ∧
         hist.all (fun a => a.alphaGuard && boundsNonemptyQ (effectiveAlphaLo a) constUpper) = true ∧
         p = (e.ts, (hist.map effectiveAlphaLo).foldl maxLower (effectiveBetaLo e))) ∨
        p ∈ liveOneSidedAnchors constUpper hist := by
      split <;> rename_i hc
      · simp only [Bool.and_eq_true] at hc
        simp [hc, eq_comm (a := p)]
      · simp only [Bool.and_eq_true, not_and] at hc
        constructor
        · intro hp; exact Or.inr hp
        · intro h
          rcases h with ⟨hb1, hb2, ha, _⟩ | hp
          · exact (hc ⟨hb1, hb2⟩ ha).elim
          · exact hp
    rw [hsplit, ih]
    constructor
    · rintro (⟨hb1, hb2, hall, rfl⟩ | ⟨j, hj, hp1, hp2, hbg, hbb, hα⟩)
      · refine ⟨0, by simp, rfl, by simp, hb1, hb2, ?_⟩
        intro k hk hjk
        cases k with
        | zero => omega
        | succ k =>
          have hk' : k < hist.length := by simpa using hk
          have hm := List.all_eq_true.mp hall hist[k] (List.getElem_mem hk')
          simpa [Bool.and_eq_true] using hm
      · refine ⟨j + 1, by simpa using hj, hp1, hp2, hbg, hbb, ?_⟩
        intro k hk hjk
        cases k with
        | zero => omega
        | succ k => exact hα k (by simpa using hk) (by omega)
    · rintro ⟨j, hj, hp1, hp2, hbg, hbb, hα⟩
      cases j with
      | zero =>
        refine Or.inl ⟨hbg, hbb, List.all_eq_true.mpr ?_, ?_⟩
        · intro x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          have hkx := hα (k + 1) (by simpa using hk) (by omega)
          simpa [Bool.and_eq_true] using hkx
        · exact Prod.ext hp1 hp2
      | succ j =>
        exact Or.inr ⟨j, by simpa using hj, hp1, hp2, hbg, hbb,
          fun k hk hjk => hα (k + 1) (by simpa using hk) (by omega)⟩

theorem oneSidedSharedSince_step_correct_with_upper (I : RV.Interval)
    (constUpper : UpperBound ℚ)
    (hI : I.WellFormed) (h0 : containsQ I 0 = true)
    (hist : List SharedSinceInput) (st : OneSidedSharedSinceDeque) (e : SharedSinceInput)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts))
    (ht : ∀ x ∈ hist, x.ts ≤ e.ts)
    (hhi : ∀ x ∈ hist ++ [e], x.alphaHi = none ∧ x.betaHi = none)
    (h : OneSidedInvariant I constUpper hist st) :
    (OneSidedSharedSinceDeque.step I constUpper st e).1 =
      sharedSinceSpec I
        ((hist ++ [e]).map fun x =>
          { x with alphaHi := some constUpper, betaHi := some constUpper }) ∧
    ((OneSidedSharedSinceDeque.step I constUpper st e).1 = true ↔
      ∃ (j : Nat) (hj : j < (hist ++ [e]).length) (hne : 0 < (hist ++ [e]).length),
        containsQ I ((hist ++ [e])[(hist ++ [e]).length - 1].ts - (hist ++ [e])[j].ts) = true ∧
        ∃ x : ℝ, constUpper.holdsReal x ∧ betaHolds (hist ++ [e])[j] x ∧
          ∀ (k : Nat) (hk : k < (hist ++ [e]).length), j < k → alphaHolds (hist ++ [e])[k] x) := by
  let es := hist ++ [e]
  let esU := es.map (fun x => { x with alphaHi := some constUpper, betaHi := some constUpper })
  have hinv := oneSidedSharedSince_inv_preserved I constUpper hI hist st e hm ht h
  let res := OneSidedSharedSinceDeque.step I constUpper st e
  have hdeq : res.2.deque =
      (oneSidedChain (liveOneSidedAnchors constUpper es)).filter
        (fun p => upperOkQ I (e.ts - p.1)) := by
    simpa [OneSidedInvariant, es, List.getLast?_concat] using hinv
  have hinc : res.2.deque.Pairwise (fun a b => a.2 < b.2) :=
    hdeq ▸ (oneSidedChain_increasing _).filter _
  have hm_es : es.Pairwise (fun a b => a.ts ≤ b.ts) := List.pairwise_append.2
    ⟨hm, by simp, fun a ha x hx => (List.mem_singleton.mp hx).symm ▸ ht a ha⟩
  have hys_mono := liveOneSidedAnchors_mono constUpper es hm_es
  have hl0 : lowerOkQ I 0 = true := (Bool.and_eq_true_iff.mp h0).1
  have hmem_deq : ∀ p : ℚ × LowerBound ℚ,
      p ∈ res.2.deque ↔
        p ∈ oneSidedChain (liveOneSidedAnchors constUpper es) ∧
          upperOkQ I (e.ts - p.1) = true := by
    intro p
    rw [hdeq]
    exact List.mem_filter
  have h_real : res.1 = true ↔
      ∃ (j : Nat) (hj : j < es.length) (hne : 0 < es.length),
        containsQ I (es[es.length - 1].ts - es[j].ts) = true ∧
        ∃ x : ℝ, constUpper.holdsReal x ∧ betaHolds es[j] x ∧
          ∀ (k : Nat) (hk : k < es.length), j < k → alphaHolds es[k] x := by
    change OneSidedSharedSinceDeque.decideState constUpper res.2 = true ↔ _
    rw [OneSidedSharedSinceDeque.decideState, head_decideState_iff constUpper res.2.deque hinc]
    constructor
    · rintro ⟨p, hp_deq, hp_ne⟩
      obtain ⟨hp_wc, hup⟩ := (hmem_deq p).mp hp_deq
      have hp_ys : p ∈ liveOneSidedAnchors constUpper es :=
        (oneSidedChain_sublist _).subset hp_wc
      obtain ⟨j, hj, hp1, hp2, hbg, _, hα⟩ := (liveOneSidedAnchors_mem constUpper es p).mp hp_ys
      have hne : 0 < es.length := Nat.zero_lt_of_lt hj
      have hts_last : es[es.length - 1].ts = e.ts := by
        have heq : es.getLast? = some e := List.getLast?_concat
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at heq
        rw [heq]
      have hle_ts : es[j].ts ≤ e.ts := by
        rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hj) with hlt_idx | heq_idx
        · have := List.pairwise_iff_getElem.mp hm_es j (es.length - 1) hj (by omega) hlt_idx
          rwa [hts_last] at this
        · simp [heq_idx, hts_last]
      have hlo_ok : lowerOkQ I (es[es.length - 1].ts - es[j].ts) = true := by
        rw [hts_last]
        exact lower_at_mono I (sub_nonneg.mpr hle_ts) hl0
      have hup_ok : upperOkQ I (es[es.length - 1].ts - es[j].ts) = true := by
        rw [hts_last, ← hp1]; exact hup
      have hcont : containsQ I (es[es.length - 1].ts - es[j].ts) = true :=
        Bool.and_eq_true_iff.mpr ⟨hlo_ok, hup_ok⟩
      rw [hp2, foldl_maxLower_cons,
        show constUpper = ([constUpper] : List (UpperBound ℚ)).foldl minUpper .posInf by
          simp [List.foldl_cons, List.foldl_nil, minUpper_left_id],
        boundsNonemptyQ_foldl_iff] at hp_ne
      obtain ⟨x, hxL, hxU⟩ := hp_ne
      have hx_const : constUpper.holdsReal x := hxU constUpper List.mem_cons_self
      have hhi_j := hhi es[j] (List.getElem_mem hj)
      have hβ_hi : (effectiveBetaHi es[j]).holdsReal x := by
        simp [effectiveBetaHi, hhi_j.2, UpperBound.holdsReal, castUpper, UpperBound.satisfies]
      refine ⟨j, hj, hne, hcont, x, hx_const, ⟨hbg, hxL _ List.mem_cons_self, hβ_hi⟩, ?_⟩
      intro k hk hjk
      have hαk := hα k hk hjk
      have hhi_k := hhi es[k] (List.getElem_mem hk)
      have hα_hi : (effectiveAlphaHi es[k]).holdsReal x := by
        simp [effectiveAlphaHi, hhi_k.1, UpperBound.holdsReal, castUpper, UpperBound.satisfies]
      have hα_lo : (effectiveAlphaLo es[k]).holdsReal x := by
        have hmem : effectiveAlphaLo es[k] ∈ (es.drop (j + 1)).map effectiveAlphaLo := by
          apply List.mem_map.mpr
          refine ⟨es[k], ?_, rfl⟩
          have hk' : k - (j + 1) < (es.drop (j + 1)).length := by simp; omega
          have heq : (es.drop (j + 1))[k - (j + 1)] = es[k] := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← heq]; exact List.getElem_mem hk'
        exact hxL _ (List.mem_cons_of_mem _ hmem)
      exact ⟨hαk.1, hα_lo, hα_hi⟩
    · rintro ⟨j, hj, hne, hcont, x, hconst, ⟨hbg, hβ_lo, _⟩, hα⟩
      have hne_pos : 0 < es.length := Nat.zero_lt_of_lt hj
      have hlt_last : es.length - 1 < es.length := Nat.sub_lt hne_pos Nat.one_pos
      have hts_last : es[es.length - 1].ts = e.ts := by
        have heq : es.getLast? = some e := List.getLast?_concat
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt_last, Option.some.injEq] at heq
        rw [heq]
      have hup_j : upperOkQ I (e.ts - es[j].ts) = true := by
        rw [← hts_last]
        exact (Bool.and_eq_true_iff.mp hcont).2
      let p : ℚ × LowerBound ℚ :=
        (es[j].ts, ((es.drop (j + 1)).map effectiveAlphaLo).foldl maxLower (effectiveBetaLo es[j]))
      have hp_ne : boundsNonemptyQ p.2 constUpper = true := by
        dsimp only [p]
        rw [foldl_maxLower_cons,
          show constUpper = ([constUpper] : List (UpperBound ℚ)).foldl minUpper .posInf by
            simp [List.foldl_cons, List.foldl_nil, minUpper_left_id],
          boundsNonemptyQ_foldl_iff]
        refine ⟨x, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact hβ_lo
          · obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hl'
            exact (drop_mem_iff_idx es j (fun y => (effectiveAlphaLo y).holdsReal x)).mpr
              (fun k hk hjk => (hα k hk hjk).2.1) ev hev
        · intro u hu
          rw [List.mem_singleton.mp hu]
          exact hconst
      have hp_mem : p ∈ liveOneSidedAnchors constUpper es := by
        rw [liveOneSidedAnchors_mem]
        refine ⟨j, hj, rfl, rfl, hbg, (boundsNonemptyQ_iff_exists_real _ _).mpr ⟨x, hβ_lo, hconst⟩, ?_⟩
        intro k hk hjk
        exact ⟨(hα k hk hjk).1,
          (boundsNonemptyQ_iff_exists_real _ _).mpr ⟨x, (hα k hk hjk).2.1, hconst⟩⟩
      obtain ⟨q, hq_wc, hq_time, hq_bound⟩ :=
        oneSidedChain_covers (liveOneSidedAnchors constUpper es) hys_mono p hp_mem
      exact ⟨q, (hmem_deq q).mpr ⟨hq_wc, upper_at_anti I (sub_le_sub_left hq_time e.ts) hup_j⟩,
        boundsNonemptyQ_anti_left hq_bound constUpper hp_ne⟩
  have h_spec : sharedSinceSpec I esU = true ↔
      ∃ (j : Nat) (hj : j < es.length) (hne : 0 < es.length),
        containsQ I (es[es.length - 1].ts - es[j].ts) = true ∧
        ∃ x : ℝ, constUpper.holdsReal x ∧ betaHolds es[j] x ∧
          ∀ (k : Nat) (hk : k < es.length), j < k → alphaHolds es[k] x := by
    rw [sharedSinceSpec_iff_exists]
    constructor
    · rintro ⟨j, hjU, hneU, hcont, x, hβ, hα⟩
      have hj : j < es.length := by simpa [esU] using hjU
      have hne : 0 < es.length := by simpa [esU] using hneU
      have hts_last : esU[esU.length - 1].ts = es[es.length - 1].ts := by
        simp [esU]
      have hts_j : esU[j].ts = es[j].ts := by simp [esU]
      rw [hts_last, hts_j] at hcont
      have hconst : constUpper.holdsReal x := by
        simpa [esU, betaHolds, effectiveBetaHi] using hβ.2.2
      have hhi_j := hhi es[j] (List.getElem_mem hj)
      have hβ' : betaHolds es[j] x := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [esU, betaHolds] using hβ.1
        · simpa [esU, betaHolds, effectiveBetaLo] using hβ.2.1
        · simp [effectiveBetaHi, hhi_j.2, UpperBound.holdsReal, castUpper, UpperBound.satisfies]
      refine ⟨j, hj, hne, hcont, x, hconst, hβ', ?_⟩
      intro k hk hjk
      have hkU : k < esU.length := by simpa [esU] using hk
      have hαk := hα k hkU hjk
      have hhi_k := hhi es[k] (List.getElem_mem hk)
      refine ⟨?_, ?_, ?_⟩
      · simpa [esU, alphaHolds] using hαk.1
      · simpa [esU, alphaHolds, effectiveAlphaLo] using hαk.2.1
      · simp [effectiveAlphaHi, hhi_k.1, UpperBound.holdsReal, castUpper, UpperBound.satisfies]
    · rintro ⟨j, hj, hne, hcont, x, hconst, hβ, hα⟩
      have hjU : j < esU.length := by simpa [esU] using hj
      have hneU : 0 < esU.length := by simpa [esU] using hne
      have hts_last : esU[esU.length - 1].ts = es[es.length - 1].ts := by
        simp [esU]
      have hts_j : esU[j].ts = es[j].ts := by simp [esU]
      have hβ' : betaHolds esU[j] x := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [esU, betaHolds] using hβ.1
        · simpa [esU, betaHolds, effectiveBetaLo] using hβ.2.1
        · simpa [esU, betaHolds, effectiveBetaHi] using hconst
      refine ⟨j, hjU, hneU, by rwa [hts_last, hts_j], x, hβ', ?_⟩
      intro k hkU hjk
      have hk : k < es.length := by simpa [esU] using hkU
      have hαk := hα k hk hjk
      refine ⟨?_, ?_, ?_⟩
      · simpa [esU, alphaHolds] using hαk.1
      · simpa [esU, alphaHolds, effectiveAlphaLo] using hαk.2.1
      · simpa [esU, alphaHolds, effectiveAlphaHi] using hconst
  have hbool : res.1 = sharedSinceSpec I esU := by
    rw [Bool.eq_iff_iff]
    exact h_real.trans h_spec.symm
  exact ⟨hbool, h_real⟩

theorem oneSidedSharedSince_step_correct (I : RV.Interval)
    (hI : I.WellFormed) (h0 : containsQ I 0 = true)
    (hist : List SharedSinceInput) (st : OneSidedSharedSinceDeque) (e : SharedSinceInput)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts))
    (ht : ∀ x ∈ hist, x.ts ≤ e.ts)
    (hhi : ∀ x ∈ hist ++ [e], x.alphaHi = none ∧ x.betaHi = none)
    (h : OneSidedInvariant I .posInf hist st) :
    (OneSidedSharedSinceDeque.step I .posInf st e).1 = sharedSinceSpec I (hist ++ [e]) := by
  have hmain := oneSidedSharedSince_step_correct_with_upper I .posInf hI h0 hist st e hm ht hhi h
  rw [Bool.eq_iff_iff, hmain.2, sharedSinceSpec_iff_exists]
  simp [UpperBound.holdsReal, castUpper, UpperBound.satisfies]

end OneSidedSharedSinceDeque

/-! ## Algorithm 1B: `TwoSidedSharedSince` (Arbitrary Intervals & Two-Sided Bounds) -/

/-! ### Theorem 1.2: Pairwise Helly Decomposition -/

private theorem foldl_maxLower_mem (init : LowerBound ℚ) (ls : List (LowerBound ℚ)) :
    ls.foldl maxLower init = init ∨ ls.foldl maxLower init ∈ ls := by
  induction ls generalizing init with
  | nil => exact Or.inl rfl
  | cons a ls ih =>
    simp only [List.foldl_cons]
    rcases ih (maxLower init a) with h | h
    · rw [h]
      rcases max_choice init a with hm | ha
      · exact Or.inl hm
      · exact Or.inr (by simp [maxLower, ha])
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem foldl_minUpper_mem (init : UpperBound ℚ) (us : List (UpperBound ℚ)) :
    us.foldl minUpper init = init ∨ us.foldl minUpper init ∈ us := by
  induction us generalizing init with
  | nil => exact Or.inl rfl
  | cons a us ih =>
    simp only [List.foldl_cons]
    rcases ih (minUpper init a) with h | h
    · rw [h]
      rcases min_choice init a with hm | ha
      · exact Or.inl hm
      · exact Or.inr (by simp [minUpper, ha])
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem boundsNonemptyQ_foldl_pairwise_iff
    (initL : LowerBound ℚ) (L : List (LowerBound ℚ))
    (initU : UpperBound ℚ) (U : List (UpperBound ℚ)) :
    boundsNonemptyQ (L.foldl maxLower initL) (U.foldl minUpper initU) = true ↔
      ∀ l ∈ initL :: L, ∀ u ∈ initU :: U, boundsNonemptyQ l u = true := by
  rw [foldl_maxLower_cons, foldl_minUpper_cons, boundsNonemptyQ_foldl_iff]
  constructor
  · rintro ⟨x, hL, hU⟩ l hl u hu
    rw [boundsNonemptyQ_iff_exists_real]
    exact ⟨x, hL l hl, hU u hu⟩
  · intro hall
    rw [← boundsNonemptyQ_foldl_iff]
    have hL : (initL :: L).foldl maxLower .negInf ∈ initL :: L := by
      rw [← foldl_maxLower_cons]
      rcases foldl_maxLower_mem initL L with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    have hU : (initU :: U).foldl minUpper .posInf ∈ initU :: U := by
      rw [← foldl_minUpper_cons]
      rcases foldl_minUpper_mem initU U with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    exact hall _ hL _ hU

/-- **Theorem 1.2 (Pairwise Helly Decomposition)**:
    `B_j ∩ ⋂_{k ∈ (j, i]} A_k ≠ ∅` iff `B_j ≠ ∅`, `∀ k, A_k ≠ ∅`,
    `⋂_{k ∈ (j, i]} A_k ≠ ∅`, `∀ k, nonempty(ell_k, U_j^β)`, and `∀ k, nonempty(L_j^β, u_k)`. -/
theorem twoSided_helly_decomposition (βLo : LowerBound ℚ) (βHi : UpperBound ℚ)
    (alphas : List (LowerBound ℚ × UpperBound ℚ)) :
    boundsNonemptyQ ((alphas.map Prod.fst).foldl maxLower βLo)
      ((alphas.map Prod.snd).foldl minUpper βHi) = true ↔
      boundsNonemptyQ βLo βHi = true ∧
      (∀ a ∈ alphas, boundsNonemptyQ a.1 a.2 = true) ∧
      boundsNonemptyQ ((alphas.map Prod.fst).foldl maxLower .negInf)
        ((alphas.map Prod.snd).foldl minUpper .posInf) = true ∧
      (∀ a ∈ alphas, boundsNonemptyQ a.1 βHi = true) ∧
      (∀ a ∈ alphas, boundsNonemptyQ βLo a.2 = true) := by
  rw [boundsNonemptyQ_foldl_pairwise_iff βLo (alphas.map Prod.fst) βHi (alphas.map Prod.snd)]
  have halpha_iff : boundsNonemptyQ ((alphas.map Prod.fst).foldl maxLower .negInf)
        ((alphas.map Prod.snd).foldl minUpper .posInf) = true ↔
      ∀ a ∈ alphas, ∀ b ∈ alphas, boundsNonemptyQ a.1 b.2 = true := by
    constructor
    · intro h a ha b hb
      rw [boundsNonemptyQ_foldl_iff] at h
      obtain ⟨x, hL, hU⟩ := h
      rw [boundsNonemptyQ_iff_exists_real]
      exact ⟨x, hL _ (List.mem_map.mpr ⟨a, ha, rfl⟩), hU _ (List.mem_map.mpr ⟨b, hb, rfl⟩)⟩
    · intro hall
      cases alphas with
      | nil => simp
      | cons a0 tl =>
        simp only [List.map_cons, List.foldl_cons, maxLower_left_id, minUpper_left_id]
        rw [boundsNonemptyQ_foldl_pairwise_iff]
        intro l hl u hu
        have hl' : ∃ a ∈ a0 :: tl, a.1 = l := by
          rcases List.mem_cons.mp hl with rfl | hm
          · exact ⟨a0, List.mem_cons_self, rfl⟩
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
            exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩
        have hu' : ∃ b ∈ a0 :: tl, b.2 = u := by
          rcases List.mem_cons.mp hu with rfl | hm
          · exact ⟨a0, List.mem_cons_self, rfl⟩
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
            exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
        obtain ⟨a, ha, rfl⟩ := hl'
        obtain ⟨b, hb, rfl⟩ := hu'
        exact hall a ha b hb
  constructor
  · intro h
    refine ⟨h βLo List.mem_cons_self βHi List.mem_cons_self, ?_, ?_, ?_, ?_⟩
    · intro a ha
      exact h a.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
        a.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    · rw [halpha_iff]
      intro a ha b hb
      exact h a.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
        b.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
    · intro a ha
      exact h a.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
        βHi List.mem_cons_self
    · intro a ha
      exact h βLo List.mem_cons_self
        a.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
  · rintro ⟨hβ, _, hα, hαβ, hβα⟩ l hl u hu
    rw [halpha_iff] at hα
    rcases List.mem_cons.mp hl with rfl | hl'
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact hβ
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu'
        exact hβα b hb
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl'
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hαβ a ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu'
        exact hα a ha b hb

/-! ### Indexed Monotone Chains (`alphaLDeque` / `alphaUDeque`) and Lemma 1.3 -/

def idxWindowChain {β : Type} [LinearOrder β] : List (Nat × β) → List (Nat × β) :=
  List.foldl (fun acc x => acc.filter (fun q => decide (x.2 < q.2)) ++ [x]) []

theorem idxWindowChain_append {β : Type} [LinearOrder β]
    (xs : List (Nat × β)) (p : Nat × β) :
    idxWindowChain (xs ++ [p]) =
      (idxWindowChain xs).filter (fun q => decide (p.2 < q.2)) ++ [p] := by
  simp [idxWindowChain, List.foldl_append]

theorem idxWindowChain_sublist {β : Type} [LinearOrder β]
    (xs : List (Nat × β)) : (idxWindowChain xs).Sublist xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [idxWindowChain]
  | append_singleton xs p ih =>
    rw [idxWindowChain_append]
    apply List.Sublist.append
    · exact (List.Sublist.filter _ ih).trans List.filter_sublist
    · exact List.Sublist.refl _

theorem idxWindowChain_decreasing {β : Type} [LinearOrder β]
    (xs : List (Nat × β)) : (idxWindowChain xs).Pairwise (fun a b => b.2 < a.2) := by
  induction xs using List.reverseRecOn with
  | nil => simp [idxWindowChain]
  | append_singleton xs p ih =>
    rw [idxWindowChain_append]
    apply List.pairwise_append.2
    refine ⟨List.Pairwise.filter _ ih, by simp, ?_⟩
    intro q hq b hb
    rw [List.mem_singleton.mp hb]
    exact of_decide_eq_true (List.mem_filter.mp hq).2

theorem idxWindowChain_filter_idx {β : Type} [LinearOrder β] (cut : Nat)
    (xs : List (Nat × β)) (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (idxWindowChain xs).filter (fun a => decide (cut ≤ a.1)) =
      idxWindowChain (xs.filter (fun a => decide (cut ≤ a.1))) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    let ok := fun a : Nat × β => decide (cut ≤ a.1)
    let stronger := fun a : Nat × β => decide (p.2 < a.2)
    have hb := List.pairwise_append.1 hm
    change (idxWindowChain (xs ++ [p])).filter ok = idxWindowChain ((xs ++ [p]).filter ok)
    have hmove : ((idxWindowChain xs).filter stronger).filter ok =
        ((idxWindowChain xs).filter ok).filter stronger := by
      simp only [List.filter_filter, Bool.and_comm]
    rw [idxWindowChain_append, List.filter_append, List.filter_append, hmove, ih hb.1]
    by_cases h : cut ≤ p.1
    · have hp : [p].filter ok = [p] := by simp [ok, h]
      rw [hp, idxWindowChain_append]
    · have hp : [p].filter ok = [] := by simp [ok, h]
      have hx : xs.filter ok = [] := List.filter_eq_nil_iff.2 fun a ha ho =>
        h ((of_decide_eq_true ho).trans (hb.2.2 a ha p (List.mem_singleton_self _)))
      rw [hp, hx]
      rfl

theorem idxWindowChain_covers {β : Type} [LinearOrder β] (xs : List (Nat × β))
    (hm : xs.Pairwise (fun a b => a.1 ≤ b.1)) (a : Nat × β) (ha : a ∈ xs) :
    ∃ b ∈ idxWindowChain xs, a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton xs p ih =>
    rw [idxWindowChain_append]
    have hb := List.pairwise_append.1 hm
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨b, hb', hidx, hbound⟩ := ih hb.1 ha
      by_cases h : p.2 < b.2
      · exact ⟨b, List.mem_append_left _ (List.mem_filter.2 ⟨hb', decide_eq_true h⟩), hidx, hbound⟩
      · exact ⟨p, List.mem_append_right _ (List.mem_singleton_self _),
          hb.2.2 a ha p (List.mem_singleton_self _), hbound.trans (le_of_not_gt h)⟩
    · exact ⟨a, List.mem_append_right _ (List.mem_singleton_self _), le_rfl, le_rfl⟩

def alphaSuffixConsistent (hist : List SharedSinceInput) (j : Nat) : Prop :=
  (∀ (k : Nat) (hk : k < hist.length), j < k → alphaValid hist[k] = true) ∧
  (∀ (k₀ k₁ : Nat) (hk₀ : k₀ < hist.length) (hk₁ : k₁ < hist.length),
    j < k₀ → k₀ < k₁ →
      boundsNonemptyQ (effectiveAlphaLo hist[k₀]) (effectiveAlphaHi hist[k₁]) = true ∧
      boundsNonemptyQ (effectiveAlphaLo hist[k₁]) (effectiveAlphaHi hist[k₀]) = true)

def alphasL (jCut : Nat) (hist : List SharedSinceInput) : List (Nat × LowerBound ℚ) :=
  (List.range hist.length).filterMap fun k =>
    if jCut < k then hist[k]?.map (fun e => (k, effectiveAlphaLo e)) else none

def alphasU (jCut : Nat) (hist : List SharedSinceInput) : List (Nat × UpperBound ℚ) :=
  (List.range hist.length).filterMap fun k =>
    if jCut < k then hist[k]?.map (fun e => (k, effectiveAlphaHi e)) else none

private theorem alphasL_mono (jCut : Nat) (hist : List SharedSinceInput) :
    (alphasL jCut hist).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold alphasL
  apply List.Pairwise.filterMap _ _ (List.pairwise_lt_range (n := hist.length))
  intro a b hab a' ha b' hb
  split at ha <;> split at hb <;> simp at ha hb
  · rcases ha with ⟨e1, _, rfl⟩
    rcases hb with ⟨e2, _, rfl⟩
    exact hab.le

private theorem alphasU_mono (jCut : Nat) (hist : List SharedSinceInput) :
    (alphasU jCut hist).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold alphasU
  apply List.Pairwise.filterMap _ _ (List.pairwise_lt_range (n := hist.length))
  intro a b hab a' ha b' hb
  split at ha <;> split at hb <;> simp at ha hb
  · rcases ha with ⟨e1, _, rfl⟩
    rcases hb with ⟨e2, _, rfl⟩
    exact hab.le

private theorem alphasL_mem_iff (jCut : Nat) (hist : List SharedSinceInput) (p : Nat × LowerBound ℚ) :
    p ∈ alphasL jCut hist ↔
      ∃ (k : Nat) (hk : k < hist.length), jCut < k ∧ p = (k, effectiveAlphaLo hist[k]) := by
  unfold alphasL
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    split at h
    · rename_i hjk
      have hget : hist[k]? = some hist[k] := by simp [hk]
      rw [hget] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨k, hk, hjk, h.symm⟩
    · simp at h
  · rintro ⟨k, hk, hjk, rfl⟩
    refine ⟨k, hk, ?_⟩
    simp [hjk, hk]

private theorem alphasU_mem_iff (jCut : Nat) (hist : List SharedSinceInput) (p : Nat × UpperBound ℚ) :
    p ∈ alphasU jCut hist ↔
      ∃ (k : Nat) (hk : k < hist.length), jCut < k ∧ p = (k, effectiveAlphaHi hist[k]) := by
  unfold alphasU
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    split at h
    · rename_i hjk
      have hget : hist[k]? = some hist[k] := by simp [hk]
      rw [hget] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨k, hk, hjk, h.symm⟩
    · simp at h
  · rintro ⟨k, hk, hjk, rfl⟩
    refine ⟨k, hk, ?_⟩
    simp [hjk, hk]

private theorem alphasL_snoc_clean (jCut₁ jCut : Nat) (hj : jCut ≤ jCut₁)
    (hist : List SharedSinceInput) (e : SharedSinceInput) :
    alphasL jCut₁ (hist ++ [e]) =
      (alphasL jCut hist).filter (fun p => decide (jCut₁ < p.1)) ++
        (if jCut₁ < hist.length then [(hist.length, effectiveAlphaLo e)] else []) := by
  unfold alphasL
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  congr 1
  · suffices ∀ (ks : List Nat), (∀ k ∈ ks, k < hist.length) →
        ks.filterMap (fun k =>
          if jCut₁ < k then (hist ++ [e])[k]?.map (fun x => (k, effectiveAlphaLo x)) else none) =
        (ks.filterMap (fun k =>
          if jCut < k then hist[k]?.map (fun x => (k, effectiveAlphaLo x)) else none)).filter
          (fun p => decide (jCut₁ < p.1)) from
      this (List.range hist.length) (fun k hk => List.mem_range.mp hk)
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have hk : k < hist.length := hks k List.mem_cons_self
      have ih' := ih (fun m hm => hks m (List.mem_cons_of_mem _ hm))
      have hget1 : (hist ++ [e])[k]? = some hist[k] := by
        rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      have hget2 : hist[k]? = some hist[k] := List.getElem?_eq_getElem hk
      simp only [List.filterMap_cons]
      by_cases h1 : jCut₁ < k
      · have h2 : jCut < k := Nat.lt_of_le_of_lt hj h1
        simp only [h1, ↓reduceIte, h2, hget1, hget2, Option.map_some, List.filter_cons,
          decide_eq_true_eq, ih']
      · by_cases h2 : jCut < k
        · simp only [h1, ↓reduceIte, h2, hget2, Option.map_some, List.filter_cons,
            decide_eq_true_eq, ih']
        · simp only [h1, ↓reduceIte, h2, ih']
  · by_cases hc : jCut₁ < hist.length <;> simp [hc]

private theorem alphasU_snoc_clean (jCut₁ jCut : Nat) (hj : jCut ≤ jCut₁)
    (hist : List SharedSinceInput) (e : SharedSinceInput) :
    alphasU jCut₁ (hist ++ [e]) =
      (alphasU jCut hist).filter (fun p => decide (jCut₁ < p.1)) ++
        (if jCut₁ < hist.length then [(hist.length, effectiveAlphaHi e)] else []) := by
  unfold alphasU
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  congr 1
  · suffices ∀ (ks : List Nat), (∀ k ∈ ks, k < hist.length) →
        ks.filterMap (fun k =>
          if jCut₁ < k then (hist ++ [e])[k]?.map (fun x => (k, effectiveAlphaHi x)) else none) =
        (ks.filterMap (fun k =>
          if jCut < k then hist[k]?.map (fun x => (k, effectiveAlphaHi x)) else none)).filter
          (fun p => decide (jCut₁ < p.1)) from
      this (List.range hist.length) (fun k hk => List.mem_range.mp hk)
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have hk : k < hist.length := hks k List.mem_cons_self
      have ih' := ih (fun m hm => hks m (List.mem_cons_of_mem _ hm))
      have hget1 : (hist ++ [e])[k]? = some hist[k] := by
        rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      have hget2 : hist[k]? = some hist[k] := List.getElem?_eq_getElem hk
      simp only [List.filterMap_cons]
      by_cases h1 : jCut₁ < k
      · have h2 : jCut < k := Nat.lt_of_le_of_lt hj h1
        simp only [h1, ↓reduceIte, h2, hget1, hget2, Option.map_some, List.filter_cons,
          decide_eq_true_eq, ih']
      · by_cases h2 : jCut < k
        · simp only [h1, ↓reduceIte, h2, hget2, Option.map_some, List.filter_cons,
            decide_eq_true_eq, ih']
        · simp only [h1, ↓reduceIte, h2, ih']
  · by_cases hc : jCut₁ < hist.length <;> simp [hc]

/-- **Lemma 1.3 (`twoSided_suffix_cut_lemma`)**:
    Advancing `jCut` via `alphaLDeque` and `alphaUDeque` conflict prefixes preserves the exact
    suffix pairwise `α`-consistency characterization `alphaSuffixConsistent (hist ++ [e]) j ↔ jCut' ≤ j`. -/
theorem twoSided_suffix_cut_lemma (hist : List SharedSinceInput) (jCut : Nat)
    (alphaLDeque : List (Nat × LowerBound ℚ)) (alphaUDeque : List (Nat × UpperBound ℚ))
    (e : SharedSinceInput)
    (hjCut_le : jCut ≤ hist.length)
    (hjCut : ∀ j < hist.length, alphaSuffixConsistent hist j ↔ jCut ≤ j)
    (hL : alphaLDeque = idxWindowChain (alphasL jCut hist))
    (hU : alphaUDeque = idxWindowChain (β := (UpperBound ℚ)ᵒᵈ) (alphasU jCut hist)) :
    let ell := effectiveAlphaLo e
    let u := effectiveAlphaHi e
    let jCut' :=
      if alphaValid e then
        let conflictL := alphaLDeque.takeWhile (fun p => !boundsNonemptyQ p.2 u)
        let conflictU := alphaUDeque.takeWhile (fun p => !boundsNonemptyQ ell p.2)
        max jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                      ((conflictU.getLast?.map Prod.fst).getD 0))
      else hist.length
    jCut' ≤ hist.length ∧
    (∀ j < hist.length + 1, alphaSuffixConsistent (hist ++ [e]) j ↔ jCut' ≤ j) := by
  intro ell u jCut'
  by_cases ha : alphaValid e = true
  · simp only [jCut', ha, ↓reduceIte]
    let conflictL := alphaLDeque.takeWhile (fun p => !boundsNonemptyQ p.2 u)
    let conflictU := alphaUDeque.takeWhile (fun p => !boundsNonemptyQ ell p.2)
    have hL_dec : alphaLDeque.Pairwise (fun a b => b.2 < a.2) :=
      hL ▸ idxWindowChain_decreasing _
    have hU_inc : alphaUDeque.Pairwise (fun a b => a.2 < b.2) :=
      hU ▸ idxWindowChain_decreasing (β := (UpperBound ℚ)ᵒᵈ) _
    have hcL_le : (conflictL.getLast?.map Prod.fst).getD 0 ≤ hist.length := by
      cases hg : conflictL.getLast? with
      | none => simp
      | some p =>
        have hp_mem : p ∈ alphasL jCut hist :=
          (idxWindowChain_sublist _).subset (hL ▸ List.takeWhile_subset _
            (List.mem_of_getLast? hg))
        obtain ⟨k, hk, _, heq⟩ := (alphasL_mem_iff jCut hist p).mp hp_mem
        simp only [Option.map_some, Option.getD_some]
        rw [heq]
        exact hk.le
    have hcU_le : (conflictU.getLast?.map Prod.fst).getD 0 ≤ hist.length := by
      cases hg : conflictU.getLast? with
      | none => simp
      | some p =>
        have hp_mem : p ∈ alphasU jCut hist :=
          (idxWindowChain_sublist (β := (UpperBound ℚ)ᵒᵈ) _).subset
            (hU ▸ List.takeWhile_subset _ (List.mem_of_getLast? hg))
        obtain ⟨k, hk, _, heq⟩ := (alphasU_mem_iff jCut hist p).mp hp_mem
        simp only [Option.map_some, Option.getD_some]
        rw [heq]
        exact hk.le
    have hjCut'_le : max jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
        ((conflictU.getLast?.map Prod.fst).getD 0)) ≤ hist.length := by
      omega
    refine ⟨hjCut'_le, fun j hj => ?_⟩
    constructor
    · intro hsuf
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
      · exact hjCut'_le
      · have hsuf_hist : alphaSuffixConsistent hist j := by
          refine ⟨fun k hk hjk => ?_, fun k₀ k₁ hk₀ hk₁ hjk₀ hk01 => ?_⟩
          · have hk' := hsuf.1 k (by simp; omega) hjk
            simpa [List.getElem_append_left hk] using hk'
          · have hk' := hsuf.2 k₀ k₁ (by simp; omega) (by simp; omega) hjk₀ hk01
            simpa [List.getElem_append_left hk₀, List.getElem_append_left hk₁] using hk'
        have hjCut_j : jCut ≤ j := (hjCut j hj_lt).mp hsuf_hist
        have hL_j : (conflictL.getLast?.map Prod.fst).getD 0 ≤ j := by
          cases hg : conflictL.getLast? with
          | none => simp
          | some p =>
            have hp_tw := List.mem_of_getLast? hg
            have hp_mem : p ∈ alphasL jCut hist :=
              (idxWindowChain_sublist _).subset (hL ▸ List.takeWhile_subset _ hp_tw)
            obtain ⟨k, hk, _, heq⟩ := (alphasL_mem_iff jCut hist p).mp hp_mem
            have hp_conf := List.mem_takeWhile_imp hp_tw
            simp only [Bool.not_eq_true'] at hp_conf
            by_contra hlt
            have hjk : j < k := Nat.lt_of_not_ge (by simpa [hg, heq] using hlt)
            have hk_last : k < hist.length := hk
            have hpair := hsuf.2 k hist.length (by simp; omega) (by simp) hjk hk_last
            simp only [List.getElem_append_left hk, List.getElem_append_right (le_refl _),
              Nat.sub_self, List.getElem_singleton] at hpair
            have hfalse : boundsNonemptyQ p.2 u = true := by
              rw [heq]; exact hpair.1
            rw [hp_conf] at hfalse
            cases hfalse
        have hU_j : (conflictU.getLast?.map Prod.fst).getD 0 ≤ j := by
          cases hg : conflictU.getLast? with
          | none => simp
          | some p =>
            have hp_tw := List.mem_of_getLast? hg
            have hp_mem : p ∈ alphasU jCut hist :=
              (idxWindowChain_sublist (β := (UpperBound ℚ)ᵒᵈ) _).subset
                (hU ▸ List.takeWhile_subset _ hp_tw)
            obtain ⟨k, hk, _, heq⟩ := (alphasU_mem_iff jCut hist p).mp hp_mem
            have hp_conf := List.mem_takeWhile_imp hp_tw
            simp only [Bool.not_eq_true'] at hp_conf
            by_contra hlt
            have hjk : j < k := Nat.lt_of_not_ge (by simpa [hg, heq] using hlt)
            have hpair := hsuf.2 k hist.length (by simp; omega) (by simp) hjk hk
            simp only [List.getElem_append_left hk, List.getElem_append_right (le_refl _),
              Nat.sub_self, List.getElem_singleton] at hpair
            have hfalse : boundsNonemptyQ ell p.2 = true := by
              rw [heq]; exact hpair.2
            rw [hp_conf] at hfalse
            cases hfalse
        dsimp only [conflictL, conflictU] at hL_j hU_j ⊢
        omega
    · intro hj_ge
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
      · refine ⟨fun k hk hjk => by simp at hk; omega, fun k₀ k₁ hk₀ hk₁ hjk₀ _ => ?_⟩
        simp at hk₁; omega
      · have hjCut_j : jCut ≤ j := le_trans (le_max_left _ _) hj_ge
        have hsuf_hist := (hjCut j hj_lt).mpr hjCut_j
        refine ⟨fun k hk hjk => ?_, fun k₀ k₁ hk₀ hk₁ hjk₀ hk01 => ?_⟩
        · simp only [List.length_append, List.length_singleton] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
          · rw [List.getElem_append_left hk']
            exact hsuf_hist.1 k hk' hjk
          · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            exact ha
        · simp only [List.length_append, List.length_singleton] at hk₁
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk₁ with hk₁' | rfl
          · have hk₀' : k₀ < hist.length := hk01.trans hk₁'
            rw [List.getElem_append_left hk₀', List.getElem_append_left hk₁']
            exact hsuf_hist.2 k₀ k₁ hk₀' hk₁' hjk₀ hk01
          · have hk₀' : k₀ < hist.length := hk01
            simp only [List.getElem_append_left hk₀', List.getElem_append_right le_rfl,
              Nat.sub_self, List.getElem_singleton]
            have hjk₀_cut : jCut < k₀ := Nat.lt_of_le_of_lt hjCut_j hjk₀
            constructor
            · by_contra hbad
              have hfalse : boundsNonemptyQ (effectiveAlphaLo hist[k₀]) u = false := by
                cases hc : boundsNonemptyQ (effectiveAlphaLo hist[k₀]) u
                · rfl
                · exact (hbad hc).elim
              have hp_mem : (k₀, effectiveAlphaLo hist[k₀]) ∈ alphasL jCut hist :=
                (alphasL_mem_iff jCut hist _).mpr ⟨k₀, hk₀', hjk₀_cut, rfl⟩
              obtain ⟨b, hb_mem, hk0b, hlb⟩ :=
                idxWindowChain_covers (alphasL jCut hist) (alphasL_mono jCut hist) _ hp_mem
              rw [← hL] at hb_mem
              have hb_bad : boundsNonemptyQ b.2 u = false := by
                cases hc : boundsNonemptyQ b.2 u
                · rfl
                · exfalso
                  have := boundsNonemptyQ_anti_left hlb u hc
                  rw [this] at hfalse; cases hfalse
              have hpair_tw : alphaLDeque.Pairwise
                  (fun a b => (!boundsNonemptyQ b.2 u) = true → (!boundsNonemptyQ a.2 u) = true) :=
                hL_dec.imp fun {a b} hab h => by
                  simp only [Bool.not_eq_true'] at h ⊢
                  cases hc : boundsNonemptyQ a.2 u
                  · rfl
                  · have := boundsNonemptyQ_anti_left hab.le u hc
                    rw [this] at h; cases h
              have hb_conf : b ∈ conflictL := by
                dsimp only [conflictL]
                rw [takeWhile_eq_filter _ _ hpair_tw, List.mem_filter]
                exact ⟨hb_mem, by simp [hb_bad]⟩
              -- Use conflictL_last_ge: every element in conflictL has .1 ≤ conflictL.getLast.1
              have hc_mono : conflictL.Pairwise (fun a b => a.1 ≤ b.1) := by
                have hsub : conflictL.Sublist (alphasL jCut hist) :=
                  (List.takeWhile_sublist _).trans (hL ▸ idxWindowChain_sublist _)
                exact (alphasL_mono jCut hist).sublist hsub
              have hb_le_last : b.1 ≤ (conflictL.getLast?.map Prod.fst).getD 0 := by
                cases hgl : conflictL.getLast? with
                | none => rw [List.getLast?_eq_none_iff.mp hgl] at hb_conf; cases hb_conf
                | some q =>
                  simp only [Option.map_some, Option.getD_some]
                  obtain ⟨pref, hpref⟩ := List.getLast?_eq_some_iff.mp hgl
                  rw [hpref] at hb_conf hc_mono
                  rcases List.mem_append.mp hb_conf with hb_p | hb_q
                  · exact (List.pairwise_append.mp hc_mono).2.2 b hb_p q List.mem_cons_self
                  · rw [List.mem_singleton.mp hb_q]
              have : k₀ ≤ j := hk0b.trans (hb_le_last.trans (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hj_ge)
              omega
            · by_contra hbad
              have hfalse : boundsNonemptyQ ell (effectiveAlphaHi hist[k₀]) = false := by
                cases hc : boundsNonemptyQ ell (effectiveAlphaHi hist[k₀])
                · rfl
                · exact (hbad hc).elim
              have hp_mem : ((k₀, OrderDual.toDual (effectiveAlphaHi hist[k₀])) :
                  Nat × (UpperBound ℚ)ᵒᵈ) ∈ alphasU jCut hist :=
                (alphasU_mem_iff jCut hist _).mpr ⟨k₀, hk₀', hjk₀_cut, rfl⟩
              obtain ⟨b, hb_mem, hk0b, hub⟩ :=
                idxWindowChain_covers (β := (UpperBound ℚ)ᵒᵈ) (alphasU jCut hist)
                  (alphasU_mono jCut hist) _ hp_mem
              let b' : Nat × UpperBound ℚ := (b.1, OrderDual.ofDual b.2)
              have hb_mem' : b' ∈ alphaUDeque := by rw [hU]; exact hb_mem
              have hub' : b'.2 ≤ effectiveAlphaHi hist[k₀] :=
                (OrderDual.toDual_le_toDual (α := UpperBound ℚ)).mp hub
              have hb_bad : boundsNonemptyQ ell b'.2 = false := by
                cases hc : boundsNonemptyQ ell b'.2
                · rfl
                · exfalso
                  have := boundsNonemptyQ_mono_right hub' ell hc
                  rw [this] at hfalse; cases hfalse
              have hpair_tw : alphaUDeque.Pairwise
                  (fun a b => (!boundsNonemptyQ ell b.2) = true → (!boundsNonemptyQ ell a.2) = true) :=
                hU_inc.imp fun {a _} hab h => by
                  simp only [Bool.not_eq_true'] at h ⊢
                  cases hc : boundsNonemptyQ ell a.2
                  · rfl
                  · have := boundsNonemptyQ_mono_right hab.le ell hc
                    rw [this] at h; cases h
              have hb_conf : b' ∈ conflictU := by
                dsimp only [conflictU]
                rw [takeWhile_eq_filter _ _ hpair_tw, List.mem_filter]
                exact ⟨hb_mem', by simp [hb_bad]⟩
              have hc_mono : conflictU.Pairwise (fun a b => a.1 ≤ b.1) := by
                have hsub : conflictU.Sublist (alphasU jCut hist) :=
                  (List.takeWhile_sublist _).trans
                    (hU ▸ idxWindowChain_sublist (β := (UpperBound ℚ)ᵒᵈ) _)
                exact (alphasU_mono jCut hist).sublist hsub
              have hb_le_last : b'.1 ≤ (conflictU.getLast?.map Prod.fst).getD 0 := by
                cases hgl : conflictU.getLast? with
                | none => rw [List.getLast?_eq_none_iff.mp hgl] at hb_conf; cases hb_conf
                | some q =>
                  simp only [Option.map_some, Option.getD_some]
                  obtain ⟨pref, hpref⟩ := List.getLast?_eq_some_iff.mp hgl
                  rw [hpref] at hb_conf hc_mono
                  rcases List.mem_append.mp hb_conf with hb_p | hb_q
                  · exact (List.pairwise_append.mp hc_mono).2.2 b' hb_p q List.mem_cons_self
                  · rw [List.mem_singleton.mp hb_q]
              have : k₀ ≤ j := hk0b.trans (hb_le_last.trans (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hj_ge)
              omega
  · have hfa : alphaValid e = false := by cases hc : alphaValid e <;> simp_all
    simp only [jCut', hfa, Bool.false_eq_true, ↓reduceIte]
    refine ⟨le_rfl, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
    · constructor
      · intro hsuf
        have hbad := hsuf.1 hist.length (by simp) hj_lt
        simp [List.getElem_append_right le_rfl, hfa] at hbad
      · intro hge
        omega
    · constructor
      · intro _; exact le_rfl
      · intro _
        refine ⟨fun k hk hjk => by simp at hk; omega, fun k₀ k₁ hk₀ hk₁ hjk₀ _ => ?_⟩
        simp at hk₁; omega

/-! ### `TwoSidedSharedSinceState` & Correctness -/

structure TwoSidedAnchor where
  idx : Nat
  ts : ℚ
  lo : LowerBound ℚ
  hi : UpperBound ℚ
  deriving DecidableEq, Repr

structure TwoSidedSharedSinceState where
  nextIdx : Nat
  jCut : Nat
  alphaLDeque : List (Nat × LowerBound ℚ)
  alphaUDeque : List (Nat × UpperBound ℚ)
  pending : List TwoSidedAnchor
  mature : List TwoSidedAnchor
  deriving DecidableEq, Repr

namespace TwoSidedSharedSince

def empty : TwoSidedSharedSinceState := ⟨0, 0, [], [], [], []⟩

def backDrop {α : Type} (p : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile p).reverse

def pushAlphaL (xs : List (Nat × LowerBound ℚ)) (p : Nat × LowerBound ℚ) :
    List (Nat × LowerBound ℚ) :=
  backDrop (fun b => decide (b.2 ≤ p.2)) xs ++ [p]

def pushAlphaU (xs : List (Nat × UpperBound ℚ)) (p : Nat × UpperBound ℚ) :
    List (Nat × UpperBound ℚ) :=
  backDrop (fun b => decide (p.2 ≤ b.2)) xs ++ [p]

/-- 5-step transition executing Step 1 (`α_i` conflict & boundary elimination) strictly
    before Step 2 (`β_i` injection), followed by delayed `pending -> mature` activation,
    upper-bound expiry, and O(1) `!mature.isEmpty` verdict. -/
def update (I : RV.Interval) (st : TwoSidedSharedSinceState) (e : SharedSinceInput) :
    TwoSidedSharedSinceState :=
  let ell := effectiveAlphaLo e
  let u := effectiveAlphaHi e
  -- Step 1: persistence α_i conflict & boundary elimination (strictly before Step 2)
  let (jCut1, alphaL1, alphaU1, pending1, mature1) :=
    if !alphaValid e then
      (st.nextIdx, [], [], [], [])
    else
      let conflictL := st.alphaLDeque.takeWhile (fun p => !boundsNonemptyQ p.2 u)
      let conflictU := st.alphaUDeque.takeWhile (fun p => !boundsNonemptyQ ell p.2)
      let jCut1 := max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                                     ((conflictU.getLast?.map Prod.fst).getD 0))
      let remL := st.alphaLDeque.filter (fun p => decide (jCut1 < p.1))
      let remU := st.alphaUDeque.filter (fun p => decide (jCut1 < p.1))
      let alphaL1 := if jCut1 < st.nextIdx then pushAlphaL remL (st.nextIdx, ell) else []
      let alphaU1 := if jCut1 < st.nextIdx then pushAlphaU remU (st.nextIdx, u) else []
      let keepAnchor := fun a : TwoSidedAnchor =>
        decide (jCut1 ≤ a.idx) && boundsNonemptyQ ell a.hi && boundsNonemptyQ a.lo u
      (jCut1, alphaL1, alphaU1, st.pending.filter keepAnchor, st.mature.filter keepAnchor)
  -- Step 2: anchor β_i injection (cannot be killed by α_i even on tied timestamps)
  let pending2 :=
    if betaValid e then
      pending1 ++ [⟨st.nextIdx, e.ts, effectiveBetaLo e, effectiveBetaHi e⟩]
    else pending1
  -- Step 3: delayed activation `pending -> mature`
  let activated := pending2.takeWhile (fun a => lowerOkQ I (e.ts - a.ts))
  let pending3 := pending2.dropWhile (fun a => lowerOkQ I (e.ts - a.ts))
  let mature3 := mature1 ++ activated
  -- Step 4: upper-bound expiry
  let pending4 := pending3.dropWhile (fun a => !upperOkQ I (e.ts - a.ts))
  let mature4 := mature3.dropWhile (fun a => !upperOkQ I (e.ts - a.ts))
  ⟨st.nextIdx + 1, jCut1, alphaL1, alphaU1, pending4, mature4⟩

def decideState (st : TwoSidedSharedSinceState) : Bool :=
  !st.mature.isEmpty

def step (I : RV.Interval) (st : TwoSidedSharedSinceState) (e : SharedSinceInput) :
    Bool × TwoSidedSharedSinceState :=
  let next := update I st e
  (decideState next, next)

def anchorAt? (jCut : Nat) (hist : List SharedSinceInput) (j : Nat) : Option TwoSidedAnchor :=
  match hist[j]? with
  | none => none
  | some ej =>
      let suffix := hist.drop (j + 1)
      if jCut ≤ j && betaValid ej &&
          suffix.all (fun ek =>
            alphaValid ek &&
            boundsNonemptyQ (effectiveAlphaLo ek) (effectiveBetaHi ej) &&
            boundsNonemptyQ (effectiveBetaLo ej) (effectiveAlphaHi ek))
      then some ⟨j, ej.ts, effectiveBetaLo ej, effectiveBetaHi ej⟩
      else none

def allLiveAnchors (jCut : Nat) (hist : List SharedSinceInput) : List TwoSidedAnchor :=
  (List.range hist.length).filterMap (anchorAt? jCut hist)

def Invariant (I : RV.Interval) (hist : List SharedSinceInput)
    (st : TwoSidedSharedSinceState) : Prop :=
  let latest := (hist.getLast?.map SharedSinceInput.ts).getD 0
  let live := allLiveAnchors st.jCut hist
  st.nextIdx = hist.length ∧
  st.jCut ≤ hist.length ∧
  (∀ j < hist.length, alphaSuffixConsistent hist j ↔ st.jCut ≤ j) ∧
  st.alphaLDeque = idxWindowChain (alphasL st.jCut hist) ∧
  st.alphaUDeque = idxWindowChain (β := (UpperBound ℚ)ᵒᵈ) (alphasU st.jCut hist) ∧
  st.pending = live.filter (fun a => upperOkQ I (latest - a.ts) && !lowerOkQ I (latest - a.ts)) ∧
  st.mature = live.filter (fun a => upperOkQ I (latest - a.ts) && lowerOkQ I (latest - a.ts))

@[simp] theorem empty_inv (I : RV.Interval) : Invariant I [] empty := by
  simp [Invariant, empty, allLiveAnchors, alphasL, alphasU]
  exact ⟨rfl, rfl⟩

private theorem anchorAt?_snoc_clean (jCut1 jCut : Nat) (hj : jCut ≤ jCut1)
    (hist : List SharedSinceInput) (hj_le : jCut1 ≤ hist.length) (e : SharedSinceInput) :
    allLiveAnchors jCut1 (hist ++ [e]) =
      (if alphaValid e then
        (allLiveAnchors jCut hist).filter (fun a =>
          decide (jCut1 ≤ a.idx) &&
          boundsNonemptyQ (effectiveAlphaLo e) a.hi &&
          boundsNonemptyQ a.lo (effectiveAlphaHi e))
       else []) ++
      (if betaValid e then [⟨hist.length, e.ts, effectiveBetaLo e, effectiveBetaHi e⟩] else []) := by
  unfold allLiveAnchors
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  congr 1
  · suffices ∀ (ks : List Nat), (∀ k ∈ ks, k < hist.length) →
        ks.filterMap (anchorAt? jCut1 (hist ++ [e])) =
        if alphaValid e then
          (ks.filterMap (anchorAt? jCut hist)).filter (fun a =>
            decide (jCut1 ≤ a.idx) &&
            boundsNonemptyQ (effectiveAlphaLo e) a.hi &&
            boundsNonemptyQ a.lo (effectiveAlphaHi e))
        else [] from
      this (List.range hist.length) (fun k hk => List.mem_range.mp hk)
    intro ks hks
    induction ks with
    | nil => split <;> rfl
    | cons k ks ih =>
      have hk : k < hist.length := hks k List.mem_cons_self
      have ih' := ih (fun m hm => hks m (List.mem_cons_of_mem _ hm))
      have hget1 : (hist ++ [e])[k]? = some hist[k] := by
        rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      have hget2 : hist[k]? = some hist[k] := List.getElem?_eq_getElem hk
      have hdrop : (hist ++ [e]).drop (k + 1) = hist.drop (k + 1) ++ [e] :=
        List.drop_append_of_le_length (by omega)
      simp only [List.filterMap_cons, anchorAt?, hget1, hget2, hdrop, List.all_append,
        List.all_cons, List.all_nil, Bool.and_true]
      cases ha : alphaValid e
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false, ih']
      · simp only [↓reduceIte, Bool.true_and]
        simp only [ha, ↓reduceIte] at ih'
        by_cases h1 : jCut1 ≤ k
        · have h2 : jCut ≤ k := Nat.le_trans hj h1
          have hd1 : decide (jCut1 ≤ k) = true := decide_eq_true h1
          have hd2 : decide (jCut ≤ k) = true := decide_eq_true h2
          simp only [hd1, hd2, Bool.true_and]
          cases hb : betaValid hist[k]
          · simp [ih']
          · cases hsuf : (hist.drop (k + 1)).all (fun ek =>
                alphaValid ek &&
                boundsNonemptyQ (effectiveAlphaLo ek) (effectiveBetaHi hist[k]) &&
                boundsNonemptyQ (effectiveBetaLo hist[k]) (effectiveAlphaHi ek))
            · simp [ih']
            · cases hc1 : boundsNonemptyQ (effectiveAlphaLo e) (effectiveBetaHi hist[k])
              · simp [ih']; rw [List.filter_cons]; simp [hd1, hc1]
              · cases hc2 : boundsNonemptyQ (effectiveBetaLo hist[k]) (effectiveAlphaHi e)
                · simp [ih']; rw [List.filter_cons]; simp [hd1, hc1, hc2]
                · simp [ih']; rw [List.filter_cons]; simp [hd1, hc1, hc2]
        · have hd1 : decide (jCut1 ≤ k) = false := decide_eq_false h1
          by_cases h2 : jCut ≤ k
          · have hd2 : decide (jCut ≤ k) = true := decide_eq_true h2
            simp only [hd1, hd2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            cases (betaValid hist[k] &&
                (hist.drop (k + 1)).all (fun ek =>
                  alphaValid ek &&
                  boundsNonemptyQ (effectiveAlphaLo ek) (effectiveBetaHi hist[k]) &&
                  boundsNonemptyQ (effectiveBetaLo hist[k]) (effectiveAlphaHi ek)))
            · simp [ih']
            · simp [hd1, ih']
          · have hd2 : decide (jCut ≤ k) = false := decide_eq_false h2
            simp [hd1, hd2, ih']
  · simp only [List.filterMap_cons, List.filterMap_nil, anchorAt?]
    have hget : (hist ++ [e])[hist.length]? = some e := by simp
    have hdrop : (hist ++ [e]).drop (hist.length + 1) = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hget, hdrop]
    cases hb : betaValid e <;> simp [hj_le, hb]

private theorem allLiveAnchors_mono (jCut : Nat) (hist : List SharedSinceInput)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) :
    (allLiveAnchors jCut hist).Pairwise (fun a b => a.ts ≤ b.ts) := by
  unfold allLiveAnchors
  apply List.Pairwise.filterMap _ _ (List.pairwise_lt_range (n := hist.length))
  intro i j hij a ha b hb
  cases hgi : hist[i]? with
  | none => simp [anchorAt?, hgi] at ha
  | some ei =>
    cases hgj : hist[j]? with
    | none => simp [anchorAt?, hgj] at hb
    | some ej =>
      have hi : i < hist.length := by
        by_contra h
        rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt h)] at hgi
        cases hgi
      have hj : j < hist.length := by
        by_contra h
        rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt h)] at hgj
        cases hgj
      have hei : ei = hist[i] := by
        rw [List.getElem?_eq_getElem hi] at hgi
        exact Option.some.inj hgi.symm
      have hej : ej = hist[j] := by
        rw [List.getElem?_eq_getElem hj] at hgj
        exact Option.some.inj hgj.symm
      simp only [anchorAt?, hgi, hgj] at ha hb
      by_cases hci : (jCut ≤ i && betaValid ei &&
          (hist.drop (i + 1)).all (fun ek =>
            alphaValid ek &&
            boundsNonemptyQ (effectiveAlphaLo ek) (effectiveBetaHi ei) &&
            boundsNonemptyQ (effectiveBetaLo ei) (effectiveAlphaHi ek))) = true
      · by_cases hcj : (jCut ≤ j && betaValid ej &&
            (hist.drop (j + 1)).all (fun ek =>
              alphaValid ek &&
              boundsNonemptyQ (effectiveAlphaLo ek) (effectiveBetaHi ej) &&
              boundsNonemptyQ (effectiveBetaLo ej) (effectiveAlphaHi ek))) = true
        · simp only [hci, hcj, ↓reduceIte, Option.some.injEq] at ha hb
          rw [← ha, ← hb, hei, hej]
          exact List.pairwise_iff_getElem.mp hm i j hi hj hij
        · simp [hcj] at hb
      · simp [hci] at ha

private theorem allLiveAnchors_mem_iff (jCut : Nat) (hist : List SharedSinceInput)
    (a : TwoSidedAnchor) :
    a ∈ allLiveAnchors jCut hist ↔
      ∃ (j : Nat) (hj : j < hist.length),
        jCut ≤ j ∧
        a = ⟨j, hist[j].ts, effectiveBetaLo hist[j], effectiveBetaHi hist[j]⟩ ∧
        betaValid hist[j] = true ∧
        ∀ (k : Nat) (hk : k < hist.length), j < k →
          alphaValid hist[k] = true ∧
          boundsNonemptyQ (effectiveAlphaLo hist[k]) (effectiveBetaHi hist[j]) = true ∧
          boundsNonemptyQ (effectiveBetaLo hist[j]) (effectiveAlphaHi hist[k]) = true := by
  unfold allLiveAnchors
  simp only [List.mem_filterMap, List.mem_range, anchorAt?]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [List.getElem?_eq_getElem hj] at h
    by_cases hcond : (jCut ≤ j && betaValid hist[j] &&
        (hist.drop (j + 1)).all (fun ek =>
          alphaValid ek &&
          boundsNonemptyQ (effectiveAlphaLo ek) (effectiveBetaHi hist[j]) &&
          boundsNonemptyQ (effectiveBetaLo hist[j]) (effectiveAlphaHi ek))) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨j, hj, hcond.1.1, h.symm, hcond.1.2, ?_⟩
      have hall := (drop_mem_iff_idx hist j _).mp (List.all_eq_true.mp hcond.2)
      intro k hk hjk
      have hk_cond := hall k hk hjk
      simp only [Bool.and_eq_true] at hk_cond
      exact ⟨hk_cond.1.1, hk_cond.1.2, hk_cond.2⟩
    · simp [hcond] at h
  · rintro ⟨j, hj, hjc, rfl, hbv, hα⟩
    refine ⟨j, hj, ?_⟩
    rw [List.getElem?_eq_getElem hj]
    have hall : (hist.drop (j + 1)).all (fun ek =>
        alphaValid ek &&
        boundsNonemptyQ (effectiveAlphaLo ek) (effectiveBetaHi hist[j]) &&
        boundsNonemptyQ (effectiveBetaLo hist[j]) (effectiveAlphaHi ek)) = true := by
      apply List.all_eq_true.mpr
      exact (drop_mem_iff_idx hist j _).mpr fun k hk hjk => by
        obtain ⟨h1, h2, h3⟩ := hα k hk hjk
        simp [h1, h2, h3]
    simp [hjc, hbv, hall]

private theorem pushAlpha_chain {β : Type} [LinearOrder β] (xs : List (Nat × β)) (p : Nat × β) :
    TwoSidedSharedSince.backDrop (fun b => decide (b.2 ≤ p.2)) (idxWindowChain xs) ++ [p] =
      idxWindowChain (xs ++ [p]) := by
  let ok := fun b : Nat × β => decide (p.2 < b.2)
  have he : (fun b : Nat × β => decide (b.2 ≤ p.2)) = (fun b => !ok b) := by
    funext b
    by_cases h : b.2 ≤ p.2 <;> simp [h, ok, lt_of_not_ge, not_lt_of_ge]
  have h := (idxWindowChain_decreasing xs).reverse
  have hpair : (idxWindowChain xs).reverse.Pairwise (fun a b => ok a = true → ok b = true) := by
    apply h.imp
    intro a b hab ha
    exact decide_eq_true (lt_trans (of_decide_eq_true ha) hab)
  rw [TwoSidedSharedSince.backDrop, he, dropWhile_not_eq_filter ok _ hpair,
    List.filter_reverse, List.reverse_reverse, idxWindowChain_append]

def idxUpperChain : List (Nat × UpperBound ℚ) → List (Nat × UpperBound ℚ) :=
  idxWindowChain (β := (UpperBound ℚ)ᵒᵈ)

private theorem idxWindowChain_append_dual (xs : List (Nat × UpperBound ℚ))
    (p : Nat × UpperBound ℚ) :
    idxUpperChain (xs ++ [p]) =
      (idxUpperChain xs).filter (fun q => decide (q.2 < p.2)) ++ [p] := by
  let xs' : List (Nat × (UpperBound ℚ)ᵒᵈ) := xs
  let p' : Nat × (UpperBound ℚ)ᵒᵈ := p
  have happ := idxWindowChain_append (β := (UpperBound ℚ)ᵒᵈ) xs' p'
  change idxUpperChain (xs ++ [p]) =
    (idxUpperChain xs).filter
      (fun q => decide (OrderDual.toDual p.2 < OrderDual.toDual q.2)) ++ [p] at happ
  rw [happ]
  congr 1

private theorem pushAlphaU_chain (xs : List (Nat × UpperBound ℚ)) (p : Nat × UpperBound ℚ) :
    TwoSidedSharedSince.backDrop (fun b => decide (p.2 ≤ b.2))
        (idxUpperChain xs) ++ [p] =
      idxUpperChain (xs ++ [p]) := by
  let ok := fun b : Nat × UpperBound ℚ => decide (b.2 < p.2)
  have he : (fun b : Nat × UpperBound ℚ => decide (p.2 ≤ b.2)) = (fun b => !ok b) := by
    funext b
    by_cases h : p.2 ≤ b.2 <;> simp [h, ok, lt_of_not_ge, not_lt_of_ge]
  let xs' : List (Nat × (UpperBound ℚ)ᵒᵈ) := xs
  have hdec := idxWindowChain_decreasing (β := (UpperBound ℚ)ᵒᵈ) xs'
  change (idxUpperChain xs).Pairwise
    (fun a b => OrderDual.toDual b.2 < OrderDual.toDual a.2) at hdec
  have h : (idxUpperChain xs).Pairwise (fun a b => a.2 < b.2) :=
    hdec.imp fun hab => (OrderDual.toDual_lt_toDual (α := UpperBound ℚ)).mp hab
  have hpair : (idxUpperChain xs).reverse.Pairwise
      (fun a b => ok a = true → ok b = true) := by
    apply h.reverse.imp
    intro a b hab ha
    exact decide_eq_true (lt_trans hab (of_decide_eq_true ha))
  unfold TwoSidedSharedSince.backDrop
  rw [he, dropWhile_not_eq_filter ok _ hpair, List.filter_reverse, List.reverse_reverse,
    idxWindowChain_append_dual]

private theorem partition_mature_activated (I : RV.Interval) (prev now : ℚ) (hnow : prev ≤ now)
    (L₁ : List TwoSidedAnchor) (hm : L₁.Pairwise (fun a b => a.ts ≤ b.ts)) :
    L₁.filter (fun a => upperOkQ I (prev - a.ts) && lowerOkQ I (prev - a.ts)) ++
      L₁.filter (fun a => upperOkQ I (prev - a.ts) && !lowerOkQ I (prev - a.ts) &&
        lowerOkQ I (now - a.ts)) =
    L₁.filter (fun a => upperOkQ I (prev - a.ts) && lowerOkQ I (now - a.ts)) := by
  let actPrev := fun a : TwoSidedAnchor => upperOkQ I (prev - a.ts)
  let matPrev := fun a : TwoSidedAnchor => lowerOkQ I (prev - a.ts)
  let matNow := fun a : TwoSidedAnchor => lowerOkQ I (now - a.ts)
  have hmat_imp : ∀ a, matPrev a = true → matNow a = true := fun a ha =>
    lower_at_mono I (sub_le_sub_right hnow a.ts) ha
  have hpair_mat : L₁.Pairwise (fun a b => matPrev b = true → matPrev a = true) :=
    hm.imp fun hab hb => lower_at_mono I (sub_le_sub_left hab prev) hb
  let mPart := L₁.takeWhile matPrev
  let pPart := L₁.dropWhile matPrev
  have hsplit : mPart ++ pPart = L₁ := List.takeWhile_append_dropWhile
  have hmPart_eq : mPart = L₁.filter matPrev := takeWhile_eq_filter matPrev L₁ hpair_mat
  have hpPart_eq : pPart = L₁.filter (fun a => !matPrev a) :=
    dropWhile_eq_filter_not matPrev L₁ hpair_mat
  have hL : L₁.filter (fun a => actPrev a && matPrev a) =
      mPart.filter (fun a => actPrev a && matNow a) := by
    rw [hmPart_eq, List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases ha : matPrev a = true
    · simp [ha, hmat_imp a ha]
    · have haf : matPrev a = false := by cases h : matPrev a <;> simp_all
      simp [haf]
  have hR : L₁.filter (fun a => actPrev a && !matPrev a && matNow a) =
      pPart.filter (fun a => actPrev a && matNow a) := by
    rw [hpPart_eq, List.filter_filter]
    apply List.filter_congr
    intro a _
    simp [Bool.and_assoc, Bool.and_comm]
  rw [hL, hR, ← List.filter_append, hsplit]

theorem twoSidedSharedSince_inv_preserved (I : RV.Interval) (hist : List SharedSinceInput)
    (st : TwoSidedSharedSinceState) (e : SharedSinceInput)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (ht : ∀ x ∈ hist, x.ts ≤ e.ts)
    (h : Invariant I hist st) :
    Invariant I (hist ++ [e]) (step I st e).2 := by
  by_cases hemp_hist : hist = []
  · subst hemp_hist
    obtain ⟨hidx, hjCut_le, _, hL, hU, hpend, hmat⟩ := h
    have hj0 : st.jCut = 0 := Nat.eq_zero_of_le_zero hjCut_le
    have hL0 : st.alphaLDeque = [] := by
      have haL : alphasL st.jCut [] = [] := by simp [alphasL]
      rw [hL, haL]; rfl
    have hU0 : st.alphaUDeque = [] := by
      have haU : alphasU st.jCut [] = [] := by simp [alphasU]
      rw [hU, haU]; rfl
    have hp0 : st.pending = [] := by simpa [allLiveAnchors] using hpend
    have hm0 : st.mature = [] := by simpa [allLiveAnchors] using hmat
    change Invariant I [e] (update I st e)
    unfold Invariant update
    simp only [hidx, hj0, hL0, hU0, hp0, hm0, List.length_nil, List.length_singleton,
      List.takeWhile_nil, List.getLast?_nil, Option.map_none, Option.getD_none,
      List.filter_nil, List.getLast?_singleton, Option.map_some,
      Option.getD_some, max_self, Nat.lt_irrefl, ↓reduceIte]
    have htup : (if (!alphaValid e) = true then ((0 : Nat), ([] : List (Nat × LowerBound ℚ)),
        ([] : List (Nat × UpperBound ℚ)), ([] : List TwoSidedAnchor), ([] : List TwoSidedAnchor))
        else (0, [], [], [], [])) = (0, [], [], [], []) := by
      split <;> rfl
    rw [htup]
    dsimp only
    have h_suf : ∀ j < 1, alphaSuffixConsistent [e] j ↔ 0 ≤ j := by
      intro j hj
      have hjz : j = 0 := Nat.lt_one_iff.mp hj
      subst hjz
      simp only [Nat.le_refl, iff_true]
      refine ⟨fun k hk hjk => by simp at hk; omega, fun k₀ k₁ hk₀ hk₁ hjk₀ _ => ?_⟩
      simp at hk₁; omega
    have h_aL : ([] : List (Nat × LowerBound ℚ)) = idxWindowChain (alphasL 0 [e]) := by
      have ha : alphasL 0 [e] = [] := by simp [alphasL]
      rw [ha]; rfl
    have h_aU : ([] : List (Nat × UpperBound ℚ)) =
        idxWindowChain (β := (UpperBound ℚ)ᵒᵈ) (alphasU 0 [e]) := by
      have ha : alphasU 0 [e] = [] := by simp [alphasU]
      rw [ha]; rfl
    have h_live : allLiveAnchors 0 [e] =
        if betaValid e then [⟨0, e.ts, effectiveBetaLo e, effectiveBetaHi e⟩] else [] := by
      cases hb : betaValid e <;> simp [allLiveAnchors, anchorAt?, hb]
    refine ⟨trivial, Nat.zero_le _, h_suf, h_aL, h_aU, ?_, ?_⟩
    · rw [h_live]
      cases hb : betaValid e
      · simp
      · simp only [↓reduceIte]
        cases hlo : lowerOkQ I 0 <;> cases hup : upperOkQ I 0 <;>
          simp [hlo, hup, List.dropWhile]
    · rw [h_live]
      cases hb : betaValid e
      · simp
      · simp only [↓reduceIte]
        cases hlo : lowerOkQ I 0 <;> cases hup : upperOkQ I 0 <;>
          simp [hlo, hup, List.takeWhile, List.dropWhile]
  · obtain ⟨hidx, hjCut_le, hjCut, hL, hU, hpend, hmat⟩ := h
    let ell := effectiveAlphaLo e
    let u := effectiveAlphaHi e
    let conflictL := st.alphaLDeque.takeWhile (fun p => !boundsNonemptyQ p.2 u)
    let conflictU := st.alphaUDeque.takeWhile (fun p => !boundsNonemptyQ ell p.2)
    let jCut1 :=
      if alphaValid e then
        max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                         ((conflictU.getLast?.map Prod.fst).getD 0))
      else hist.length
    have hcut := twoSided_suffix_cut_lemma hist st.jCut st.alphaLDeque st.alphaUDeque e
      hjCut_le hjCut hL hU
    dsimp only at hcut
    have hjCut1_le : jCut1 ≤ hist.length := hcut.1
    have hjCut_le_1 : st.jCut ≤ jCut1 := by
      by_cases ha : alphaValid e = true
      · simp only [jCut1, ha, ↓reduceIte]; exact le_max_left _ _
      · have hfa : alphaValid e = false := by cases hc : alphaValid e <;> simp_all
        simp only [jCut1, hfa, Bool.false_eq_true, ↓reduceIte]; exact hjCut_le
    have hlatest : (hist.getLast?.map SharedSinceInput.ts).getD 0 ≤ e.ts := by
      cases hh : hist.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hh) hemp_hist
      | some x => simpa [hh] using ht x (List.mem_of_getLast? hh)
    have hm_next : (hist ++ [e]).Pairwise (fun a b => a.ts ≤ b.ts) := List.pairwise_append.2
      ⟨hm, by simp, fun a ha x hx => (List.mem_singleton.mp hx).symm ▸ ht a ha⟩
    let prev := (hist.getLast?.map SharedSinceInput.ts).getD 0
    let L0 := allLiveAnchors st.jCut hist
    have hL0_mono : L0.Pairwise (fun a b => a.ts ≤ b.ts) := allLiveAnchors_mono st.jCut hist hm
    let keepAnchor := fun a : TwoSidedAnchor =>
      decide (jCut1 ≤ a.idx) && boundsNonemptyQ ell a.hi && boundsNonemptyQ a.lo u
    let L1 := if alphaValid e then L0.filter keepAnchor else []
    have hL1_mono : L1.Pairwise (fun a b => a.ts ≤ b.ts) := by
      cases ha : alphaValid e
      · simp [L1, ha]
      · simp only [L1, ha, ↓reduceIte]; exact hL0_mono.filter _
    let newOpt : List TwoSidedAnchor :=
      if betaValid e then [⟨hist.length, e.ts, effectiveBetaLo e, effectiveBetaHi e⟩] else []
    have hlive_eq : allLiveAnchors jCut1 (hist ++ [e]) = L1 ++ newOpt :=
      anchorAt?_snoc_clean jCut1 st.jCut hjCut_le_1 hist hjCut1_le e
    have hL1_le_e : ∀ a ∈ L1, a.ts ≤ e.ts := by
      intro a ha
      have ha0 : a ∈ L0 := by
        cases hfa : alphaValid e
        · simp [L1, hfa] at ha
        · simp only [L1, hfa, ↓reduceIte, List.mem_filter] at ha
          exact ha.1
      obtain ⟨j, hj, _, rfl, _⟩ := (allLiveAnchors_mem_iff st.jCut hist a).mp ha0
      exact ht hist[j] (List.getElem_mem hj)
    have hL1_new_mono : (L1 ++ newOpt).Pairwise (fun a b => a.ts ≤ b.ts) := by
      cases hb : betaValid e
      · simpa [newOpt, hb] using hL1_mono
      · simp only [newOpt, hb, ↓reduceIte, List.pairwise_append]
        refine ⟨hL1_mono, by simp, fun a ha x hx => ?_⟩
        rw [List.mem_singleton.mp hx]
        exact hL1_le_e a ha
    change Invariant I (hist ++ [e]) (update I st e)
    unfold update
    have halphaL_next : (if !alphaValid e then ([] : List (Nat × LowerBound ℚ)) else
        if jCut1 < st.nextIdx then pushAlphaL (st.alphaLDeque.filter (fun p => decide (jCut1 < p.1)))
          (st.nextIdx, ell) else []) =
        idxWindowChain (alphasL jCut1 (hist ++ [e])) := by
      rw [alphasL_snoc_clean jCut1 st.jCut hjCut_le_1 hist e]
      cases ha : alphaValid e
      · have hemp : (alphasL st.jCut hist).filter (fun p => decide (jCut1 < p.1)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro p hp hgt
          obtain ⟨k, hk, _, rfl⟩ := (alphasL_mem_iff st.jCut hist p).mp hp
          have hj1 : jCut1 = hist.length := by simp [jCut1, ha]
          simp only [hj1, decide_eq_true_eq] at hgt
          omega
        have hfalse : ¬ (jCut1 < hist.length) := by simp [jCut1, ha]
        simp [hemp, hfalse]
        rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx]
        have hfilt_L : st.alphaLDeque.filter (fun p => decide (jCut1 < p.1)) =
            idxWindowChain ((alphasL st.jCut hist).filter (fun p => decide (jCut1 < p.1))) := by
          rw [hL]
          have h1 : (fun p : Nat × LowerBound ℚ => decide (jCut1 < p.1)) =
              (fun p => decide (jCut1 + 1 ≤ p.1)) := by
            funext p; exact decide_eq_decide.mpr Nat.lt_iff_add_one_le
          rw [h1]
          exact idxWindowChain_filter_idx (jCut1 + 1) _ (alphasL_mono st.jCut hist)
        split
        · rename_i hlt
          unfold pushAlphaL
          rw [hfilt_L, pushAlpha_chain]
        · rename_i hnlt
          have hemp : (alphasL st.jCut hist).filter (fun p => decide (jCut1 < p.1)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro p hp hgt
            obtain ⟨k, hk, _, rfl⟩ := (alphasL_mem_iff st.jCut hist p).mp hp
            simp only [decide_eq_true_eq] at hgt
            omega
          simp [hemp]
          rfl
    have halphaU_next : (if !alphaValid e then ([] : List (Nat × UpperBound ℚ)) else
        if jCut1 < st.nextIdx then pushAlphaU (st.alphaUDeque.filter (fun p => decide (jCut1 < p.1)))
          (st.nextIdx, u) else []) =
        idxWindowChain (β := (UpperBound ℚ)ᵒᵈ) (alphasU jCut1 (hist ++ [e])) := by
      change _ = idxUpperChain (alphasU jCut1 (hist ++ [e]))
      rw [alphasU_snoc_clean jCut1 st.jCut hjCut_le_1 hist e]
      cases ha : alphaValid e
      · have hemp : (alphasU st.jCut hist).filter (fun p => decide (jCut1 < p.1)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro p hp hgt
          obtain ⟨k, hk, _, rfl⟩ := (alphasU_mem_iff st.jCut hist p).mp hp
          have hj1 : jCut1 = hist.length := by simp [jCut1, ha]
          simp only [hj1, decide_eq_true_eq] at hgt
          omega
        have hfalse : ¬ (jCut1 < hist.length) := by simp [jCut1, ha]
        simp [hemp, hfalse]
        rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx]
        have hfilt_U : st.alphaUDeque.filter (fun p => decide (jCut1 < p.1)) =
            idxWindowChain (β := (UpperBound ℚ)ᵒᵈ)
              ((alphasU st.jCut hist).filter (fun p => decide (jCut1 < p.1))) := by
          rw [hU]
          have h1 : (fun p : Nat × UpperBound ℚ => decide (jCut1 < p.1)) =
              (fun p => decide (jCut1 + 1 ≤ p.1)) := by
            funext p; exact decide_eq_decide.mpr Nat.lt_iff_add_one_le
          rw [h1]
          exact idxWindowChain_filter_idx (β := (UpperBound ℚ)ᵒᵈ) (jCut1 + 1) _
            (alphasU_mono st.jCut hist)
        split
        · rename_i hlt
          unfold pushAlphaU
          change TwoSidedSharedSince.backDrop _ (st.alphaUDeque.filter _) ++ _ = idxUpperChain _
          change st.alphaUDeque.filter _ = idxUpperChain _ at hfilt_U
          rw [hfilt_U]
          exact pushAlphaU_chain _ (hist.length, u)
        · rename_i hnlt
          have hemp : (alphasU st.jCut hist).filter (fun p => decide (jCut1 < p.1)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro p hp hgt
            obtain ⟨k, hk, _, rfl⟩ := (alphasU_mem_iff st.jCut hist p).mp hp
            simp only [decide_eq_true_eq] at hgt
            omega
          simp [hemp]
          rfl
    -- Pending & mature correctness
    let actPrev := fun a : TwoSidedAnchor => upperOkQ I (prev - a.ts)
    let matPrev := fun a : TwoSidedAnchor => lowerOkQ I (prev - a.ts)
    let actNow := fun a : TwoSidedAnchor => upperOkQ I (e.ts - a.ts)
    let matNow := fun a : TwoSidedAnchor => lowerOkQ I (e.ts - a.ts)
    have hanti : ∀ a, actNow a = true → actPrev a = true := fun a ha =>
      upper_at_anti I (sub_le_sub_right hlatest a.ts) ha
    have hmat_imp : ∀ a, matPrev a = true → matNow a = true := fun a ha =>
      lower_at_mono I (sub_le_sub_right hlatest a.ts) ha
    let pending1 := if !alphaValid e then [] else st.pending.filter keepAnchor
    let mature1 := if !alphaValid e then [] else st.mature.filter keepAnchor
    have hp1_eq : pending1 = L1.filter (fun a => actPrev a && !matPrev a) := by
      cases ha : alphaValid e
      · simp [pending1, L1, ha]
      · simp only [pending1, L1, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpend]
        rw [List.filter_filter, List.filter_filter]
        apply List.filter_congr
        intro a _
        exact Bool.and_comm _ _
    have hm1_eq : mature1 = L1.filter (fun a => actPrev a && matPrev a) := by
      cases ha : alphaValid e
      · simp [mature1, L1, ha]
      · simp only [mature1, L1, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmat]
        rw [List.filter_filter, List.filter_filter]
        apply List.filter_congr
        intro a _
        exact Bool.and_comm _ _
    let pending2 := if betaValid e then
        pending1 ++ [⟨st.nextIdx, e.ts, effectiveBetaLo e, effectiveBetaHi e⟩]
      else pending1
    have hp2_eq : pending2 = L1.filter (fun a => actPrev a && !matPrev a) ++ newOpt := by
      cases hb : betaValid e <;> simp [pending2, newOpt, hp1_eq, hb, hidx]
    have hp2_mono : pending2.Pairwise (fun a b => a.ts ≤ b.ts) := by
      rw [hp2_eq]
      have hsub1 : (L1.filter (fun a => actPrev a && !matPrev a)).Sublist L1 := List.filter_sublist
      exact hL1_new_mono.sublist (hsub1.append (List.Sublist.refl _))
    have hp2_mat_pw : pending2.Pairwise (fun a b => matNow b = true → matNow a = true) :=
      hp2_mono.imp fun hab hb => lower_at_mono I (sub_le_sub_left hab e.ts) hb
    have hact_eq : pending2.takeWhile matNow = pending2.filter matNow :=
      takeWhile_eq_filter matNow pending2 hp2_mat_pw
    have hp3_eq : pending2.dropWhile matNow = pending2.filter (fun a => !matNow a) :=
      dropWhile_eq_filter_not matNow pending2 hp2_mat_pw
    have hp3_mono : (pending2.dropWhile matNow).Pairwise (fun a b => a.ts ≤ b.ts) :=
      hp2_mono.sublist (List.dropWhile_sublist _)
    have hp4_eq : (pending2.dropWhile matNow).dropWhile (fun a => !actNow a) =
        (pending2.dropWhile matNow).filter actNow :=
      dropWhile_not_eq_filter actNow _
        (hp3_mono.imp fun hab ha => upper_at_anti I (sub_le_sub_left hab e.ts) ha)
    have hm3_eq : mature1 ++ pending2.takeWhile matNow =
        L1.filter (fun a => actPrev a && matNow a) ++ newOpt.filter matNow := by
      rw [hact_eq, hm1_eq, hp2_eq, List.filter_append, List.filter_filter, ← List.append_assoc]
      congr 1
      have hcomm : L1.filter (fun a => matNow a && (actPrev a && !matPrev a)) =
          L1.filter (fun a => actPrev a && !matPrev a && matNow a) := by
        apply List.filter_congr
        intro a _
        simp [Bool.and_comm]
      rw [hcomm]
      exact partition_mature_activated I prev e.ts hlatest L1 hL1_mono
    have hm3_mono : (mature1 ++ pending2.takeWhile matNow).Pairwise (fun a b => a.ts ≤ b.ts) := by
      rw [hm3_eq]
      have hsub1 : (L1.filter (fun a => actPrev a && matNow a)).Sublist L1 := List.filter_sublist
      have hsub2 : (newOpt.filter matNow).Sublist newOpt := List.filter_sublist
      exact hL1_new_mono.sublist (hsub1.append hsub2)
    have hm4_eq : (mature1 ++ pending2.takeWhile matNow).dropWhile (fun a => !actNow a) =
        (mature1 ++ pending2.takeWhile matNow).filter actNow :=
      dropWhile_not_eq_filter actNow _
        (hm3_mono.imp fun hab ha => upper_at_anti I (sub_le_sub_left hab e.ts) ha)
    have hp4_final : (pending2.dropWhile matNow).dropWhile (fun a => !actNow a) =
        (L1 ++ newOpt).filter (fun a => actNow a && !matNow a) := by
      rw [hp4_eq, hp3_eq, hp2_eq, List.filter_append, List.filter_append, List.filter_append,
        List.filter_filter, List.filter_filter, List.filter_filter]
      congr 1
      · apply List.filter_congr
        intro a _
        by_cases ha : actNow a = true
        · have hp := hanti a ha
          by_cases hm_n : matNow a = true
          · simp [ha, hp, hm_n]
          · have hmf : matNow a = false := by cases h : matNow a <;> simp_all
            have hpf : matPrev a = false := by
              cases hpv : matPrev a
              · rfl
              · exact (by have := hmat_imp a hpv; simp [hmf] at this)
            simp [ha, hp, hmf, hpf]
        · have haf : actNow a = false := by cases h : actNow a <;> simp_all
          simp [haf]
    have hm4_final : (mature1 ++ pending2.takeWhile matNow).dropWhile (fun a => !actNow a) =
        (L1 ++ newOpt).filter (fun a => actNow a && matNow a) := by
      rw [hm4_eq, hm3_eq, List.filter_append, List.filter_append, List.filter_filter,
        List.filter_filter]
      congr 1
      apply List.filter_congr
      intro a _
      by_cases ha : actNow a = true
      · simp [ha, hanti a ha]
      · have haf : actNow a = false := by cases h : actNow a <;> simp_all
        simp [haf]
    have htup1 :
        (if (!alphaValid e) = true then (st.nextIdx, ([] : List (Nat × LowerBound ℚ)),
            ([] : List (Nat × UpperBound ℚ)), ([] : List TwoSidedAnchor), ([] : List TwoSidedAnchor))
         else
           (max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                              ((conflictU.getLast?.map Prod.fst).getD 0)),
            if max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                                ((conflictU.getLast?.map Prod.fst).getD 0)) < st.nextIdx then
              pushAlphaL (st.alphaLDeque.filter (fun p =>
                decide (max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                                         ((conflictU.getLast?.map Prod.fst).getD 0)) < p.1)))
                (st.nextIdx, ell)
            else [],
            if max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                                ((conflictU.getLast?.map Prod.fst).getD 0)) < st.nextIdx then
              pushAlphaU (st.alphaUDeque.filter (fun p =>
                decide (max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                                         ((conflictU.getLast?.map Prod.fst).getD 0)) < p.1)))
                (st.nextIdx, u)
            else [],
            st.pending.filter (fun a =>
              decide (max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                                       ((conflictU.getLast?.map Prod.fst).getD 0)) ≤ a.idx) &&
              boundsNonemptyQ ell a.hi && boundsNonemptyQ a.lo u),
            st.mature.filter (fun a =>
              decide (max st.jCut (max ((conflictL.getLast?.map Prod.fst).getD 0)
                                       ((conflictU.getLast?.map Prod.fst).getD 0)) ≤ a.idx) &&
              boundsNonemptyQ ell a.hi && boundsNonemptyQ a.lo u))) =
        (jCut1,
         if !alphaValid e then [] else
           if jCut1 < st.nextIdx then pushAlphaL (st.alphaLDeque.filter (fun p => decide (jCut1 < p.1)))
             (st.nextIdx, ell) else [],
         if !alphaValid e then [] else
           if jCut1 < st.nextIdx then pushAlphaU (st.alphaUDeque.filter (fun p => decide (jCut1 < p.1)))
             (st.nextIdx, u) else [],
         pending1, mature1) := by
      cases ha : alphaValid e
      · simp [jCut1, pending1, mature1, ha, hidx]
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, jCut1, pending1, mature1,
          keepAnchor]
    dsimp only [ell, u, conflictL, conflictU] at htup1
    dsimp only
    rw [htup1]
    dsimp only
    refine ⟨by simp [hidx],
      (by simp only [List.length_append, List.length_singleton]; exact Nat.le_trans hjCut1_le (Nat.le_succ _)),
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.length_append, List.length_singleton] using hcut.2
    · exact halphaL_next
    · exact halphaU_next
    · simp only [List.getLast?_concat, Option.map_some, Option.getD_some, hlive_eq]
      exact hp4_final
    · simp only [List.getLast?_concat, Option.map_some, Option.getD_some, hlive_eq]
      exact hm4_final

theorem twoSidedSharedSince_step_correct (I : RV.Interval)
    (hist : List SharedSinceInput) (st : TwoSidedSharedSinceState) (e : SharedSinceInput)
    (hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (ht : ∀ x ∈ hist, x.ts ≤ e.ts)
    (h : Invariant I hist st) :
    (step I st e).1 = sharedSinceSpec I (hist ++ [e]) := by
  let es := hist ++ [e]
  have hinv := twoSidedSharedSince_inv_preserved I hist st e hm ht h
  obtain ⟨_, hjCut_le, hjCut, _, _, _, hmat⟩ := hinv
  have hlast : es.getLast? = some e := List.getLast?_concat
  rw [hlast] at hmat
  simp only [Option.map_some, Option.getD_some] at hmat
  rw [Bool.eq_iff_iff]
  change decideState (step I st e).2 = true ↔ sharedSinceSpec I es = true
  have hne_iff : decideState (step I st e).2 = true ↔ ∃ a ∈ (step I st e).2.mature, True := by
    rw [decideState]
    cases (step I st e).2.mature with
    | nil => simp
    | cons a as => simp
  rw [hne_iff, hmat]
  simp only [List.mem_filter, Bool.and_eq_true, and_true, allLiveAnchors_mem_iff]
  rw [sharedSinceSpec_iff_exists]
  constructor
  · rintro ⟨a, ⟨j, hj, hjc, rfl, hbv, hα⟩, hup, hlo⟩
    have hne : 0 < es.length := Nat.zero_lt_of_lt hj
    have hlt_last : es.length - 1 < es.length := Nat.sub_lt hne Nat.one_pos
    have hts_last : es[es.length - 1].ts = e.ts := by
      have heq : es.getLast? = some e := List.getLast?_concat
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt_last, Option.some.injEq] at heq
      rw [heq]
    have hcont : containsQ I (es[es.length - 1].ts - es[j].ts) = true := by
      rw [hts_last]
      exact Bool.and_eq_true_iff.mpr ⟨hlo, hup⟩
    have hsuf := (hjCut j hj).mpr hjc
    let alphas := (es.drop (j + 1)).map (fun x => (effectiveAlphaLo x, effectiveAlphaHi x))
    have halpha_pairwise :
        boundsNonemptyQ (effectiveBetaLo es[j]) (effectiveBetaHi es[j]) = true ∧
        (∀ p ∈ alphas, boundsNonemptyQ p.1 p.2 = true) ∧
        boundsNonemptyQ ((alphas.map Prod.fst).foldl maxLower .negInf)
          ((alphas.map Prod.snd).foldl minUpper .posInf) = true ∧
        (∀ p ∈ alphas, boundsNonemptyQ p.1 (effectiveBetaHi es[j]) = true) ∧
        (∀ p ∈ alphas, boundsNonemptyQ (effectiveBetaLo es[j]) p.2 = true) := by
      refine ⟨(Bool.and_eq_true_iff.mp hbv).2, ?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        have h1 : ∀ y ∈ es.drop (j + 1),
            boundsNonemptyQ (effectiveAlphaLo y) (effectiveAlphaHi y) = true :=
          (drop_mem_iff_idx es j (fun y =>
            boundsNonemptyQ (effectiveAlphaLo y) (effectiveAlphaHi y) = true)).mpr
            (fun k hk hjk => (Bool.and_eq_true_iff.mp (hα k hk hjk).1).2)
        exact h1 x hx
      · -- use boundsNonemptyQ_foldl_pairwise_iff / foldl_maxLower_mem on alphas
        cases hal : alphas with
        | nil => simp
        | cons a0 tl =>
          have hmem_L : (alphas.map Prod.fst).foldl maxLower .negInf ∈ alphas.map Prod.fst := by
            rw [hal, List.map_cons, List.foldl_cons, maxLower_left_id]
            rcases foldl_maxLower_mem a0.1 (tl.map Prod.fst) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h
          have hmem_U : (alphas.map Prod.snd).foldl minUpper .posInf ∈ alphas.map Prod.snd := by
            rw [hal, List.map_cons, List.foldl_cons, minUpper_left_id]
            rcases foldl_minUpper_mem a0.2 (tl.map Prod.snd) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h
          obtain ⟨x0, hx0, hL⟩ := List.mem_map.mp hmem_L
          obtain ⟨y0, hy0, hU⟩ := List.mem_map.mp hmem_U
          rw [hal] at hL hU
          rw [← hL, ← hU]
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx0
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hy0
          obtain ⟨m0, hm0, rfl⟩ := List.mem_iff_getElem.mp he0
          obtain ⟨m1, hm1, rfl⟩ := List.mem_iff_getElem.mp he1
          rw [List.getElem_drop, List.getElem_drop]
          have hk0 : j + 1 + m0 < es.length := by simp at hm0; omega
          have hk1 : j + 1 + m1 < es.length := by simp at hm1; omega
          rcases lt_trichotomy m0 m1 with hlt | heq | hgt
          · exact (hsuf.2 (j + 1 + m0) (j + 1 + m1) hk0 hk1 (by omega) (by omega)).1
          · subst heq
            exact (Bool.and_eq_true_iff.mp (hα _ (by omega) (by omega)).1).2
          · exact (hsuf.2 (j + 1 + m1) (j + 1 + m0) hk1 hk0 (by omega) (by omega)).2
      · intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact (drop_mem_iff_idx es j (fun y =>
          boundsNonemptyQ (effectiveAlphaLo y) (effectiveBetaHi es[j]) = true)).mpr
          (fun k hk hjk => (hα k hk hjk).2.1) x hx
      · intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact (drop_mem_iff_idx es j (fun y =>
          boundsNonemptyQ (effectiveBetaLo es[j]) (effectiveAlphaHi y) = true)).mpr
          (fun k hk hjk => (hα k hk hjk).2.2) x hx
    have hhelly := (twoSided_helly_decomposition (effectiveBetaLo es[j]) (effectiveBetaHi es[j])
      alphas).mpr halpha_pairwise
    have hmapL : alphas.map Prod.fst = (es.drop (j + 1)).map effectiveAlphaLo := by
      simp [alphas, List.map_map, Function.comp_def]
    have hmapU : alphas.map Prod.snd = (es.drop (j + 1)).map effectiveAlphaHi := by
      simp [alphas, List.map_map, Function.comp_def]
    rw [hmapL, hmapU, foldl_maxLower_cons, foldl_minUpper_cons, boundsNonemptyQ_foldl_iff] at hhelly
    obtain ⟨x, hL, hU⟩ := hhelly
    have hbg : es[j].betaGuard = true := (Bool.and_eq_true_iff.mp hbv).1
    refine ⟨j, hj, hne, hcont, x, ⟨hbg, hL _ List.mem_cons_self, hU _ List.mem_cons_self⟩, ?_⟩
    intro k hk hjk
    have hmem_drop : es[k] ∈ es.drop (j + 1) := by
      have hk' : k - (j + 1) < (es.drop (j + 1)).length := by simp; omega
      have heq : (es.drop (j + 1))[k - (j + 1)] = es[k] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk'
    exact ⟨(Bool.and_eq_true_iff.mp (hα k hk hjk).1).1,
      hL _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨es[k], hmem_drop, rfl⟩)),
      hU _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨es[k], hmem_drop, rfl⟩))⟩
  · rintro ⟨j, hj, hne, hcont, x, ⟨hbg, hbl, hbu⟩, hα⟩
    have hne_pos : 0 < es.length := Nat.zero_lt_of_lt hj
    have hlt_last : es.length - 1 < es.length := Nat.sub_lt hne_pos Nat.one_pos
    have hts_last : es[es.length - 1].ts = e.ts := by
      have heq : es.getLast? = some e := List.getLast?_concat
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt_last, Option.some.injEq] at heq
      rw [heq]
    have hlo_ok : lowerOkQ I (e.ts - es[j].ts) = true := by
      rw [← hts_last]; exact (Bool.and_eq_true_iff.mp hcont).1
    have hup_ok : upperOkQ I (e.ts - es[j].ts) = true := by
      rw [← hts_last]; exact (Bool.and_eq_true_iff.mp hcont).2
    have hα_valid : ∀ (k : Nat) (hk : k < es.length), j < k → alphaValid es[k] = true := by
      intro k hk hjk
      exact (alphaValid_iff_exists es[k]).mpr ⟨x, hα k hk hjk⟩
    have hpair_α : ∀ (k₀ k₁ : Nat) (hk₀ : k₀ < es.length) (hk₁ : k₁ < es.length),
        j < k₀ → k₀ < k₁ →
          boundsNonemptyQ (effectiveAlphaLo es[k₀]) (effectiveAlphaHi es[k₁]) = true ∧
          boundsNonemptyQ (effectiveAlphaLo es[k₁]) (effectiveAlphaHi es[k₀]) = true := by
      intro k₀ k₁ hk₀ hk₁ hjk₀ hk01
      constructor
      · exact (boundsNonemptyQ_iff_exists_real _ _).mpr
          ⟨x, (hα k₀ hk₀ hjk₀).2.1, (hα k₁ hk₁ (hjk₀.trans hk01)).2.2⟩
      · exact (boundsNonemptyQ_iff_exists_real _ _).mpr
          ⟨x, (hα k₁ hk₁ (hjk₀.trans hk01)).2.1, (hα k₀ hk₀ hjk₀).2.2⟩
    have hjc : (step I st e).2.jCut ≤ j := (hjCut j hj).mp ⟨hα_valid, hpair_α⟩
    have hbv : betaValid es[j] = true := (betaValid_iff_exists es[j]).mpr ⟨x, hbg, hbl, hbu⟩
    have hα_compat : ∀ (k : Nat) (hk : k < es.length), j < k →
        alphaValid es[k] = true ∧
        boundsNonemptyQ (effectiveAlphaLo es[k]) (effectiveBetaHi es[j]) = true ∧
        boundsNonemptyQ (effectiveBetaLo es[j]) (effectiveAlphaHi es[k]) = true := by
      intro k hk hjk
      refine ⟨hα_valid k hk hjk, ?_, ?_⟩
      · exact (boundsNonemptyQ_iff_exists_real _ _).mpr ⟨x, (hα k hk hjk).2.1, hbu⟩
      · exact (boundsNonemptyQ_iff_exists_real _ _).mpr ⟨x, hbl, (hα k hk hjk).2.2⟩
    exact ⟨⟨j, es[j].ts, effectiveBetaLo es[j], effectiveBetaHi es[j]⟩,
      ⟨j, hj, hjc, rfl, hbv, hα_compat⟩, hup_ok, hlo_ok⟩

end TwoSidedSharedSince

end CrvBlock4

