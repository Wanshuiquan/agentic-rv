module

public import CrvBase
public import CrvBlock2.SignSplit
public import CrvBlock6.SignedPseudoRem

@[expose] public section

namespace CRV

/-!
# Cohen–Hörmander 1D Real Sign Tables and Decision Procedure (`nraDecide1`)

Implements the pure univariate real-algebraic root/cell-table collapse underlying
Restricted Quantifier Collapse over `(ℝ, +, ·, <)` (Libkin, *Elements of Finite Model Theory*,
Ch. 13 §13.4, Proposition 13.6 & Lemma 13.20; compare `Extensions/RQC/Arithmetic/OrderedRoots.lean`):
rather than evaluating an unvalidated uniform formula menu over midpoints `(r_i + r_j)/2`,
`hormanderTable1D` constructs the exact ordered real cell cover `pts : List ℝ` and sign matrix,
preserving polynomial signs on open intervals (IVT + derivative monotonicity) and exact root signs
across shared, irrational, and multiple roots via signed pseudo-remainder (`SignedPseudoRem`).

Implements:
- `BoolNRA`: Boolean combinations of polynomial comparisons `List ℚ × CmpOp`,
- `OrderedCellCover` & `cellAt`: alternating open-interval and singleton-point partition of `ℝ`,
- `ValidSignTable` / `ValidSignTableR`: exact cell-sign table specification,
- Shared geometric core (`splitInsertTable`, `splitInsertTable_validR`) performing
  spurious-point compression and derivative-monotone interval splitting over `List ℝ`,
- Computable `hormanderNonConst`, `hormanderTable1D`, `nraDecide1`, `nraDecide1_sound`,
  and `nra_sqrt2_example`.
-/

/-! ## Univariate NRA syntax (`BoolNRA`) -/

inductive BoolNRA where
  | guard : Bool → BoolNRA
  | atom : List ℚ → CmpOp → BoolNRA
  | neg : BoolNRA → BoolNRA
  | conj : BoolNRA → BoolNRA → BoolNRA
  | disj : BoolNRA → BoolNRA → BoolNRA
  deriving DecidableEq, Repr

namespace BoolNRA

noncomputable def eval (z : ℝ) : BoolNRA → Prop
  | .guard b => b = true
  | .atom p op => op.eval (evalPolyR z p) 0
  | .neg φ => ¬ φ.eval z
  | .conj φ ψ => φ.eval z ∧ ψ.eval z
  | .disj φ ψ => φ.eval z ∨ ψ.eval z

def polysOf : BoolNRA → List (List ℚ)
  | .guard _ => []
  | .atom p _ => [p]
  | .neg φ => polysOf φ
  | .conj φ ψ => polysOf φ ++ polysOf ψ
  | .disj φ ψ => polysOf φ ++ polysOf ψ

end BoolNRA

/-! ## Ordered Cell Covers and `SignTable` -/

/-- Partition of `ℝ` into `2 * pts.length + 1` alternating open-interval and singleton cells. -/
def cellAt : List ℝ → Nat → Set ℝ
  | [], 0 => Set.univ
  | [], _ + 1 => ∅
  | x :: _, 0 => Set.Iio x
  | x :: _, 1 => {x}
  | x :: [], 2 => Set.Ioi x
  | _ :: [], _ + 3 => ∅
  | x :: y :: _, 2 => Set.Ioo x y
  | _ :: y :: xs, c + 3 => cellAt (y :: xs) (c + 1)

/-- Cell partition restricted to `(lo, +∞)` when `lo = some a`, or all of `ℝ` when `lo = none`. -/
def cellAtAbove : Option ℝ → List ℝ → Nat → Set ℝ
  | none, pts, c => cellAt pts c
  | some a, [], 0 => Set.Ioi a
  | some _, [], _ + 1 => ∅
  | some a, x :: _, 0 => Set.Ioo a x
  | some _, x :: xs, c + 1 => cellAt (x :: xs) (c + 1)

structure OrderedCellCover where
  pts : List ℝ
  strictMono : pts.Pairwise (· < ·)

abbrev SignTable := List (List Sign3)

theorem cellAtAbove_none (pts : List ℝ) (c : Nat) :
    cellAtAbove none pts c = cellAt pts c := rfl

theorem cellAtAbove_cons_add_two (lo : Option ℝ) (x : ℝ) (xs : List ℝ) (k : Nat) :
    cellAtAbove lo (x :: xs) (k + 2) = cellAtAbove (some x) xs k := by
  cases lo with
  | none => cases xs with | nil => cases k <;> rfl | cons y ys => cases k <;> rfl
  | some a => cases xs with | nil => cases k <;> rfl | cons y ys => cases k <;> rfl

theorem cellAtAbove_succ_eq (lo : Option ℝ) (x : ℝ) (xs : List ℝ) (k : Nat) :
    cellAtAbove (some x) xs (k + 1) = cellAtAbove lo xs (k + 1) := by
  cases lo <;> cases xs <;> rfl

theorem cellAtAbove_cons_one (lo : Option ℝ) (x : ℝ) (xs : List ℝ) :
    cellAtAbove lo (x :: xs) 1 = {x} := by
  cases lo <;> rfl

theorem cellAtAbove_zero_mem_lt {lo : Option ℝ} {pts : List ℝ} {z : ℝ}
    (hz : z ∈ cellAtAbove lo pts 0) :
    (∀ a ∈ lo, a < z) ∧ (∀ y ∈ pts.head?, z < y) := by
  cases lo with
  | none =>
      cases pts with
      | nil => exact ⟨by intro _ h; contradiction, by intro _ h; contradiction⟩
      | cons x xs =>
          simp only [cellAtAbove, cellAt, Set.mem_Iio] at hz
          exact ⟨by intro _ h; contradiction, fun y hy => by simp at hy; exact hy ▸ hz⟩
  | some a =>
      cases pts with
      | nil =>
          simp only [cellAtAbove, Set.mem_Ioi] at hz
          exact ⟨fun b hb => by simp at hb; exact hb ▸ hz, by intro _ h; contradiction⟩
      | cons x xs =>
          simp only [cellAtAbove, Set.mem_Ioo] at hz
          exact ⟨fun b hb => by simp at hb; exact hb ▸ hz.1,
            fun y hy => by simp at hy; exact hy ▸ hz.2⟩

theorem mem_cellAtAbove_zero {lo : Option ℝ} {pts : List ℝ} {z : ℝ}
    (hlo : ∀ a ∈ lo, a < z) (hhi : ∀ y ∈ pts.head?, z < y) :
    z ∈ cellAtAbove lo pts 0 := by
  cases lo with
  | none =>
      cases pts with
      | nil => exact Set.mem_univ z
      | cons x xs => exact hhi x rfl
  | some a =>
      cases pts with
      | nil => exact hlo a rfl
      | cons x xs => exact ⟨hlo a rfl, hhi x rfl⟩

theorem cellAtAbove_zero_union (lo : Option ℝ) (x : ℝ) (xs : List ℝ)
    (hlox : ∀ a ∈ lo, a < x) (hxs : (x :: xs).Pairwise (· < ·)) :
    cellAtAbove lo xs 0 =
      cellAtAbove lo (x :: xs) 0 ∪ {x} ∪ cellAtAbove (some x) xs 0 := by
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨hloz, hhiz⟩ := cellAtAbove_zero_mem_lt hz
    rcases lt_trichotomy z x with hlt | rfl | hgt
    · exact Or.inl (Or.inl (mem_cellAtAbove_zero hloz (fun y hy => by simp at hy; exact hy ▸ hlt)))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (mem_cellAtAbove_zero (fun a ha => by simp at ha; exact ha ▸ hgt) hhiz)
  · intro hz
    rcases hz with (hz | rfl) | hz
    · obtain ⟨hloz, hzx⟩ := cellAtAbove_zero_mem_lt hz
      have hzx' : z < x := hzx x rfl
      apply mem_cellAtAbove_zero hloz
      intro y hy
      cases xs with
      | nil => simp at hy
      | cons y0 ys =>
          simp at hy
          subst y
          exact hzx'.trans ((List.pairwise_cons.mp hxs).1 y0 (by simp))
    · apply mem_cellAtAbove_zero hlox
      intro y hy
      cases xs with
      | nil => simp at hy
      | cons y0 ys =>
          simp at hy
          subst y
          exact (List.pairwise_cons.mp hxs).1 y0 (by simp)
    · obtain ⟨hxz, hhi⟩ := cellAtAbove_zero_mem_lt hz
      have hxz' : x < z := hxz x rfl
      exact mem_cellAtAbove_zero (fun a ha => (hlox a ha).trans hxz') hhi

theorem cellAtAbove_nonempty :
    ∀ (lo : Option ℝ) (pts : List ℝ) (_hp : pts.Pairwise (· < ·))
      (_hlo : ∀ a ∈ lo, ∀ x ∈ pts, a < x) {c : Nat},
      c < 2 * pts.length + 1 → (cellAtAbove lo pts c).Nonempty
  | none, [], _, _, 0, _ => ⟨0, Set.mem_univ 0⟩
  | none, [], _, _, _ + 1, hc => by simp at hc
  | some a, [], _, _, 0, _ => ⟨a + 1, by simp [cellAtAbove]⟩
  | some _, [], _, _, _ + 1, hc => by simp at hc
  | none, x :: _, _, _, 0, _ => ⟨x - 1, by simp [cellAtAbove, cellAt]⟩
  | some a, x :: _, _, hlo, 0, _ =>
      let hax : a < x := hlo a rfl x (by simp)
      ⟨(a + x) / 2, by simp [cellAtAbove]; constructor <;> linarith⟩
  | lo, x :: _, _, _, 1, _ => ⟨x, by rw [cellAtAbove_cons_one]; rfl⟩
  | lo, x :: xs, hp, _, k + 2, hc => by
      rw [cellAtAbove_cons_add_two]
      have htail : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      have hlo' : ∀ a ∈ some x, ∀ y ∈ xs, a < y := by
        intro a ha y hy
        simp at ha
        subst a
        exact (List.pairwise_cons.mp hp).1 y hy
      simp only [List.length_cons] at hc
      have hk : k < 2 * xs.length + 1 := by omega
      exact cellAtAbove_nonempty (some x) xs htail hlo' hk

theorem cellAt_nonempty (pts : List ℝ) (hp : pts.Pairwise (· < ·))
    {c : Nat} (hc : c < 2 * pts.length + 1) : (cellAt pts c).Nonempty :=
  cellAtAbove_nonempty none pts hp (by intro _ h; contradiction) hc

theorem exists_cellAt_mem :
    ∀ (pts : List ℝ) (_hp : pts.Pairwise (· < ·)) (z : ℝ),
      ∃ c < 2 * pts.length + 1, z ∈ cellAt pts c
  | [], _, z => ⟨0, by simp, Set.mem_univ z⟩
  | x :: xs, hp, z => by
      rcases lt_trichotomy z x with hlt | rfl | hgt
      · exact ⟨0, by simp, hlt⟩
      · exact ⟨1, by simp, rfl⟩
      · have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
        obtain ⟨c, hc, hmem⟩ := exists_cellAt_mem xs hxs z
        cases xs with
        | nil =>
            have hc0 : c = 0 := by simp at hc; omega
            subst c
            exact ⟨2, by simp, hgt⟩
        | cons y ys =>
            cases c with
            | zero =>
                have hzy : z < y := hmem
                exact ⟨2, by simp, ⟨hgt, hzy⟩⟩
            | succ k =>
                refine ⟨k + 3, by simp at hc ⊢; omega, ?_⟩
                exact hmem

theorem cellAtAbove_zero_infinite {lo : Option ℝ} {pts : List ℝ}
    (hp : pts.Pairwise (· < ·)) (hlo : ∀ a ∈ lo, ∀ x ∈ pts, a < x) :
    (cellAtAbove lo pts 0).Infinite := by
  cases lo with
  | none =>
      cases pts with
      | nil => exact Set.infinite_univ
      | cons x _ => exact Set.Iio_infinite x
  | some a =>
      cases pts with
      | nil => exact Set.Ioi_infinite a
      | cons x _ => exact Set.Ioo_infinite (hlo a rfl x (by simp))

/-! ## Real-Coefficient Polynomial Helpers & `ValidSignTableR` -/

noncomputable def evalPolyRR (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: as => a + x * evalPolyRR x as

@[simp] theorem evalPolyRR_nil (x : ℝ) : evalPolyRR x [] = 0 := rfl

@[simp] theorem evalPolyRR_cons (x a : ℝ) (as : List ℝ) :
    evalPolyRR x (a :: as) = a + x * evalPolyRR x as := rfl

theorem evalPolyR_eq_evalPolyRR (x : ℝ) (p : List ℚ) :
    evalPolyR x p = evalPolyRR x (p.map (Rat.cast : ℚ → ℝ)) := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [evalPolyR, ih]

noncomputable def toRealPolyR : List ℝ → Polynomial ℝ
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * toRealPolyR as

@[simp] theorem toRealPolyR_nil : toRealPolyR [] = 0 := rfl

@[simp] theorem toRealPolyR_cons (a : ℝ) (as : List ℝ) :
    toRealPolyR (a :: as) = Polynomial.C a + Polynomial.X * toRealPolyR as := rfl

theorem toRealPolyR_eval (x : ℝ) (p : List ℝ) :
    (toRealPolyR p).eval x = evalPolyRR x p := by
  induction p with
  | nil => simp
  | cons a as ih => simp [ih]

theorem toRealPoly_eq_toRealPolyR (p : List ℚ) :
    toRealPoly p = toRealPolyR (p.map (Rat.cast : ℚ → ℝ)) := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [toRealPoly, ih]

noncomputable def derivPolyAuxR (k : Nat) : List ℝ → List ℝ
  | [] => []
  | a :: as => ((k : ℝ) * a) :: derivPolyAuxR (k + 1) as

noncomputable def derivPolyR : List ℝ → List ℝ
  | [] => []
  | _ :: as => derivPolyAuxR 1 as

private theorem derivPolyAuxR_succ (k : Nat) (p : List ℝ) :
    derivPolyAuxR (k + 1) p = List.zipWith (· + ·) p (derivPolyAuxR k p) := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih =>
      simp only [derivPolyAuxR, List.zipWith_cons_cons, ih (k + 1)]
      congr 1
      push_cast
      ring

private theorem toRealPolyR_zipWith_add {p q : List ℝ} (hlen : p.length = q.length) :
    toRealPolyR (List.zipWith (· + ·) p q) = toRealPolyR p + toRealPolyR q := by
  induction p generalizing q with
  | nil =>
      cases q with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases q with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zipWith_cons_cons, toRealPolyR_cons, map_add, ih hlen]
          ring

theorem derivPolyAuxR_length (k : Nat) (p : List ℝ) :
    (derivPolyAuxR k p).length = p.length := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih => simp [derivPolyAuxR, ih]

private theorem toRealPolyR_derivPolyAuxR_one (p : List ℝ) :
    toRealPolyR (derivPolyAuxR 1 p) = toRealPolyR p + Polynomial.X * (toRealPolyR p).derivative := by
  induction p with
  | nil => simp [derivPolyAuxR]
  | cons a as ih =>
      have hderiv : derivPolyAuxR 1 (a :: as) = a :: derivPolyAuxR 2 as := by
        simp [derivPolyAuxR]
      rw [hderiv, derivPolyAuxR_succ 1 as]
      have hlen : as.length = (derivPolyAuxR 1 as).length := (derivPolyAuxR_length 1 as).symm
      simp only [toRealPolyR_cons, toRealPolyR_zipWith_add hlen, ih, map_add,
        Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      ring

theorem toRealPolyR_derivPolyR (p : List ℝ) :
    toRealPolyR (derivPolyR p) = (toRealPolyR p).derivative := by
  cases p with
  | nil => simp [derivPolyR]
  | cons a as =>
      simp only [derivPolyR, toRealPolyR_derivPolyAuxR_one, toRealPolyR_cons, map_add,
        Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]

theorem toRealPolyR_natDegree_and_leadingCoeff :
    ∀ {p : List ℝ} (h : p ≠ []), p.getLast h ≠ 0 →
      toRealPolyR p ≠ 0 ∧ (toRealPolyR p).natDegree = p.length - 1 ∧
      (toRealPolyR p).leadingCoeff = p.getLast h
  | [], h, _ => absurd rfl h
  | [a], _, ha => by
      have ha' : a ≠ 0 := by simpa using ha
      simp [ha']
  | a :: b :: bs, _, hlast => by
      have hne : b :: bs ≠ [] := by simp
      have hlast' : (b :: bs).getLast hne ≠ 0 := by
        simpa [List.getLast_cons hne] using hlast
      obtain ⟨hq0, hdeg, hlc⟩ := toRealPolyR_natDegree_and_leadingCoeff hne hlast'
      let q := toRealPolyR (b :: bs)
      have hxdeg : (Polynomial.X * q).natDegree = q.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X, Nat.add_comm]
      have hlt : (Polynomial.C a).natDegree < (Polynomial.X * q).natDegree := by
        rw [Polynomial.natDegree_C, hxdeg]
        exact Nat.succ_pos _
      have hdeg_lt : (Polynomial.C a).degree < (Polynomial.X * q).degree :=
        Polynomial.degree_lt_degree hlt
      have hadd0 : Polynomial.C a + Polynomial.X * q ≠ 0 := by
        intro hzero
        have hc : (Polynomial.C a + Polynomial.X * q).natDegree = 0 := by simp [hzero]
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt] at hc
        omega
      have hadddeg : (Polynomial.C a + Polynomial.X * q).natDegree = (a :: b :: bs).length - 1 := by
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hxdeg, hdeg]
        simp only [List.length_cons] at *
        omega
      have haddlc : (Polynomial.C a + Polynomial.X * q).leadingCoeff = (a :: b :: bs).getLast (by simp) := by
        have hlcX : (Polynomial.X * q).leadingCoeff = q.leadingCoeff := by
          rw [mul_comm, Polynomial.leadingCoeff_mul_X]
        rw [Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt, hlcX, hlc, List.getLast_cons hne]
      exact ⟨hadd0, hadddeg, haddlc⟩

theorem evalPolyR_derivPolyQ_eq_derivPolyR (p : List ℚ) (x : ℝ) :
    evalPolyR x (derivPolyQ p) = evalPolyRR x (derivPolyR (p.map (Rat.cast : ℚ → ℝ))) := by
  rw [← toRealPoly_eval, toRealPoly_derivPolyQ, toRealPoly_eq_toRealPolyR,
    ← toRealPolyR_derivPolyR, toRealPolyR_eval]

noncomputable def ValidSignTable (polys : List (List ℚ)) (tbl : SignTable) : Prop :=
  ∃ pts : List ℝ, List.Pairwise (· < ·) pts ∧
    tbl.length = 2 * pts.length + 1 ∧
    ∀ c (_hc : c < tbl.length), ∀ z ∈ cellAt pts c,
      tbl[c] = polys.map (fun p => Sign3.ofReal (evalPolyR z p))

noncomputable def ValidSignTableR (polys : List (List ℝ)) (tbl : SignTable) : Prop :=
  ∃ pts : List ℝ, List.Pairwise (· < ·) pts ∧
    tbl.length = 2 * pts.length + 1 ∧
    ∀ c (_hc : c < tbl.length), ∀ z ∈ cellAt pts c,
      tbl[c] = polys.map (fun p => Sign3.ofReal (evalPolyRR z p))

theorem validSignTable_iff_validSignTableR (polys : List (List ℚ)) (tbl : SignTable) :
    ValidSignTable polys tbl ↔ ValidSignTableR (polys.map (List.map (Rat.cast : ℚ → ℝ))) tbl := by
  simp only [ValidSignTable, ValidSignTableR, List.map_map]
  constructor <;>
  · rintro ⟨pts, hp, hlen, hcell⟩
    refine ⟨pts, hp, hlen, fun c hc z hz => ?_⟩
    simpa [Function.comp_def, evalPolyR_eq_evalPolyRR] using hcell c hc z hz

/-! ## Shared Geometric Core: Spurious-Point Compression and Monotone Splitting -/

def insertAt {α : Type*} (idx : Nat) (x : α) : List α → List α
  | [] => [x]
  | a :: as =>
      match idx with
      | 0 => x :: a :: as
      | k + 1 => a :: insertAt k x as

theorem insertAt_eraseIdx {α : Type*} (xs : List α) {idx : Nat} (hidx : idx < xs.length) :
    insertAt idx xs[idx] (xs.eraseIdx idx) = xs := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons a as ih =>
      cases idx with
      | zero => cases as <;> rfl
      | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
          simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, insertAt, ih hidx]

theorem map_insertAt {α β : Type*} (f : α → β) (idx : Nat) (x : α) (xs : List α) :
    (insertAt idx x xs).map f = insertAt idx (f x) (xs.map f) := by
  induction xs generalizing idx with
  | nil => cases idx <;> simp [insertAt]
  | cons a as ih =>
      cases idx with
      | zero => rfl
      | succ k => simp [insertAt, ih]

def findZeroIdxAux (k : Nat) : List Sign3 → Option Nat
  | [] => none
  | .zero :: _ => some k
  | _ :: xs => findZeroIdxAux (k + 1) xs

def findZeroIdx (xs : List Sign3) : Option Nat :=
  findZeroIdxAux 0 xs

private theorem findZeroIdxAux_some {k j : Nat} {xs : List Sign3}
    (h : findZeroIdxAux k xs = some j) :
    ∃ (m : Nat) (hm : m < xs.length), j = k + m ∧ xs[m] = .zero := by
  induction xs generalizing k j with
  | nil => simp [findZeroIdxAux] at h
  | cons s ss ih =>
      cases s with
      | zero =>
          simp only [findZeroIdxAux, Option.some.injEq] at h
          have hm : 0 < (Sign3.zero :: ss).length := by simp
          exact ⟨0, hm, h.symm, rfl⟩
      | neg | pos =>
          obtain ⟨m, hm, hjm, hzero⟩ := ih h
          have hm' : m + 1 < ss.length + 1 := Nat.succ_lt_succ hm
          exact ⟨m + 1, by simpa using hm', by omega, hzero⟩

private theorem findZeroIdxAux_none {k : Nat} {xs : List Sign3}
    (h : findZeroIdxAux k xs = none) :
    ∀ s ∈ xs, s ≠ .zero := by
  induction xs generalizing k with
  | nil => simp
  | cons s ss ih =>
      cases s with
      | zero => simp [findZeroIdxAux] at h
      | neg =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · decide
          · exact ih h x hx
      | pos =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · decide
          · exact ih h x hx

theorem findZeroIdx_some {j : Nat} {xs : List Sign3} (h : findZeroIdx xs = some j) :
    ∃ (hj : j < xs.length), xs[j] = .zero := by
  obtain ⟨m, hm, rfl, hz⟩ := findZeroIdxAux_some h
  simpa using ⟨hm, hz⟩

theorem findZeroIdx_none {xs : List Sign3} (h : findZeroIdx xs = none) :
    ∀ s ∈ xs, s ≠ .zero :=
  findZeroIdxAux_none h

structure CompressedTable where
  intervals : List (List Sign3 × Sign3)
  points : List (List Sign3 × Sign3)

def compressTable (projQ : List Sign3 → List Sign3) (projDp : List Sign3 → Sign3)
    (projS : List Sign3 → List Sign3) (evalPAtRoot : Nat → List Sign3 → Sign3) :
    SignTable → CompressedTable
  | [r₀] => ⟨[(projQ r₀, projDp r₀)], []⟩
  | r₀ :: rpt :: r₁ :: rest =>
      match findZeroIdx (projS rpt) with
      | none => compressTable projQ projDp projS evalPAtRoot (r₁ :: rest)
      | some j =>
          let res := compressTable projQ projDp projS evalPAtRoot (r₁ :: rest)
          ⟨(projQ r₀, projDp r₀) :: res.intervals,
           (projQ rpt, evalPAtRoot j rpt) :: res.points⟩
  | _ => ⟨[], []⟩

def insertPolyFromCompressed (idx : Nat) (rightTailSignP : Sign3) :
    Sign3 → List (List Sign3 × Sign3) → List (List Sign3 × Sign3) → SignTable
  | leftSign, [(rowQ, _)], [] =>
      let rightSign := rightTailSignP
      if (leftSign == .neg && rightSign == .pos) || (leftSign == .pos && rightSign == .neg) then
        [insertAt idx leftSign rowQ, insertAt idx .zero rowQ, insertAt idx rightSign rowQ]
      else
        let s := if leftSign != .zero then leftSign else rightSign
        [insertAt idx s rowQ]
  | leftSign, (rowQI, _) :: ivs, (rowQpt, spPt) :: pts =>
      let rightSign := spPt
      let headRows :=
        if (leftSign == .neg && rightSign == .pos) || (leftSign == .pos && rightSign == .neg) then
          [insertAt idx leftSign rowQI, insertAt idx .zero rowQI, insertAt idx rightSign rowQI,
           insertAt idx spPt rowQpt]
        else
          let s := if leftSign != .zero then leftSign else rightSign
          [insertAt idx s rowQI, insertAt idx spPt rowQpt]
      headRows ++ insertPolyFromCompressed idx rightTailSignP spPt ivs pts
  | _, _, _ => []

/-- Unified computable Cohen–Hörmander lifting step over sign rows. -/
def splitInsertTable (idx : Nat) (degPEven lcPosP : Bool)
    (projQ : List Sign3 → List Sign3) (projDp : List Sign3 → Sign3)
    (projS : List Sign3 → List Sign3) (evalPAtRoot : Nat → List Sign3 → Sign3)
    (tbl' : SignTable) : SignTable :=
  let rightTail := if lcPosP then Sign3.pos else Sign3.neg
  let leftTail := if degPEven then rightTail else Sign3.mul .neg rightTail
  let comp := compressTable projQ projDp projS evalPAtRoot tbl'
  insertPolyFromCompressed idx rightTail leftTail comp.intervals comp.points

/-! ### Geometric Proofs for `splitInsertTable_validR` -/

private theorem exists_near_left_of_continuous {P : Polynomial ℝ} {pt : ℝ}
    (hcont : Continuous P.eval) {lo : Option ℝ} (_hlopt : ∀ a ∈ lo, a < pt)
    {z : ℝ} (hloz : ∀ a ∈ lo, a < z) (hzpt : z < pt)
    (hne : P.eval pt ≠ 0) :
    ∃ y, (∀ a ∈ lo, a < y) ∧ y < pt ∧ Sign3.ofReal (P.eval y) = Sign3.ofReal (P.eval pt) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont pt (-(P.eval pt)) (by linarith)
    let y := max z (pt - δ / 2)
    have hypt : y < pt := max_lt hzpt (by linarith)
    have hylo : ∀ a ∈ lo, a < y := fun a ha => lt_of_lt_of_le (hloz a ha) (le_max_left _ _)
    have hdist : dist y pt < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right z (pt - δ / 2)]
    have hpy : P.eval y < 0 := by
      have hd := hδ y hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    exact ⟨y, hylo, hypt, by rw [(Sign3.ofReal_eq_neg_iff _).mpr hpy, (Sign3.ofReal_eq_neg_iff _).mpr hneg]⟩
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont pt (P.eval pt) hpos
    let y := max z (pt - δ / 2)
    have hypt : y < pt := max_lt hzpt (by linarith)
    have hylo : ∀ a ∈ lo, a < y := fun a ha => lt_of_lt_of_le (hloz a ha) (le_max_left _ _)
    have hdist : dist y pt < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right z (pt - δ / 2)]
    have hpy : 0 < P.eval y := by
      have hd := hδ y hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    exact ⟨y, hylo, hypt, by rw [(Sign3.ofReal_eq_pos_iff _).mpr hpy, (Sign3.ofReal_eq_pos_iff _).mpr hpos]⟩

private theorem exists_near_right_of_continuous {P : Polynomial ℝ} {pt : ℝ}
    (hcont : Continuous P.eval) {hi : Option ℝ} (_hpthi : ∀ b ∈ hi, pt < b)
    {z : ℝ} (hptz : pt < z) (hzhi : ∀ b ∈ hi, z < b)
    (hne : P.eval pt ≠ 0) :
    ∃ y, pt < y ∧ (∀ b ∈ hi, y < b) ∧ Sign3.ofReal (P.eval y) = Sign3.ofReal (P.eval pt) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont pt (-(P.eval pt)) (by linarith)
    let y := min z (pt + δ / 2)
    have hpty : pt < y := lt_min hptz (by linarith)
    have hyhi : ∀ b ∈ hi, y < b := fun b hb => lt_of_le_of_lt (min_le_left _ _) (hzhi b hb)
    have hdist : dist y pt < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right z (pt + δ / 2)]
    have hpy : P.eval y < 0 := by
      have hd := hδ y hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    exact ⟨y, hpty, hyhi, by rw [(Sign3.ofReal_eq_neg_iff _).mpr hpy, (Sign3.ofReal_eq_neg_iff _).mpr hneg]⟩
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont pt (P.eval pt) hpos
    let y := min z (pt + δ / 2)
    have hpty : pt < y := lt_min hptz (by linarith)
    have hyhi : ∀ b ∈ hi, y < b := fun b hb => lt_of_le_of_lt (min_le_left _ _) (hzhi b hb)
    have hdist : dist y pt < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right z (pt + δ / 2)]
    have hpy : 0 < P.eval y := by
      have hd := hδ y hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    exact ⟨y, hpty, hyhi, by rw [(Sign3.ofReal_eq_pos_iff _).mpr hpy, (Sign3.ofReal_eq_pos_iff _).mpr hpos]⟩

private theorem sign_nonzero_on_open_cell {p : List ℝ} (hp0 : toRealPolyR p ≠ 0)
    {lo : Option ℝ} {pts : List ℝ} (hp : pts.Pairwise (· < ·))
    (hlo : ∀ a ∈ lo, ∀ x ∈ pts, a < x)
    {s : Sign3} (hs : ∀ z ∈ cellAtAbove lo pts 0, Sign3.ofReal (evalPolyRR z p) = s) :
    s ≠ .zero := by
  have hinf := cellAtAbove_zero_infinite hp hlo
  have hdiff : (cellAtAbove lo pts 0 \ ↑(toRealPolyR p).roots.toFinset).Nonempty :=
    (hinf.sdiff (toRealPolyR p).roots.toFinset.finite_toSet).nonempty
  obtain ⟨z, hz, hznot⟩ := hdiff
  have heval : evalPolyRR z p ≠ 0 := by
    rw [← toRealPolyR_eval]
    intro hroot
    apply hznot
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def]
    exact ⟨hp0, hroot⟩
  rw [← hs z hz, ne_eq, Sign3.ofReal_eq_zero_iff]
  exact heval

private def ValidTableAbove (polys : List (List ℝ)) (lo : Option ℝ) (tbl : SignTable) : Prop :=
  ∃ pts : List ℝ, pts.Pairwise (· < ·) ∧
    (∀ a ∈ lo, ∀ x ∈ pts, a < x) ∧
    tbl.length = 2 * pts.length + 1 ∧
    ∀ c (_hc : c < tbl.length), ∀ z ∈ cellAtAbove lo pts c,
      tbl[c] = polys.map (fun p => Sign3.ofReal (evalPolyRR z p))

private def ValidTableForCompress (L Q : List (List ℝ)) (dp : List ℝ)
    (projQ : List Sign3 → List Sign3) (projDp : List Sign3 → Sign3)
    (lo : Option ℝ) (tbl : SignTable) : Prop :=
  ∃ pts : List ℝ, pts.Pairwise (· < ·) ∧
    (∀ a ∈ lo, ∀ x ∈ pts, a < x) ∧
    tbl.length = 2 * pts.length + 1 ∧
    (∀ (h0 : 0 < tbl.length), ∀ z ∈ cellAtAbove lo pts 0,
      projQ tbl[0] = Q.map (fun q => Sign3.ofReal (evalPolyRR z q))) ∧
    (∀ (h0 : 0 < tbl.length), ∀ z ∈ cellAtAbove lo pts 0,
      projDp tbl[0] = Sign3.ofReal (evalPolyRR z dp)) ∧
    (∀ c (_hc : c + 1 < tbl.length), ∀ z ∈ cellAtAbove lo pts (c + 1),
      tbl[c + 1] = L.map (fun p => Sign3.ofReal (evalPolyRR z p)))

private def ValidCompressedAbove (Q : List (List ℝ)) (P dp : List ℝ)
    (lo : Option ℝ) (comp : CompressedTable) : Prop :=
  ∃ keptPts : List ℝ, keptPts.Pairwise (· < ·) ∧
    (∀ a ∈ lo, ∀ x ∈ keptPts, a < x) ∧
    comp.intervals.length = keptPts.length + 1 ∧
    comp.points.length = keptPts.length ∧
    (∀ k (hk : k < comp.intervals.length), ∀ z ∈ cellAtAbove lo keptPts (2 * k),
      comp.intervals[k].1 = Q.map (fun q => Sign3.ofReal (evalPolyRR z q)) ∧
      comp.intervals[k].2 = Sign3.ofReal (evalPolyRR z dp) ∧
      comp.intervals[k].2 ≠ .zero) ∧
    (∀ j (hj : j < keptPts.length),
      comp.points[j]?.map Prod.fst = some (Q.map (fun q => Sign3.ofReal (evalPolyRR keptPts[j] q))) ∧
      comp.points[j]?.map Prod.snd = some (Sign3.ofReal (evalPolyRR keptPts[j] P)))

private theorem cellAtAbove_even_succ (lo : Option ℝ) (x : ℝ) (xs : List ℝ) (k : Nat) :
    cellAtAbove lo (x :: xs) (2 * (k + 1)) = cellAtAbove (some x) xs (2 * k) := by
  have h : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h, cellAtAbove_cons_add_two]

private theorem list_map_sign_mem {xs : List (List ℝ)} {z₁ z₂ : ℝ}
    (h : xs.map (fun f => Sign3.ofReal (evalPolyRR z₁ f)) =
         xs.map (fun f => Sign3.ofReal (evalPolyRR z₂ f)))
    {g : List ℝ} (hg : g ∈ xs) :
    Sign3.ofReal (evalPolyRR z₁ g) = Sign3.ofReal (evalPolyRR z₂ g) := by
  obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
  have hcongr := congrArg (fun ls => ls[k]?) h
  simpa [hk, hgk] using hcongr

private theorem compressTable_valid_aux
    (L Q S : List (List ℝ)) (P dp : List ℝ)
    (hdp0 : toRealPolyR dp ≠ 0)
    (hQS : ∀ q ∈ Q, q ∈ S)
    (hDpS : dp ∈ S ∨ ∃ s_dp : Sign3, ∀ z, Sign3.ofReal (evalPolyRR z dp) = s_dp)
    (projQ : List Sign3 → List Sign3) (projDp : List Sign3 → Sign3)
    (projS : List Sign3 → List Sign3) (evalPAtRoot : Nat → List Sign3 → Sign3)
    (hQ : ∀ z row, row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      projQ row = Q.map (fun q => Sign3.ofReal (evalPolyRR z q)))
    (hDp : ∀ z row, row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      projDp row = Sign3.ofReal (evalPolyRR z dp))
    (hS : ∀ z row, row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      projS row = S.map (fun g => Sign3.ofReal (evalPolyRR z g)))
    (hEvalP : ∀ z row j (hj : j < (projS row).length),
      row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      (projS row)[j] = .zero →
      evalPAtRoot j row = Sign3.ofReal (evalPolyRR z P)) :
    ∀ (tbl : SignTable) (lo : Option ℝ),
      ValidTableForCompress L Q dp projQ projDp lo tbl →
      ValidCompressedAbove Q P dp lo (compressTable projQ projDp projS evalPAtRoot tbl) := by
  intro tbl
  induction hn : tbl.length using Nat.strong_induction_on generalizing tbl with
  | ind n ih =>
      intro lo ⟨pts, hpts, hlo, hlen, hrow0Q, hrow0Dp, htailRow⟩
      cases pts with
      | nil =>
          have htbl1 : tbl.length = 1 := by simp at hlen; exact hlen
          rcases List.length_eq_one_iff.mp htbl1 with ⟨r₀, rfl⟩
          simp only [compressTable]
          have hdpNe : projDp r₀ ≠ .zero := by
            apply sign_nonzero_on_open_cell hdp0 hpts hlo (lo := lo) (pts := [])
            intro z hz
            exact (hrow0Dp (by simp) z hz).symm
          refine ⟨[], List.Pairwise.nil, (fun _ _ _ h => by simp at h), rfl, rfl, ?_, fun j hj => by simp at hj⟩
          intro k hk z hz
          have hk0 : k = 0 := by simp at hk; exact hk
          subst k
          exact ⟨hrow0Q (by simp) z hz, hrow0Dp (by simp) z hz, hdpNe⟩
      | cons x xs =>
          have htbl3 : 3 ≤ tbl.length := by simp at hlen; omega
          rcases tbl with _ | ⟨r₀, _ | ⟨rpt, _ | ⟨r₁, rest⟩⟩⟩
          · simp at htbl3
          · simp at htbl3
          · simp at htbl3
          · have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpts).2
            have hlox : ∀ a ∈ lo, a < x := fun a ha => hlo a ha x (by simp)
            have hxs_x : ∀ a ∈ some x, ∀ y ∈ xs, a < y := by
              intro a ha y hy
              simp at ha; subst a
              exact (List.pairwise_cons.mp hpts).1 y hy
            have hrow_rpt : rpt = L.map (fun f => Sign3.ofReal (evalPolyRR x f)) :=
              htailRow 0 (by simp) x (by rw [cellAtAbove_cons_one]; rfl)
            have hrest_len : (r₁ :: rest).length = 2 * xs.length + 1 := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hlt_n : (r₁ :: rest).length < n := by
              rw [← hn]; simp
            have htail_some : ∀ c (hc : c < (r₁ :: rest).length), ∀ z ∈ cellAtAbove (some x) xs c,
                (r₁ :: rest)[c] = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) := by
              intro c hc z hz
              have hc' : c + 1 + 1 < (r₀ :: rpt :: r₁ :: rest).length := by simp at hc ⊢; omega
              have hz' : z ∈ cellAtAbove lo (x :: xs) (c + 1 + 1) := by
                rw [cellAtAbove_cons_add_two]; exact hz
              exact htailRow (c + 1) hc' z hz'
            simp only [compressTable]
            cases hzero : findZeroIdx (projS rpt) with
            | none =>
                have hnozero : ∀ s ∈ projS rpt, s ≠ .zero := findZeroIdx_none hzero
                have hS_ne : ∀ g ∈ S, evalPolyRR x g ≠ 0 := by
                  intro g hg hev
                  have hmem : Sign3.zero ∈ projS rpt := by
                    rw [hS x rpt hrow_rpt]
                    exact List.mem_map.mpr ⟨g, hg, by rw [hev, Sign3.ofReal_zero]⟩
                  exact hnozero .zero hmem rfl
                have hQ_left : ∀ z ∈ cellAtAbove lo (x :: xs) 0,
                    ∀ q ∈ Q, Sign3.ofReal (evalPolyRR z q) = Sign3.ofReal (evalPolyRR x q) := by
                  intro z hz q hq
                  have hq0 : q ∈ S := hQS q hq
                  obtain ⟨hloz, hzlt⟩ := cellAtAbove_zero_mem_lt hz
                  have hzx : z < x := hzlt x rfl
                  have hcont : Continuous (toRealPolyR q).eval := (toRealPolyR q).continuous
                  have hne : (toRealPolyR q).eval x ≠ 0 := by
                    rw [toRealPolyR_eval]; exact hS_ne q hq0
                  obtain ⟨y, hloy, hyx, heq⟩ :=
                    exists_near_left_of_continuous hcont hlox hloz hzx hne
                  have hycell : y ∈ cellAtAbove lo (x :: xs) 0 :=
                    mem_cellAtAbove_zero hloy (fun w hw => by simp at hw; exact hw ▸ hyx)
                  have heq_yz : Q.map (fun f => Sign3.ofReal (evalPolyRR z f)) =
                      Q.map (fun f => Sign3.ofReal (evalPolyRR y f)) :=
                    (hrow0Q (by simp) z hz).symm.trans (hrow0Q (by simp) y hycell)
                  rw [list_map_sign_mem heq_yz hq]
                  simpa [toRealPolyR_eval] using heq
                have hDp_left : ∀ z ∈ cellAtAbove lo (x :: xs) 0,
                    Sign3.ofReal (evalPolyRR z dp) = Sign3.ofReal (evalPolyRR x dp) := by
                  intro z hz
                  rcases hDpS with hdp_in_S | ⟨s_dp, hs_dp⟩
                  · obtain ⟨hloz, hzlt⟩ := cellAtAbove_zero_mem_lt hz
                    have hzx : z < x := hzlt x rfl
                    have hcont : Continuous (toRealPolyR dp).eval := (toRealPolyR dp).continuous
                    have hne : (toRealPolyR dp).eval x ≠ 0 := by
                      rw [toRealPolyR_eval]; exact hS_ne dp hdp_in_S
                    obtain ⟨y, hloy, hyx, heq⟩ :=
                      exists_near_left_of_continuous hcont hlox hloz hzx hne
                    have hycell : y ∈ cellAtAbove lo (x :: xs) 0 :=
                      mem_cellAtAbove_zero hloy (fun w hw => by simp at hw; exact hw ▸ hyx)
                    rw [← hrow0Dp (by simp) z hz, hrow0Dp (by simp) y hycell]
                    simpa [toRealPolyR_eval] using heq
                  · rw [hs_dp z, hs_dp x]
                have hS_right : ∀ z ∈ cellAtAbove (some x) xs 0,
                    ∀ g ∈ S, Sign3.ofReal (evalPolyRR z g) = Sign3.ofReal (evalPolyRR x g) := by
                  intro z hz g hg
                  obtain ⟨hxz, hzhi⟩ := cellAtAbove_zero_mem_lt hz
                  have hxz' : x < z := hxz x rfl
                  have hcont : Continuous (toRealPolyR g).eval := (toRealPolyR g).continuous
                  have hne : (toRealPolyR g).eval x ≠ 0 := by
                    rw [toRealPolyR_eval]; exact hS_ne g hg
                  have hpthi : ∀ b ∈ xs.head?, x < b := by
                    intro b hb
                    cases xs with
                    | nil => simp at hb
                    | cons y0 ys =>
                        simp at hb; subst b
                        exact (List.pairwise_cons.mp hpts).1 y0 (by simp)
                  obtain ⟨y, hxy, hyhi, heq⟩ :=
                    exists_near_right_of_continuous hcont hpthi hxz' hzhi hne
                  have hycell : y ∈ cellAtAbove (some x) xs 0 :=
                    mem_cellAtAbove_zero (fun a ha => by simp at ha; exact ha ▸ hxy) hyhi
                  have hr1_z := htail_some 0 (by simp) z hz
                  have hr1_y := htail_some 0 (by simp) y hycell
                  have heq_yz : S.map (fun f => Sign3.ofReal (evalPolyRR z f)) =
                      S.map (fun f => Sign3.ofReal (evalPolyRR y f)) :=
                    (hS z r₁ hr1_z).symm.trans (hS y r₁ hr1_y)
                  rw [list_map_sign_mem heq_yz hg]
                  simpa [toRealPolyR_eval] using heq
                obtain ⟨z₁, hz₁⟩ := cellAtAbove_nonempty (some x) xs hxs hxs_x (c := 0) (by simp)
                have hr1_z₁ := htail_some 0 (by simp) z₁ hz₁
                have hr1Q_at_x : projQ r₁ = Q.map (fun q => Sign3.ofReal (evalPolyRR x q)) := by
                  rw [hQ z₁ r₁ hr1_z₁]
                  exact List.map_congr_left (fun q hq => hS_right z₁ hz₁ q (hQS q hq))
                have hr1Dp_at_x : projDp r₁ = Sign3.ofReal (evalPolyRR x dp) := by
                  rw [hDp z₁ r₁ hr1_z₁]
                  rcases hDpS with hdp_in_S | ⟨s_dp, hs_dp⟩
                  · exact hS_right z₁ hz₁ dp hdp_in_S
                  · rw [hs_dp z₁, hs_dp x]
                have hvalid_drop : ValidTableForCompress L Q dp projQ projDp lo (r₁ :: rest) :=
                  ⟨xs, hxs, fun a ha y hy => hlo a ha y (List.mem_cons_of_mem x hy), hrest_len,
                   fun _ z hz => by
                     rw [cellAtAbove_zero_union lo x xs hlox hpts] at hz
                     rcases hz with (hz | rfl) | hz
                     · rw [List.getElem_cons_zero, hr1Q_at_x]
                       exact (List.map_congr_left (fun q hq => hQ_left z hz q hq)).symm
                     · exact hr1Q_at_x
                     · rw [List.getElem_cons_zero, hr1Q_at_x]
                       exact (List.map_congr_left (fun q hq => hS_right z hz q (hQS q hq))).symm,
                   fun _ z hz => by
                     rw [cellAtAbove_zero_union lo x xs hlox hpts] at hz
                     rcases hz with (hz | rfl) | hz
                     · rw [List.getElem_cons_zero, hr1Dp_at_x]; exact (hDp_left z hz).symm
                     · exact hr1Dp_at_x
                     · rw [List.getElem_cons_zero, hr1Dp_at_x]
                       rcases hDpS with hdp_in_S | ⟨s_dp, hs_dp⟩
                       · exact (hS_right z hz dp hdp_in_S).symm
                       · rw [hs_dp z, hs_dp x],
                   fun c hc z hz => by
                     have hz' : z ∈ cellAtAbove (some x) xs (c + 1) := by
                       rw [cellAtAbove_succ_eq lo x xs c]; exact hz
                     exact htail_some (c + 1) hc z hz'⟩
                exact ih (r₁ :: rest).length hlt_n (r₁ :: rest) rfl lo hvalid_drop
            | some j =>
                have hvalid_tail : ValidTableForCompress L Q dp projQ projDp (some x) (r₁ :: rest) :=
                  ⟨xs, hxs, hxs_x, hrest_len,
                   fun _ z hz => hQ z r₁ (htail_some 0 (by simp) z hz),
                   fun _ z hz => hDp z r₁ (htail_some 0 (by simp) z hz),
                   fun c hc z hz => htail_some (c + 1) hc z hz⟩
                obtain ⟨keptTail, hkMono, hkLo, hkIv, hkPt, hivEq, hptEq⟩ :=
                  ih _ hlt_n (r₁ :: rest) rfl (some x) hvalid_tail
                obtain ⟨hjS, hjZero⟩ := findZeroIdx_some hzero
                have hdpNe : projDp r₀ ≠ .zero := by
                  apply sign_nonzero_on_open_cell hdp0 hpts hlo (lo := lo) (pts := x :: xs)
                  intro z hz
                  exact (hrow0Dp (by simp) z hz).symm
                refine ⟨x :: keptTail,
                  List.pairwise_cons.mpr ⟨fun y hy => hkLo x rfl y hy, hkMono⟩,
                  fun a ha y hy => by
                    rcases List.mem_cons.mp hy with rfl | hy
                    · exact hlox a ha
                    · exact (hlox a ha).trans (hkLo x rfl y hy),
                  by simp [hkIv], by simp [hkPt], ?_, ?_⟩
                · intro k hk z hz
                  cases k with
                  | zero =>
                      have hz' : z ∈ cellAtAbove lo (x :: xs) 0 := by
                        obtain ⟨hloz, hzx⟩ := cellAtAbove_zero_mem_lt hz
                        exact mem_cellAtAbove_zero hloz (fun w hw => by simp at hw; exact hw ▸ (hzx x rfl))
                      exact ⟨hrow0Q (by simp) z hz', hrow0Dp (by simp) z hz', hdpNe⟩
                  | succ k' =>
                      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
                      have hz' : z ∈ cellAtAbove (some x) keptTail (2 * k') := by
                        simpa [cellAtAbove_even_succ] using hz
                      exact hivEq k' hk z hz'
                · intro m hm
                  cases m with
                  | zero =>
                      exact ⟨by simp [hQ x rpt hrow_rpt], by simp [hEvalP x rpt j hjS hrow_rpt hjZero]⟩
                  | succ m' =>
                      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hm
                      exact hptEq m' hm

/-! ### Monotone Interval Splitting Geometric Core -/

private noncomputable def maxRootBound (P : Polynomial ℝ) : ℝ :=
  if h : P.roots.toFinset.Nonempty then P.roots.toFinset.sup' h (fun y => |y|) + 1 else 1

private theorem lt_maxRootBound {P : Polynomial ℝ} {y : ℝ} (hy : P.IsRoot y) (hP : P ≠ 0) :
    |y| < maxRootBound P := by
  have hmem : y ∈ P.roots.toFinset := by
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hP, hy⟩
  have hne : P.roots.toFinset.Nonempty := ⟨y, hmem⟩
  have hle : |y| ≤ P.roots.toFinset.sup' hne (fun z => |z|) :=
    Finset.le_sup' (fun z => |z|) hmem
  unfold maxRootBound
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  linarith

private theorem poly_eval_leftTail_of_lt {P : Polynomial ℝ} (hP : P ≠ 0)
    {x : ℝ} (hx : x ≤ -maxRootBound P) :
    Sign3.ofReal (P.eval x) =
      if Even P.natDegree then Sign3.ofReal P.leadingCoeff
      else Sign3.mul .neg (Sign3.ofReal P.leadingCoeff) := by
  have hroots : ∀ y, P.IsRoot y → x < y := by
    intro y hy
    have habs : |y| < maxRootBound P := lt_maxRootBound hy hP
    linarith [neg_le_abs y, abs_le.mp (le_of_lt habs)]
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rcases lt_or_gt_of_ne hlc_ne with hlc_neg | hlc_pos
  · have hmul := Polynomial.negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hroots hlc_neg.le
    rcases P.natDegree.even_or_odd with hev | hodd
    · rw [Int.cast_negOnePow_natCast, hev.neg_one_pow, one_mul] at hmul
      simp [hev, (Sign3.ofReal_eq_neg_iff _).mpr hmul, (Sign3.ofReal_eq_neg_iff _).mpr hlc_neg]
    · rw [Int.cast_negOnePow_natCast, hodd.neg_one_pow, neg_one_mul] at hmul
      have hpe : 0 < P.eval x := by linarith
      simp [Nat.not_even_iff_odd.mpr hodd, (Sign3.ofReal_eq_pos_iff _).mpr hpe,
        (Sign3.ofReal_eq_neg_iff _).mpr hlc_neg, Sign3.mul]
  · have hmul := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hroots hlc_pos.le
    rcases P.natDegree.even_or_odd with hev | hodd
    · rw [Int.cast_negOnePow_natCast, hev.neg_one_pow, one_mul] at hmul
      simp [hev, (Sign3.ofReal_eq_pos_iff _).mpr hmul, (Sign3.ofReal_eq_pos_iff _).mpr hlc_pos]
    · rw [Int.cast_negOnePow_natCast, hodd.neg_one_pow, neg_one_mul] at hmul
      have hpe : P.eval x < 0 := by linarith
      simp [Nat.not_even_iff_odd.mpr hodd, (Sign3.ofReal_eq_neg_iff _).mpr hpe,
        (Sign3.ofReal_eq_pos_iff _).mpr hlc_pos, Sign3.mul]

private theorem poly_eval_rightTail_of_gt {P : Polynomial ℝ} (hP : P ≠ 0)
    {x : ℝ} (hx : maxRootBound P ≤ x) :
    Sign3.ofReal (P.eval x) = Sign3.ofReal P.leadingCoeff := by
  have hroots : ∀ y, P.IsRoot y → y < x := by
    intro y hy
    have habs : |y| < maxRootBound P := lt_maxRootBound hy hP
    linarith [le_abs_self y]
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rcases lt_or_gt_of_ne hlc_ne with hlc_neg | hlc_pos
  · have hpe := Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hroots hlc_neg.le
    rw [(Sign3.ofReal_eq_neg_iff _).mpr hpe, (Sign3.ofReal_eq_neg_iff _).mpr hlc_neg]
  · have hpe := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroots hlc_pos.le
    rw [(Sign3.ofReal_eq_pos_iff _).mpr hpe, (Sign3.ofReal_eq_pos_iff _).mpr hlc_pos]

private theorem poly_strictMono_of_deriv_pos_on {P : Polynomial ℝ}
    {lo hi : Option ℝ}
    (hder : ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ hi, z < b) → 0 < P.derivative.eval z)
    {x y : ℝ} (hxlo : ∀ a ∈ lo, a ≤ x) (hyhi : ∀ b ∈ hi, y ≤ b) (hxy : x < y) :
    P.eval x < P.eval y := by
  apply strictMonoOn_of_deriv_pos (convex_Icc x y) P.continuous.continuousOn
  · intro z hz
    rw [interior_Icc] at hz
    simpa only [Polynomial.deriv] using
      hder z (fun a ha => lt_of_le_of_lt (hxlo a ha) hz.1)
             (fun b hb => lt_of_lt_of_le hz.2 (hyhi b hb))
  · exact ⟨le_rfl, hxy.le⟩
  · exact ⟨hxy.le, le_rfl⟩
  · exact hxy

private theorem deriv_tail_signs_of_natDegree_pos {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree) :
    P.derivative ≠ 0 ∧
    Sign3.ofReal P.derivative.leadingCoeff = Sign3.ofReal P.leadingCoeff ∧
    (if Even P.derivative.natDegree then Sign3.ofReal P.derivative.leadingCoeff
     else Sign3.mul .neg (Sign3.ofReal P.derivative.leadingCoeff)) =
    Sign3.mul .neg
      (if Even P.natDegree then Sign3.ofReal P.leadingCoeff
       else Sign3.mul .neg (Sign3.ofReal P.leadingCoeff)) := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hdeg
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hd_eq : P.derivative.natDegree = P.natDegree - 1 := Polynomial.natDegree_derivative P
  have hdl_eq : P.derivative.leadingCoeff = P.leadingCoeff * (P.natDegree : ℝ) :=
    Polynomial.leadingCoeff_derivative P
  have hdeg_pos : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast hdeg
  have hdl_ne : P.derivative.leadingCoeff ≠ 0 := by
    rw [hdl_eq]
    exact mul_ne_zero hlc0 hdeg_pos.ne'
  have hd0 : P.derivative ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hdl_ne
  have hsgn_lc : Sign3.ofReal P.derivative.leadingCoeff = Sign3.ofReal P.leadingCoeff := by
    rw [hdl_eq, Sign3.ofReal_mul, (Sign3.ofReal_eq_pos_iff _).mpr hdeg_pos, Sign3.mul_pos_right]
  refine ⟨hd0, hsgn_lc, ?_⟩
  rw [hd_eq, hsgn_lc]
  have hpar : Even (P.natDegree - 1) ↔ ¬ Even P.natDegree := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.natDegree ≠ 0)
    rw [hk]
    simp [Nat.even_add_one]
  rcases Nat.even_or_odd P.natDegree with hev | hodd
  · have hnot : ¬ Even (P.natDegree - 1) := by rw [hpar]; exact not_not.mpr hev
    simp [hev, hnot]
  · have hev' : Even (P.natDegree - 1) := by rw [hpar]; exact Nat.not_even_iff_odd.mpr hodd
    have hnot : ¬ Even P.natDegree := Nat.not_even_iff_odd.mpr hodd
    cases Sign3.ofReal P.leadingCoeff <;> simp [hev', hnot, Sign3.mul]

private theorem sign3_mul_neg_eq_pos_iff (s : Sign3) :
    Sign3.mul .neg s = .pos ↔ s = .neg := by
  cases s <;> decide

private theorem monotone_interval_insert_pos {P : Polynomial ℝ}
    (hdeg : 1 ≤ P.natDegree) (lo hi : Option ℝ)
    (hlohi : ∀ a ∈ lo, ∀ b ∈ hi, a < b)
    {leftSign rightSign : Sign3}
    (hder : ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ hi, z < b) → 0 < P.derivative.eval z)
    (hleft : (lo = none → leftSign = (if Even P.natDegree then Sign3.ofReal P.leadingCoeff
        else Sign3.mul .neg (Sign3.ofReal P.leadingCoeff))) ∧
      (∀ a, lo = some a → leftSign = Sign3.ofReal (P.eval a)))
    (hright : (hi = none → rightSign = Sign3.ofReal P.leadingCoeff) ∧
      (∀ b, hi = some b → rightSign = Sign3.ofReal (P.eval b))) :
    if (leftSign == .neg && rightSign == .pos) || (leftSign == .pos && rightSign == .neg) then
      ∃ r : ℝ, (∀ a ∈ lo, a < r) ∧ (∀ b ∈ hi, r < b) ∧
        (∀ z, (∀ a ∈ lo, a < z) → z < r → Sign3.ofReal (P.eval z) = leftSign) ∧
        Sign3.ofReal (P.eval r) = .zero ∧
        (∀ z, r < z → (∀ b ∈ hi, z < b) → Sign3.ofReal (P.eval z) = rightSign)
    else
      let s := if leftSign != .zero then leftSign else rightSign
      ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ hi, z < b) → Sign3.ofReal (P.eval z) = s := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hdeg
  obtain ⟨hd0, hdlc_sgn, hd_left_sgn⟩ := deriv_tail_signs_of_natDegree_pos hdeg
  have hleft_inf : lo = none → leftSign = .neg := by
    intro hlo
    let hi0 := (hi.map (· - 1)).getD 0
    let x := min (-maxRootBound P.derivative) hi0
    have hxhi : ∀ b ∈ hi, x < b := by
      intro b hb
      cases hi with
      | none => contradiction
      | some b₀ =>
          simp only [Option.mem_def, Option.some.injEq] at hb; subst b
          have h1 : x ≤ hi0 := min_le_right _ _
          have h2 : hi0 = b₀ - 1 := rfl
          linarith
    have hx_dp : Sign3.ofReal (P.derivative.eval x) = .pos :=
      (Sign3.ofReal_eq_pos_iff _).mpr (hder x (fun a ha => by rw [hlo] at ha; contradiction) hxhi)
    have hx_tail := poly_eval_leftTail_of_lt hd0 (x := x) (min_le_left _ _)
    rw [hx_dp, hd_left_sgn] at hx_tail
    have htail_neg := (sign3_mul_neg_eq_pos_iff _).mp hx_tail.symm
    rw [hleft.1 hlo, htail_neg]
  have hright_inf : hi = none → rightSign = .pos := by
    intro hi0
    let lo0 := (lo.map (· + 1)).getD 0
    let x := max (maxRootBound P.derivative) lo0
    have hxlo : ∀ a ∈ lo, a < x := by
      intro a ha
      cases lo with
      | none => contradiction
      | some a₀ =>
          simp only [Option.mem_def, Option.some.injEq] at ha; subst a
          have h1 : lo0 ≤ x := le_max_right _ _
          have h2 : lo0 = a₀ + 1 := rfl
          linarith
    have hx_dp : Sign3.ofReal (P.derivative.eval x) = .pos :=
      (Sign3.ofReal_eq_pos_iff _).mpr (hder x hxlo (fun b hb => by rw [hi0] at hb; contradiction))
    have hx_tail := poly_eval_rightTail_of_gt hd0 (x := x) (le_max_left _ _)
    rw [hx_dp, hdlc_sgn] at hx_tail
    rw [hright.1 hi0, ← hx_tail]
  have hsplit_imposs : ¬ (leftSign = .pos ∧ rightSign = .neg) := by
    rintro ⟨hlp, hrn⟩
    have hlo_some : ∃ a, lo = some a := by
      cases h : lo with
      | none => have := hleft_inf h; simp [hlp] at this
      | some a => exact ⟨a, rfl⟩
    have hhi_some : ∃ b, hi = some b := by
      cases h : hi with
      | none => have := hright_inf h; simp [hrn] at this
      | some b => exact ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := hlo_some
    obtain ⟨b, hb⟩ := hhi_some
    have hpa : 0 < P.eval a := (Sign3.ofReal_eq_pos_iff _).mp (by rw [← hleft.2 a ha, hlp])
    have hpb : P.eval b < 0 := (Sign3.ofReal_eq_neg_iff _).mp (by rw [← hright.2 b hb, hrn])
    have hab : a < b := hlohi a (ha ▸ rfl) b (hb ▸ rfl)
    have hmono := poly_strictMono_of_deriv_pos_on hder
      (fun x hx => by rw [ha] at hx; simp at hx; subst x; exact le_rfl)
      (fun y hy => by rw [hb] at hy; simp at hy; subst y; exact le_rfl) hab
    linarith
  by_cases hsplit : leftSign = .neg ∧ rightSign = .pos
  · have hcond : ((leftSign == .neg && rightSign == .pos) || (leftSign == .pos && rightSign == .neg)) = true := by
      simp [hsplit.1, hsplit.2]
    simp only [hcond, ↓reduceIte]
    have hx0_ex : ∃ x₀, (∀ a ∈ lo, a ≤ x₀) ∧ (∀ b ∈ hi, x₀ < b) ∧ P.eval x₀ < 0 := by
      cases h : lo with
      | some a =>
          exact ⟨a, fun c hc => by simp at hc; exact hc ▸ le_rfl,
            fun b hb => hlohi a (h ▸ rfl) b hb,
            (Sign3.ofReal_eq_neg_iff _).mp (by rw [← hleft.2 a h, hsplit.1])⟩
      | none =>
          let x₀ := min (-maxRootBound P) ((hi.map (· - 1)).getD 0)
          have hx₀hi : ∀ b ∈ hi, x₀ < b := by
            intro b hb
            cases hi with
            | none => contradiction
            | some b₀ =>
                simp only [Option.mem_def, Option.some.injEq] at hb; subst b
                have h1 : x₀ ≤ b₀ - 1 := min_le_right (-maxRootBound P) (b₀ - 1)
                linarith
          have hx₀_sgn := poly_eval_leftTail_of_lt hP0 (x := x₀) (min_le_left _ _)
          rw [← hleft.1 h, hsplit.1] at hx₀_sgn
          exact ⟨x₀, fun _ ha => by simp at ha, hx₀hi, (Sign3.ofReal_eq_neg_iff _).mp hx₀_sgn⟩
    obtain ⟨x₀, hx₀lo, hx₀hi, hpx₀⟩ := hx0_ex
    have hx1_ex : ∃ x₁, x₀ < x₁ ∧ (∀ a ∈ lo, a < x₁) ∧ (∀ b ∈ hi, x₁ ≤ b) ∧ 0 < P.eval x₁ := by
      cases h : hi with
      | some b =>
          exact ⟨b, hx₀hi b (h ▸ rfl),
            fun a ha => hlohi a ha b (h ▸ rfl),
            fun c hc => by simp at hc; exact hc ▸ le_rfl,
            (Sign3.ofReal_eq_pos_iff _).mp (by rw [← hright.2 b h, hsplit.2])⟩
      | none =>
          let x₁ := max (maxRootBound P) (max (x₀ + 1) ((lo.map (· + 1)).getD 0))
          have hx₀₁ : x₀ < x₁ := by
            have h1 : x₀ + 1 ≤ x₁ := (le_max_left _ _).trans (le_max_right _ _)
            linarith
          have hx₁lo : ∀ a ∈ lo, a < x₁ := by
            intro a ha
            cases lo with
            | none => contradiction
            | some a₀ =>
                simp only [Option.mem_def, Option.some.injEq] at ha; subst a
                have h1 : a₀ + 1 ≤ x₁ := (le_max_right _ _).trans (le_max_right _ _)
                linarith
          have hx₁_sgn := poly_eval_rightTail_of_gt hP0 (x := x₁) (le_max_left _ _)
          rw [← hright.1 h, hsplit.2] at hx₁_sgn
          exact ⟨x₁, hx₀₁, hx₁lo, fun _ hb => by simp at hb,
            (Sign3.ofReal_eq_pos_iff _).mp hx₁_sgn⟩
    obtain ⟨x₁, hx₀₁, hx₁lo, hx₁hi, hpx₁⟩ := hx1_ex
    have hzero : (0 : ℝ) ∈ Set.Icc (P.eval x₀) (P.eval x₁) := ⟨hpx₀.le, hpx₁.le⟩
    obtain ⟨r, hr_mem, hpr⟩ := intermediate_value_Icc hx₀₁.le P.continuous.continuousOn hzero
    dsimp only at hpr
    have hx₀r : x₀ < r := lt_of_le_of_ne hr_mem.1 (fun h => by subst r; linarith)
    have hrx₁ : r < x₁ := lt_of_le_of_ne hr_mem.2 (fun h => by subst r; linarith)
    have hrlo : ∀ a ∈ lo, a < r := fun a ha => lt_of_le_of_lt (hx₀lo a ha) hx₀r
    have hrhi : ∀ b ∈ hi, r < b := fun b hb => lt_of_lt_of_le hrx₁ (hx₁hi b hb)
    refine ⟨r, hrlo, hrhi, ?_, by rw [hpr, Sign3.ofReal_zero], ?_⟩
    · intro z hzlo hzr
      have hz_lt := poly_strictMono_of_deriv_pos_on hder
        (fun a ha => (hzlo a ha).le) (fun b hb => (hrhi b hb).le) hzr
      rw [hpr] at hz_lt
      rw [hsplit.1, (Sign3.ofReal_eq_neg_iff _).mpr hz_lt]
    · intro z hrz hzhi
      have hz_gt := poly_strictMono_of_deriv_pos_on hder
        (fun a ha => (hrlo a ha).le) (fun b hb => (hzhi b hb).le) hrz
      rw [hpr] at hz_gt
      rw [hsplit.2, (Sign3.ofReal_eq_pos_iff _).mpr hz_gt]
  · have hcond : ¬ (((leftSign == .neg && rightSign == .pos) || (leftSign == .pos && rightSign == .neg)) = true) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      rintro (h1 | h2)
      · exact hsplit h1
      · exact hsplit_imposs h2
    simp only [eq_false hcond, ↓reduceIte]
    intro z hzlo hzhi
    cases hls : leftSign with
    | pos =>
        have hlo_some : ∃ a, lo = some a := by
          cases h : lo with
          | none => have := hleft_inf h; simp [hls] at this
          | some a => exact ⟨a, rfl⟩
        obtain ⟨a, ha⟩ := hlo_some
        have hpa : 0 < P.eval a := (Sign3.ofReal_eq_pos_iff _).mp (by rw [← hleft.2 a ha, hls])
        have haz := poly_strictMono_of_deriv_pos_on hder
          (fun c hc => by rw [ha] at hc; simp at hc; exact hc ▸ le_rfl)
          (fun b hb => (hzhi b hb).le) (hzlo a (ha ▸ rfl))
        have hpz : 0 < P.eval z := hpa.trans haz
        simpa [hls] using (Sign3.ofReal_eq_pos_iff _).mpr hpz
    | zero =>
        have hlo_some : ∃ a, lo = some a := by
          cases h : lo with
          | none => have := hleft_inf h; simp [hls] at this
          | some a => exact ⟨a, rfl⟩
        obtain ⟨a, ha⟩ := hlo_some
        have hpa : P.eval a = 0 := (Sign3.ofReal_eq_zero_iff _).mp (by rw [← hleft.2 a ha, hls])
        have haz := poly_strictMono_of_deriv_pos_on hder
          (fun c hc => by rw [ha] at hc; simp at hc; exact hc ▸ le_rfl)
          (fun b hb => (hzhi b hb).le) (hzlo a (ha ▸ rfl))
        have hpz : 0 < P.eval z := by linarith
        have hrs : rightSign = .pos := by
          cases hr : hi with
          | none => exact hright_inf hr
          | some b =>
              have hab : a < b := hlohi a (ha ▸ rfl) b (hr ▸ rfl)
              have hpb := poly_strictMono_of_deriv_pos_on hder
                (fun c hc => by rw [ha] at hc; simp at hc; exact hc ▸ le_rfl)
                (fun c hc => by rw [hr] at hc; simp at hc; exact hc ▸ le_rfl) hab
              have hpb0 : 0 < P.eval b := by linarith
              rw [hright.2 b hr, (Sign3.ofReal_eq_pos_iff _).mpr hpb0]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrs]
        exact (Sign3.ofReal_eq_pos_iff _).mpr hpz
    | neg =>
        have hrnot : rightSign ≠ .pos := fun hrp => hsplit ⟨hls, hrp⟩
        have hhi_some : ∃ b, hi = some b := by
          cases h : hi with
          | none => exact False.elim (hrnot (hright_inf h))
          | some b => exact ⟨b, rfl⟩
        obtain ⟨b, hb⟩ := hhi_some
        have hpb : P.eval b ≤ 0 := by
          cases hrs : rightSign with
          | neg => exact ((Sign3.ofReal_eq_neg_iff _).mp (by rw [← hright.2 b hb, hrs])).le
          | zero => exact ((Sign3.ofReal_eq_zero_iff _).mp (by rw [← hright.2 b hb, hrs])).le
          | pos => exact (hrnot hrs).elim
        have hzb := poly_strictMono_of_deriv_pos_on hder
          (fun a ha => (hzlo a ha).le)
          (fun c hc => by rw [hb] at hc; simp at hc; exact hc ▸ le_rfl) (hzhi b (hb ▸ rfl))
        have hpz : P.eval z < 0 := lt_of_lt_of_le hzb hpb
        simpa [hls] using (Sign3.ofReal_eq_neg_iff _).mpr hpz

private theorem sign3_mul_neg_inj {a b : Sign3} (h : Sign3.mul .neg a = Sign3.mul .neg b) : a = b := by
  cases a <;> cases b <;> simp_all [Sign3.mul]

private theorem sign3_mul_neg_zero {a : Sign3} (h : Sign3.mul .neg a = .zero) : a = .zero := by
  cases a <;> simp_all [Sign3.mul]

private theorem monotone_interval_insert_valid {P : Polynomial ℝ}
    (hdeg : 1 ≤ P.natDegree) (lo hi : Option ℝ)
    (hlohi : ∀ a ∈ lo, ∀ b ∈ hi, a < b)
    {s_dp leftSign rightSign : Sign3} (hs_dp : s_dp ≠ .zero)
    (hder : ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ hi, z < b) →
      Sign3.ofReal (P.derivative.eval z) = s_dp)
    (hleft : (lo = none → leftSign = (if Even P.natDegree then Sign3.ofReal P.leadingCoeff
        else Sign3.mul .neg (Sign3.ofReal P.leadingCoeff))) ∧
      (∀ a, lo = some a → leftSign = Sign3.ofReal (P.eval a)))
    (hright : (hi = none → rightSign = Sign3.ofReal P.leadingCoeff) ∧
      (∀ b, hi = some b → rightSign = Sign3.ofReal (P.eval b))) :
    if (leftSign == .neg && rightSign == .pos) || (leftSign == .pos && rightSign == .neg) then
      ∃ r : ℝ, (∀ a ∈ lo, a < r) ∧ (∀ b ∈ hi, r < b) ∧
        (∀ z, (∀ a ∈ lo, a < z) → z < r → Sign3.ofReal (P.eval z) = leftSign) ∧
        Sign3.ofReal (P.eval r) = .zero ∧
        (∀ z, r < z → (∀ b ∈ hi, z < b) → Sign3.ofReal (P.eval z) = rightSign)
    else
      let s := if leftSign != .zero then leftSign else rightSign
      ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ hi, z < b) → Sign3.ofReal (P.eval z) = s := by
  cases hs : s_dp with
  | zero => exact (hs_dp hs).elim
  | pos =>
      refine monotone_interval_insert_pos hdeg lo hi hlohi ?_ hleft hright
      intro z h1 h2
      exact (Sign3.ofReal_eq_pos_iff _).mp (by rw [hder z h1 h2, hs])
  | neg =>
      have hdegN : 1 ≤ (-P).natDegree := by simpa using hdeg
      have hderN : ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ hi, z < b) → 0 < (-P).derivative.eval z := by
        intro z h1 h2
        have hdp : P.derivative.eval z < 0 := (Sign3.ofReal_eq_neg_iff _).mp (by rw [hder z h1 h2, hs])
        simpa using hdp
      have hleftN : (lo = none → Sign3.mul .neg leftSign =
          (if Even (-P).natDegree then Sign3.ofReal (-P).leadingCoeff
           else Sign3.mul .neg (Sign3.ofReal (-P).leadingCoeff))) ∧
          (∀ a, lo = some a → Sign3.mul .neg leftSign = Sign3.ofReal ((-P).eval a)) := by
        constructor
        · intro hlo
          rw [hleft.1 hlo, Polynomial.natDegree_neg, Polynomial.leadingCoeff_neg, Sign3.ofReal_neg]
          by_cases hev : Even P.natDegree <;> cases Sign3.ofReal P.leadingCoeff <;> simp [hev, Sign3.mul]
        · intro a ha
          rw [hleft.2 a ha, Polynomial.eval_neg, Sign3.ofReal_neg]
      have hrightN : (hi = none → Sign3.mul .neg rightSign = Sign3.ofReal (-P).leadingCoeff) ∧
          (∀ b, hi = some b → Sign3.mul .neg rightSign = Sign3.ofReal ((-P).eval b)) := by
        constructor
        · intro hi0
          rw [hright.1 hi0, Polynomial.leadingCoeff_neg, Sign3.ofReal_neg]
        · intro b hb
          rw [hright.2 b hb, Polynomial.eval_neg, Sign3.ofReal_neg]
      have hpos := monotone_interval_insert_pos hdegN lo hi hlohi hderN hleftN hrightN
      have hcondEq : ((Sign3.mul .neg leftSign == .neg && Sign3.mul .neg rightSign == .pos) ||
          (Sign3.mul .neg leftSign == .pos && Sign3.mul .neg rightSign == .neg)) =
          ((leftSign == .neg && rightSign == .pos) || (leftSign == .pos && rightSign == .neg)) := by
        cases leftSign <;> cases rightSign <;> decide
      rw [hcondEq] at hpos
      split
      · next hcond =>
          simp only [hcond, ↓reduceIte] at hpos
          obtain ⟨r, hrlo, hrhi, hL, hR0, hR⟩ := hpos
          refine ⟨r, hrlo, hrhi, ?_, ?_, ?_⟩
          · intro z hzlo hzr
            have hz := hL z hzlo hzr
            rw [Polynomial.eval_neg, Sign3.ofReal_neg] at hz
            exact sign3_mul_neg_inj hz
          · rw [Polynomial.eval_neg, Sign3.ofReal_neg] at hR0
            exact sign3_mul_neg_zero hR0
          · intro z hrz hzhi
            have hz := hR z hrz hzhi
            rw [Polynomial.eval_neg, Sign3.ofReal_neg] at hz
            exact sign3_mul_neg_inj hz
      · next hcond =>
          simp only [eq_false hcond, ↓reduceIte] at hpos
          dsimp only at hpos ⊢
          intro z hzlo hzhi
          have hz := hpos z hzlo hzhi
          rw [Polynomial.eval_neg, Sign3.ofReal_neg] at hz
          have hs_eq : (if Sign3.mul .neg leftSign != .zero then Sign3.mul .neg leftSign
              else Sign3.mul .neg rightSign) =
              Sign3.mul .neg (if leftSign != .zero then leftSign else rightSign) := by
            cases leftSign <;> cases rightSign <;> decide
          rw [hs_eq] at hz
          exact sign3_mul_neg_inj hz

private theorem insertPolyFromCompressed_valid_aux
    (idx : Nat) (Q : List (List ℝ)) (P : List ℝ)
    (hP2 : 2 ≤ P.length) (hPne : P ≠ []) (hPlast : P.getLast hPne ≠ 0)
    (degPEven lcPosP : Bool)
    (hEven : degPEven = decide (Even (P.length - 1)))
    (hLcPos : lcPosP = true ↔ 0 < P.getLast hPne) :
    ∀ (keptPts : List ℝ) (lo : Option ℝ)
      (intervals : List (List Sign3 × Sign3)) (points : List (List Sign3 × Sign3))
      (leftSign : Sign3),
      keptPts.Pairwise (· < ·) →
      (∀ a ∈ lo, ∀ x ∈ keptPts, a < x) →
      intervals.length = keptPts.length + 1 →
      points.length = keptPts.length →
      (∀ k (hk : k < intervals.length), ∀ z ∈ cellAtAbove lo keptPts (2 * k),
        intervals[k].1 = Q.map (fun q => Sign3.ofReal (evalPolyRR z q)) ∧
        intervals[k].2 = Sign3.ofReal (evalPolyRR z (derivPolyR P)) ∧
        intervals[k].2 ≠ .zero) →
      (∀ j (hj : j < keptPts.length),
        points[j]?.map Prod.fst = some (Q.map (fun q => Sign3.ofReal (evalPolyRR keptPts[j] q))) ∧
        points[j]?.map Prod.snd = some (Sign3.ofReal (evalPolyRR keptPts[j] P))) →
      (lo = none → leftSign = (let rt := if lcPosP then Sign3.pos else Sign3.neg
          if degPEven then rt else Sign3.mul .neg rt)) →
      (∀ a, lo = some a → leftSign = Sign3.ofReal (evalPolyRR a P)) →
      ValidTableAbove (insertAt idx P Q) lo
        (insertPolyFromCompressed idx (if lcPosP then Sign3.pos else Sign3.neg)
          leftSign intervals points) := by
  intro keptPts
  induction keptPts with
  | nil =>
      intro lo intervals points leftSign hmono hlo hivLen hptLen hivEq _ hleftNone hleftSome
      have h1 : intervals.length = 1 := by simp [hivLen]
      have h0 : points.length = 0 := by simp [hptLen]
      rcases List.length_eq_one_iff.mp h1 with ⟨⟨rowQ, s_dp⟩, rfl⟩
      rcases List.length_eq_zero_iff.mp h0 with rfl
      obtain ⟨hP0, hPdeg, hPlc⟩ := toRealPolyR_natDegree_and_leadingCoeff hPne hPlast
      have hPdeg1 : 1 ≤ (toRealPolyR P).natDegree := by rw [hPdeg]; omega
      have hrt : (if lcPosP then Sign3.pos else Sign3.neg) = Sign3.ofReal (toRealPolyR P).leadingCoeff := by
        rw [hPlc]
        by_cases hpos : 0 < P.getLast hPne
        · have hl : lcPosP = true := hLcPos.mpr hpos
          simp [hl, (Sign3.ofReal_eq_pos_iff _).mpr hpos]
        · have hl : lcPosP = false := Bool.eq_false_iff.mpr (fun ht => hpos (hLcPos.mp ht))
          have hneg : P.getLast hPne < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hPlast
          simp [hl, (Sign3.ofReal_eq_neg_iff _).mpr hneg]
      have hleft' : (lo = none → leftSign = (if Even (toRealPolyR P).natDegree then
            Sign3.ofReal (toRealPolyR P).leadingCoeff
            else Sign3.mul .neg (Sign3.ofReal (toRealPolyR P).leadingCoeff))) ∧
          (∀ a, lo = some a → leftSign = Sign3.ofReal ((toRealPolyR P).eval a)) := by
        constructor
        · intro hlo
          rw [hleftNone hlo, hEven, hPdeg, hrt]
          by_cases he : Even (P.length - 1)
          · simp [he]
          · simp [he]
        · intro a ha; simpa [toRealPolyR_eval] using hleftSome a ha
      have hder : ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ (none : Option ℝ), z < b) →
          Sign3.ofReal ((toRealPolyR P).derivative.eval z) = s_dp := by
        intro z hzlo _
        have hzcell : z ∈ cellAtAbove lo [] 0 := mem_cellAtAbove_zero hzlo (by intro _ h; contradiction)
        have hd := (hivEq 0 (by simp) z hzcell).2.1
        rw [← toRealPolyR_derivPolyR, toRealPolyR_eval]
        exact hd.symm
      have hs_dp_ne : s_dp ≠ .zero :=
        (hivEq 0 (by simp) _ (cellAtAbove_nonempty lo [] hmono hlo (c := 0) (by simp)).choose_spec).2.2
      have hmono_int := monotone_interval_insert_valid hPdeg1 lo none (by intro _ _ _ h; contradiction)
        hs_dp_ne hder hleft' ⟨fun _ => rfl, fun _ h => by contradiction⟩
      simp only [insertPolyFromCompressed]
      by_cases hcond : ((leftSign == .neg && (if lcPosP then Sign3.pos else Sign3.neg) == .pos) ||
          (leftSign == .pos && (if lcPosP then Sign3.pos else Sign3.neg) == .neg)) = true
      · simp only [hcond, ↓reduceIte]
        have hcond' : ((leftSign == .neg && Sign3.ofReal (toRealPolyR P).leadingCoeff == .pos) ||
            (leftSign == .pos && Sign3.ofReal (toRealPolyR P).leadingCoeff == .neg)) = true := by
          simpa [hrt] using hcond
        simp only [hcond', ↓reduceIte] at hmono_int
        obtain ⟨r, hrlo, _, hL, hR0, hR⟩ := hmono_int
        refine ⟨[r], List.pairwise_singleton _ _, fun a ha y hy => by simp at hy; subst y; exact hrlo a ha, rfl, ?_⟩
        intro c hc z hz
        have hQ_z : rowQ = Q.map (fun q => Sign3.ofReal (evalPolyRR z q)) := by
          have hz0 : z ∈ cellAtAbove lo [] 0 := by
            cases lo with
            | none => exact Set.mem_univ z
            | some a =>
                cases c with
                | zero => exact (cellAtAbove_zero_mem_lt hz).1 a rfl
                | succ k =>
                    cases k with
                    | zero => rw [cellAtAbove_cons_one] at hz; simp at hz; subst z; exact hrlo a rfl
                    | succ m =>
                        have hzm : z ∈ cellAtAbove (some r) [] m := by
                          simpa [cellAtAbove_cons_add_two] using hz
                        cases m with
                        | zero => exact (hrlo a rfl).trans ((cellAtAbove_zero_mem_lt hzm).1 r rfl)
                        | succ m' => simp [cellAtAbove] at hzm
          exact (hivEq 0 (by simp) z hz0).1
        rcases (show c = 0 ∨ c = 1 ∨ c = 2 by simp at hc; omega) with rfl | rfl | rfl
        · simp only [List.getElem_cons_zero, map_insertAt]
          rw [hQ_z]
          congr 1
          have hzlt : z < r := (cellAtAbove_zero_mem_lt hz).2 r rfl
          have hzlo : ∀ a ∈ lo, a < z := (cellAtAbove_zero_mem_lt hz).1
          simpa [toRealPolyR_eval] using (hL z hzlo hzlt).symm
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, map_insertAt]
          rw [hQ_z]
          congr 1
          rw [cellAtAbove_cons_one] at hz; simp at hz; subst z
          simpa [toRealPolyR_eval] using hR0.symm
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, map_insertAt]
          rw [hQ_z]
          congr 1
          rw [cellAtAbove_cons_add_two] at hz
          have hrz : r < z := (cellAtAbove_zero_mem_lt hz).1 r rfl
          simpa [toRealPolyR_eval, hrt] using (hR z hrz (by intro _ h; contradiction)).symm
      · simp only [eq_false hcond, ↓reduceIte]
        have hcond' : ¬ (((leftSign == .neg && Sign3.ofReal (toRealPolyR P).leadingCoeff == .pos) ||
            (leftSign == .pos && Sign3.ofReal (toRealPolyR P).leadingCoeff == .neg)) = true) := by
          simpa [hrt] using hcond
        simp only [eq_false hcond', ↓reduceIte] at hmono_int
        refine ⟨[], List.Pairwise.nil, (fun _ _ _ h => by simp at h), rfl, ?_⟩
        intro c hc z hz
        have hc0 : c = 0 := by simp at hc; exact hc
        subst c
        simp only [List.getElem_singleton, map_insertAt]
        have h0 : rowQ = Q.map (fun q => Sign3.ofReal (evalPolyRR z q)) := by
          simpa using (hivEq 0 (by simp) z hz).1
        rw [h0]
        congr 1
        have hzlo := (cellAtAbove_zero_mem_lt hz).1
        simpa [hrt, toRealPolyR_eval] using (hmono_int z hzlo (by intro _ h; contradiction)).symm
  | cons x xs ih =>
      intro lo intervals points leftSign hmono hlo hivLen hptLen hivEq hptEq hleftNone hleftSome
      rcases intervals with _ | ⟨⟨rowQI, s_dp⟩, ivs⟩
      · simp at hivLen
      rcases points with _ | ⟨⟨rowQpt, spPt⟩, pts⟩
      · simp at hptLen
      have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hmono).2
      have hxs_x : ∀ a ∈ some x, ∀ y ∈ xs, a < y := by
        intro a ha y hy; simp at ha; subst a
        exact (List.pairwise_cons.mp hmono).1 y hy
      have hlox : ∀ a ∈ lo, a < x := fun a ha => hlo a ha x (by simp)
      have hivLen' : ivs.length = xs.length + 1 := by simp at hivLen; omega
      have hptLen' : pts.length = xs.length := by simp at hptLen; omega
      have hpt0 := hptEq 0 (by simp)
      have hQpt_eq : rowQpt = Q.map (fun q => Sign3.ofReal (evalPolyRR x q)) := by
        simpa using hpt0.1
      have hright_x : spPt = Sign3.ofReal (evalPolyRR x P) := by
        simpa using hpt0.2
      obtain ⟨ptsTail, htailMono, htailLo, htailLen, htailRow⟩ :=
        ih (some x) ivs pts spPt hxs hxs_x hivLen' hptLen'
          (fun k hk z hz => by
            have hk' : k + 1 < (⟨rowQI, s_dp⟩ :: ivs).length := by simp at hk ⊢; omega
            have hz' : z ∈ cellAtAbove lo (x :: xs) (2 * (k + 1)) := by
              rw [cellAtAbove_even_succ]; exact hz
            exact hivEq (k + 1) hk' z hz')
          (fun j hj => by
            have hj' : j + 1 < (x :: xs).length := by simp at hj ⊢; omega
            simpa using hptEq (j + 1) hj')
          (fun h => by simp at h)
          (fun a ha => by simp at ha; subst a; exact hright_x)
      obtain ⟨hP0, hPdeg, hPlc⟩ := toRealPolyR_natDegree_and_leadingCoeff hPne hPlast
      have hPdeg1 : 1 ≤ (toRealPolyR P).natDegree := by rw [hPdeg]; omega
      have hrt : (if lcPosP then Sign3.pos else Sign3.neg) = Sign3.ofReal (toRealPolyR P).leadingCoeff := by
        rw [hPlc]
        by_cases hpos : 0 < P.getLast hPne
        · have hl : lcPosP = true := hLcPos.mpr hpos
          simp [hl, (Sign3.ofReal_eq_pos_iff _).mpr hpos]
        · have hl : lcPosP = false := Bool.eq_false_iff.mpr (fun ht => hpos (hLcPos.mp ht))
          have hneg : P.getLast hPne < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hPlast
          simp [hl, (Sign3.ofReal_eq_neg_iff _).mpr hneg]
      have hleft' : (lo = none → leftSign = (if Even (toRealPolyR P).natDegree then
            Sign3.ofReal (toRealPolyR P).leadingCoeff
            else Sign3.mul .neg (Sign3.ofReal (toRealPolyR P).leadingCoeff))) ∧
          (∀ a, lo = some a → leftSign = Sign3.ofReal ((toRealPolyR P).eval a)) := by
        constructor
        · intro hlo
          rw [hleftNone hlo, hEven, hPdeg, hrt]
          by_cases he : Even (P.length - 1)
          · simp [he]
          · simp [he]
        · intro a ha; simpa [toRealPolyR_eval] using hleftSome a ha
      have hright' : ((some x = none → spPt = Sign3.ofReal (toRealPolyR P).leadingCoeff) ∧
          (∀ b, some x = some b → spPt = Sign3.ofReal ((toRealPolyR P).eval b))) :=
        ⟨fun h => by simp at h, fun b hb => by simp at hb; subst b; simpa [toRealPolyR_eval] using hright_x⟩
      have hder : ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ some x, z < b) →
          Sign3.ofReal ((toRealPolyR P).derivative.eval z) = s_dp := by
        intro z hzlo hzx
        have hzcell : z ∈ cellAtAbove lo (x :: xs) 0 :=
          mem_cellAtAbove_zero hzlo (fun b hb => by simp at hb; exact hb ▸ hzx x rfl)
        have hd := (hivEq 0 (by simp) z hzcell).2.1
        rw [← toRealPolyR_derivPolyR, toRealPolyR_eval]
        exact hd.symm
      have hs_dp_ne : s_dp ≠ .zero :=
        (hivEq 0 (by simp) _ (cellAtAbove_nonempty lo (x :: xs) hmono hlo (c := 0) (by simp)).choose_spec).2.2
      have hmono_int := monotone_interval_insert_valid hPdeg1 lo (some x)
        (fun a ha b hb => by simp at hb; subst b; exact hlox a ha)
        hs_dp_ne hder hleft' hright'
      simp only [insertPolyFromCompressed]
      by_cases hcond : ((leftSign == .neg && spPt == .pos) || (leftSign == .pos && spPt == .neg)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [hcond, ↓reduceIte] at hmono_int
        obtain ⟨r, hrlo, hrx, hL, hR0, hR⟩ := hmono_int
        have hrx' : r < x := hrx x rfl
        let tailTbl := insertPolyFromCompressed idx (if lcPosP then Sign3.pos else Sign3.neg) spPt ivs pts
        refine ⟨r :: x :: ptsTail,
          List.pairwise_cons.mpr ⟨fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hrx'
            · exact hrx'.trans (htailLo x rfl y hy),
            List.pairwise_cons.mpr ⟨htailLo x rfl, htailMono⟩⟩,
          fun a ha y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hrlo a ha
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact hlox a ha
              · exact (hlox a ha).trans (htailLo x rfl y hy),
          by simp only [List.length_cons, List.length_nil, List.length_append, htailLen]; omega,
          ?_⟩
        intro c hc z hz
        have hQI_z : ∀ hz0 : z ∈ cellAtAbove lo (x :: xs) 0,
            rowQI = Q.map (fun q => Sign3.ofReal (evalPolyRR z q)) :=
          fun hz0 => (hivEq 0 (by simp) z hz0).1
        rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ 4 ≤ c by omega) with
          rfl | rfl | rfl | rfl | hc4
        · have hzlo : ∀ a ∈ lo, a < z := (cellAtAbove_zero_mem_lt hz).1
          have hzr : z < r := (cellAtAbove_zero_mem_lt hz).2 r rfl
          have hzx : z < x := hzr.trans hrx'
          have hz0 : z ∈ cellAtAbove lo (x :: xs) 0 :=
            mem_cellAtAbove_zero hzlo (fun b hb => by simp at hb; exact hb ▸ hzx)
          simp only [List.cons_append, List.getElem_cons_zero, map_insertAt]
          rw [hQI_z hz0]
          congr 1
          simpa [toRealPolyR_eval] using (hL z hzlo hzr).symm
        · rw [cellAtAbove_cons_one] at hz; simp at hz; subst z
          have hz0 : r ∈ cellAtAbove lo (x :: xs) 0 :=
            mem_cellAtAbove_zero hrlo (fun b hb => by simp at hb; exact hb ▸ hrx')
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, map_insertAt]
          rw [hQI_z hz0]
          congr 1
          simpa [toRealPolyR_eval] using hR0.symm
        · rw [cellAtAbove_cons_add_two] at hz
          have hrz : r < z := (cellAtAbove_zero_mem_lt hz).1 r rfl
          have hzx : z < x := (cellAtAbove_zero_mem_lt hz).2 x rfl
          have hzlo : ∀ a ∈ lo, a < z := fun a ha => (hrlo a ha).trans hrz
          have hz0 : z ∈ cellAtAbove lo (x :: xs) 0 :=
            mem_cellAtAbove_zero hzlo (fun b hb => by simp at hb; exact hb ▸ hzx)
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, map_insertAt]
          rw [hQI_z hz0]
          congr 1
          simpa [toRealPolyR_eval] using (hR z hrz (fun b hb => by simp at hb; exact hb ▸ hzx)).symm
        · rw [cellAtAbove_cons_add_two, cellAtAbove_cons_one] at hz
          simp at hz; subst z
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, map_insertAt]
          rw [hQpt_eq, hright_x]
        · obtain ⟨k, rfl⟩ : ∃ k, c = k + 4 := ⟨c - 4, by omega⟩
          have hz' : z ∈ cellAtAbove (some x) ptsTail k := by
            have hk4 : k + 4 = (k + 2) + 2 := by omega
            rw [hk4, cellAtAbove_cons_add_two, cellAtAbove_cons_add_two] at hz
            exact hz
          have hk_len : k < tailTbl.length := by simp [tailTbl] at hc ⊢; omega
          have hget : ([insertAt idx leftSign rowQI, insertAt idx .zero rowQI,
              insertAt idx spPt rowQI, insertAt idx spPt rowQpt] ++ tailTbl)[k + 4] =
              tailTbl[k] := by simp
          rw [hget]
          exact htailRow k hk_len z hz'
      · simp only [eq_false hcond, ↓reduceIte]
        simp only [eq_false hcond, ↓reduceIte] at hmono_int
        let tailTbl := insertPolyFromCompressed idx (if lcPosP then Sign3.pos else Sign3.neg) spPt ivs pts
        refine ⟨x :: ptsTail,
          List.pairwise_cons.mpr ⟨htailLo x rfl, htailMono⟩,
          fun a ha y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hlox a ha
            · exact (hlox a ha).trans (htailLo x rfl y hy),
          by simp only [List.length_cons, List.length_nil, List.length_append, htailLen]; omega,
          ?_⟩
        intro c hc z hz
        rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
        · have hzlo : ∀ a ∈ lo, a < z := (cellAtAbove_zero_mem_lt hz).1
          have hzx : z < x := (cellAtAbove_zero_mem_lt hz).2 x rfl
          have hz0 : z ∈ cellAtAbove lo (x :: xs) 0 :=
            mem_cellAtAbove_zero hzlo (fun b hb => by simp at hb; exact hb ▸ hzx)
          simp only [List.cons_append, List.getElem_cons_zero, map_insertAt]
          have h0 := (hivEq 0 (by simp) z hz0).1
          simp only [List.getElem_cons_zero] at h0
          rw [h0]
          congr 1
          simpa [toRealPolyR_eval] using (hmono_int z hzlo (fun b hb => by simp at hb; exact hb ▸ hzx)).symm
        · rw [cellAtAbove_cons_one] at hz; simp at hz; subst z
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, map_insertAt]
          rw [hQpt_eq, hright_x]
        · obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
          have hz' : z ∈ cellAtAbove (some x) ptsTail k := by
            rw [cellAtAbove_cons_add_two] at hz; exact hz
          have hk_len : k < tailTbl.length := by simp [tailTbl] at hc ⊢; omega
          have hget : ([insertAt idx (if leftSign != .zero then leftSign else spPt) rowQI,
              insertAt idx spPt rowQpt] ++ tailTbl)[k + 2] = tailTbl[k] := by simp
          rw [hget]
          exact htailRow k hk_len z hz'

/-- Master soundness theorem for one lifting step `splitInsertTable` over `List ℝ`. -/
theorem splitInsertTable_validR
    (idx : Nat) (L Q S : List (List ℝ)) (P : List ℝ)
    (hP2 : 2 ≤ P.length) (hPne : P ≠ []) (hPlast : P.getLast hPne ≠ 0)
    (degPEven lcPosP : Bool)
    (hEven : degPEven = decide (Even (P.length - 1)))
    (hLcPos : lcPosP = true ↔ 0 < P.getLast hPne)
    (hQS : ∀ q ∈ Q, q ∈ S)
    (hDpS : derivPolyR P ∈ S ∨ ∃ s_dp : Sign3, ∀ z, Sign3.ofReal (evalPolyRR z (derivPolyR P)) = s_dp)
    (projQ : List Sign3 → List Sign3) (projDp : List Sign3 → Sign3)
    (projS : List Sign3 → List Sign3) (evalPAtRoot : Nat → List Sign3 → Sign3)
    (hQ : ∀ z row, row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      projQ row = Q.map (fun q => Sign3.ofReal (evalPolyRR z q)))
    (hDp : ∀ z row, row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      projDp row = Sign3.ofReal (evalPolyRR z (derivPolyR P)))
    (hS : ∀ z row, row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      projS row = S.map (fun g => Sign3.ofReal (evalPolyRR z g)))
    (hEvalP : ∀ z row j (hj : j < (projS row).length),
      row = L.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
      (projS row)[j] = .zero →
      evalPAtRoot j row = Sign3.ofReal (evalPolyRR z P))
    {tbl' : SignTable} (hvalid : ValidSignTableR L tbl') :
    ValidSignTableR (insertAt idx P Q)
      (splitInsertTable idx degPEven lcPosP projQ projDp projS evalPAtRoot tbl') := by
  obtain ⟨pts, hpts, hlen, hrow⟩ := hvalid
  obtain ⟨hP0, hPdeg, _⟩ := toRealPolyR_natDegree_and_leadingCoeff hPne hPlast
  have hPdeg1 : 1 ≤ (toRealPolyR P).natDegree := by rw [hPdeg]; omega
  obtain ⟨hd0, _, _⟩ := deriv_tail_signs_of_natDegree_pos hPdeg1
  have hdp0 : toRealPolyR (derivPolyR P) ≠ 0 := by rwa [toRealPolyR_derivPolyR]
  have hvt : ValidTableForCompress L Q (derivPolyR P) projQ projDp none tbl' := by
    refine ⟨pts, hpts, (fun _ h => nomatch h), hlen, ?_, ?_, ?_⟩
    · intro _ z hz
      exact hQ z tbl'[0] (hrow 0 (by omega) z hz)
    · intro _ z hz
      exact hDp z tbl'[0] (hrow 0 (by omega) z hz)
    · intro c hc z hz
      exact hrow (c + 1) hc z hz
  obtain ⟨keptPts, hkMono, hkLo, hivLen, hptLen, hivEq, hptEq⟩ :=
    compressTable_valid_aux L Q S P (derivPolyR P) hdp0 hQS hDpS
      projQ projDp projS evalPAtRoot hQ hDp hS hEvalP tbl' none hvt
  obtain ⟨outPts, hoMono, _, hoLen, hoRow⟩ :=
    insertPolyFromCompressed_valid_aux idx Q P hP2 hPne hPlast degPEven lcPosP
      hEven hLcPos keptPts none
      (compressTable projQ projDp projS evalPAtRoot tbl').intervals
      (compressTable projQ projDp projS evalPAtRoot tbl').points
      (let rt := if lcPosP then Sign3.pos else Sign3.neg
       if degPEven then rt else Sign3.mul .neg rt)
      hkMono hkLo hivLen hptLen hivEq hptEq (fun _ => rfl) (fun _ h => by contradiction)
  exact ⟨outPts, hoMono, hoLen, hoRow⟩

/-! ## Computable Cohen–Hörmander 1D Algorithm (`hormanderNonConst`) -/

def dedupList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let tail := dedupList xs
      if x ∈ tail then tail else x :: tail

theorem mem_dedupList {α : Type*} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons a as ih =>
      simp only [dedupList]
      split
      · next h =>
          simp only [List.mem_cons]
          constructor
          · intro hx; exact Or.inr (ih.mp hx)
          · rintro (rfl | hx)
            · exact h
            · exact ih.mpr hx
      · next h =>
          simp only [List.mem_cons, ih]

def maxPolyLen {α : Type*} (L : List (List α)) : Nat :=
  L.foldl (fun acc p => max acc p.length) 0

def countPolyLen {α : Type*} (m : Nat) (L : List (List α)) : Nat :=
  (L.filter (fun p => p.length == m)).length

private theorem maxPolyLen_aux {α : Type*} (L : List (List α)) (acc : Nat) :
    (∀ q ∈ L, q.length ≤ List.foldl (fun a r => max a r.length) acc L) ∧
    acc ≤ List.foldl (fun a r => max a r.length) acc L := by
  induction L generalizing acc with
  | nil => simp
  | cons a as ih =>
      have ih' := ih (max acc a.length)
      constructor
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simp only [List.foldl_cons]
          exact le_trans (le_max_right acc q.length) ih'.2
        · simp only [List.foldl_cons]
          exact ih'.1 q hq
      · simp only [List.foldl_cons]
        exact le_trans (le_max_left acc a.length) ih'.2

theorem length_le_maxPolyLen_of_mem {α : Type*} {L : List (List α)} {p : List α}
    (hp : p ∈ L) : p.length ≤ maxPolyLen L :=
  (maxPolyLen_aux L 0).1 p hp

theorem maxPolyLen_le_of_forall {α : Type*} {L : List (List α)} {m : Nat}
    (h : ∀ p ∈ L, p.length ≤ m) : maxPolyLen L ≤ m := by
  have hgen : ∀ (xs : List (List α)) (acc : Nat), acc ≤ m → (∀ p ∈ xs, p.length ≤ m) →
      List.foldl (fun a p => max a p.length) acc xs ≤ m := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons a as ih =>
        intro acc hacc hall
        apply ih (max acc a.length) (max_le hacc (hall a (by simp)))
        exact fun p hp => hall p (List.mem_cons_of_mem _ hp)
  exact hgen L 0 (Nat.zero_le m) h

theorem exists_mem_length_eq_maxPolyLen {α : Type*} {L : List (List α)} (hne : L ≠ []) :
    ∃ p ∈ L, p.length = maxPolyLen L := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
      by_cases has : as = []
      · subst as; exact ⟨a, by simp, by simp [maxPolyLen]⟩
      · obtain ⟨b, hb, hblen⟩ := ih has
        by_cases hcmp : b.length ≤ a.length
        · refine ⟨a, by simp, le_antisymm (length_le_maxPolyLen_of_mem (by simp)) ?_⟩
          apply maxPolyLen_le_of_forall
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact le_rfl
          · exact (length_le_maxPolyLen_of_mem hp).trans (hblen ▸ hcmp)
        · refine ⟨b, List.mem_cons_of_mem _ hb,
            le_antisymm (length_le_maxPolyLen_of_mem (List.mem_cons_of_mem _ hb)) ?_⟩
          apply maxPolyLen_le_of_forall
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · omega
          · exact (length_le_maxPolyLen_of_mem hp).trans (le_of_eq hblen.symm)

def pickMaxLenAux {α : Type*} (m idx : Nat) : List (List α) → Option (Nat × List α)
  | [] => none
  | p :: ps => if p.length == m then some (idx, p) else pickMaxLenAux m (idx + 1) ps

def pickMaxLen {α : Type*} (L : List (List α)) : Nat × List α × List (List α) :=
  let m := maxPolyLen L
  match pickMaxLenAux m 0 L with
  | some (idx, p) => (idx, p, L.eraseIdx idx)
  | none => (0, [], L)

private theorem pickMaxLenAux_some {α : Type*} {m idx k : Nat} {L : List (List α)} {p : List α}
    (h : pickMaxLenAux m idx L = some (k, p)) :
    idx ≤ k ∧ L[k - idx]? = some p ∧ p.length = m := by
  induction L generalizing idx with
  | nil => simp [pickMaxLenAux] at h
  | cons a as ih =>
      simp only [pickMaxLenAux] at h
      by_cases ha : a.length == m
      · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨le_rfl, by simp, beq_iff_eq.mp ha⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hle, hget, hlen⟩ := ih h
        refine ⟨by omega, ?_, hlen⟩
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget

private theorem pickMaxLenAux_ne_none {α : Type*} {m idx : Nat} {L : List (List α)}
    (h : ∃ p ∈ L, p.length = m) : pickMaxLenAux m idx L ≠ none := by
  induction L generalizing idx with
  | nil => obtain ⟨p, hp, _⟩ := h; simp at hp
  | cons a as ih =>
      simp only [pickMaxLenAux]
      by_cases ha : a.length == m
      · simp [ha]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        apply ih
        obtain ⟨p, hp, hlen⟩ := h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (ha (beq_iff_eq.mpr hlen)).elim
        · exact ⟨p, hp, hlen⟩

theorem pickMaxLen_spec {α : Type*} {L : List (List α)} (hne : L ≠ []) :
    let res := pickMaxLen L
    ∃ (hidx : res.1 < L.length),
      res.2.1 = L[res.1] ∧ res.2.1.length = maxPolyLen L ∧ res.2.2 = L.eraseIdx res.1 := by
  have hex := exists_mem_length_eq_maxPolyLen hne
  have hne_aux := pickMaxLenAux_ne_none (idx := 0) hex
  cases h : pickMaxLenAux (maxPolyLen L) 0 L with
  | none => exact (hne_aux h).elim
  | some kp =>
      obtain ⟨idx, p⟩ := kp
      obtain ⟨_, hget, hlen⟩ := pickMaxLenAux_some h
      simp only [Nat.sub_zero] at hget
      obtain ⟨hk, hget'⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [pickMaxLen, h]
      exact ⟨hk, hget'.symm, hlen, trivial⟩

def lookupPolyIdxAux : List (List ℚ) → List ℚ → Nat → Option Nat
  | [], _, _ => none
  | a :: as, p, k => if a == p then some k else lookupPolyIdxAux as p (k + 1)

def lookupSign (L : List (List ℚ)) (row : List Sign3) (p : List ℚ) : Sign3 :=
  if p.length < 2 then Sign3.ofRat (p.headD 0)
  else
    match lookupPolyIdxAux L p 0 with
    | some k => row.getD k .zero
    | none => .zero

private theorem lookupPolyIdxAux_some {L : List (List ℚ)} {p : List ℚ} {k j : Nat}
    (h : lookupPolyIdxAux L p k = some j) :
    k ≤ j ∧ L[j - k]? = some p := by
  induction L generalizing k with
  | nil => simp [lookupPolyIdxAux] at h
  | cons a as ih =>
      simp only [lookupPolyIdxAux] at h
      by_cases ha : a == p
      · simp only [ha, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨le_rfl, by simp [beq_iff_eq.mp ha]⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hle, hget⟩ := ih h
        refine ⟨by omega, ?_⟩
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget

private theorem lookupPolyIdxAux_ne_none {L : List (List ℚ)} {p : List ℚ} {k : Nat}
    (hp : p ∈ L) : lookupPolyIdxAux L p k ≠ none := by
  induction L generalizing k with
  | nil => simp at hp
  | cons a as ih =>
      simp only [lookupPolyIdxAux]
      by_cases ha : a == p
      · simp [ha]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        apply ih
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (ha (beq_iff_eq.mpr rfl)).elim
        · exact hp

theorem lookupSign_eq_of_row {L : List (List ℚ)} {row : List Sign3} {z : ℝ}
    (hrow : row = L.map (fun f => Sign3.ofReal (evalPolyR z f)))
    {p : List ℚ} (_htrim : trimPolyQ p = p) (hp : 2 ≤ p.length → p ∈ L) :
    lookupSign L row p = Sign3.ofReal (evalPolyR z p) := by
  unfold lookupSign
  split
  · next hlt =>
      cases p with
      | nil => simp; rfl
      | cons a as =>
          cases as with
          | nil => simp
          | cons b bs => simp at hlt
  · next hge =>
      have hp2 : 2 ≤ p.length := Nat.le_of_not_lt hge
      have hmem := hp hp2
      have hne := lookupPolyIdxAux_ne_none (k := 0) hmem
      cases h : lookupPolyIdxAux L p 0 with
      | none => exact (hne h).elim
      | some k =>
          obtain ⟨_, hget⟩ := lookupPolyIdxAux_some h
          simp only [Nat.sub_zero] at hget
          obtain ⟨hk0, hget0⟩ := List.getElem?_eq_some_iff.mp hget
          have hgetR : row[k]? = some (Sign3.ofReal (evalPolyR z p)) := by
            rw [hrow, List.getElem?_map, hget]
            rfl
          simp [List.getD_eq_getElem?_getD, hgetR]

private theorem countPolyLen_eraseIdx_eq {α : Type*} (m : Nat) (L : List (List α)) {idx : Nat}
    (hidx : idx < L.length) (hlen : L[idx].length = m) :
    countPolyLen m (L.eraseIdx idx) + 1 = countPolyLen m L := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a as ih =>
      cases idx with
      | zero =>
          simp only [List.getElem_cons_zero] at hlen
          simp only [List.eraseIdx_zero, List.tail_cons, countPolyLen, List.filter_cons, hlen,
            beq_self_eq_true, ↓reduceIte, List.length_cons]
      | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
          simp only [List.getElem_cons_succ] at hlen
          have ih' := ih hidx hlen
          simp only [List.eraseIdx_cons_succ, countPolyLen, List.filter_cons] at ih' ⊢
          by_cases ha : a.length == m
          · simp only [ha, ↓reduceIte, List.length_cons] at ih' ⊢
            omega
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
            exact ih'

private theorem countPolyLen_append {α : Type*} (m : Nat) (xs ys : List (List α)) :
    countPolyLen m (xs ++ ys) = countPolyLen m xs + countPolyLen m ys := by
  simp [countPolyLen, List.filter_append]

private theorem countPolyLen_eq_zero_of_lt {α : Type*} {m : Nat} {xs : List (List α)}
    (h : ∀ p ∈ xs, p.length < m) : countPolyLen m xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      have hlt : a.length < m := h a (by simp)
      have hne : (a.length == m) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      simp only [countPolyLen, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem derivPolyQ_length_lt_of_length {p : List ℚ} (h : 2 ≤ p.length) :
    (derivPolyQ p).length < p.length := by
  cases p with
  | nil => simp at h
  | cons a as =>
      simp only [derivPolyQ]
      have hle := trimPolyQ_length_le (derivPolyAuxQ 1 as)
      rw [derivPolyAuxQ_length] at hle
      simp only [List.length_cons]
      omega

private theorem derivPolyAuxQ_getLast_ne_zero {k : Nat} (hk : 1 ≤ k) :
    ∀ {p : List ℚ} (h : p ≠ []), p.getLast h ≠ 0 →
      (derivPolyAuxQ k p).getLast (by
        intro he
        have hlen : (derivPolyAuxQ k p).length = 0 := by simp [he]
        rw [derivPolyAuxQ_length] at hlen
        exact h (List.eq_nil_of_length_eq_zero hlen)) ≠ 0
  | [], h, _ => absurd rfl h
  | [a], _, ha => by
      have ha' : a ≠ 0 := by simpa using ha
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      simpa [derivPolyAuxQ] using mul_ne_zero hk0 ha'
  | a :: b :: bs, _, hlast => by
      have hne : b :: bs ≠ [] := by simp
      have hlast' : (b :: bs).getLast hne ≠ 0 := by
        simpa [List.getLast_cons hne] using hlast
      have ih := derivPolyAuxQ_getLast_ne_zero (by omega : 1 ≤ k + 1) hne hlast'
      have hd_ne : derivPolyAuxQ (k + 1) (b :: bs) ≠ [] := by
        intro he
        have hlen := derivPolyAuxQ_length (k + 1) (b :: bs)
        rw [he] at hlen
        simp at hlen
      have hcons : derivPolyAuxQ k (a :: b :: bs) =
          (k : ℚ) * a :: derivPolyAuxQ (k + 1) (b :: bs) := rfl
      simpa only [hcons, List.getLast_cons hd_ne] using ih

private theorem map_ratCast_derivPolyAuxQ (k : Nat) (p : List ℚ) :
    (derivPolyAuxQ k p).map (Rat.cast : ℚ → ℝ) = derivPolyAuxR k (p.map (Rat.cast : ℚ → ℝ)) := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih => simp [derivPolyAuxQ, derivPolyAuxR, ih (k + 1)]

private theorem derivPolyR_map_ratCast_eq_of_trimmed {p : List ℚ}
    (htrim : trimPolyQ p = p) :
    derivPolyR (p.map (Rat.cast : ℚ → ℝ)) = (derivPolyQ p).map (Rat.cast : ℚ → ℝ) := by
  cases p with
  | nil => rfl
  | cons a as =>
      cases as with
      | nil => simp [derivPolyR, derivPolyQ, derivPolyAuxQ, derivPolyAuxR, trimPolyQ]
      | cons b bs =>
          have hne : a :: b :: bs ≠ [] := by simp
          have hne_as : b :: bs ≠ [] := by simp
          have hlast : (a :: b :: bs).getLast hne ≠ 0 := by
            have := trimPolyQ_ne_nil_getLast (p := a :: b :: bs) (by rw [htrim]; exact hne)
            simpa [htrim] using this
          have hlast_as : (b :: bs).getLast hne_as ≠ 0 := by
            simpa [List.getLast_cons hne_as] using hlast
          have hdl := derivPolyAuxQ_getLast_ne_zero (k := 1) (by omega) hne_as hlast_as
          have htrim_d : trimPolyQ (derivPolyAuxQ 1 (b :: bs)) = derivPolyAuxQ 1 (b :: bs) :=
            trimPolyQ_eq_self_of_getLast_ne_zero _ hdl
          simp only [derivPolyQ, htrim_d, List.map_cons, derivPolyR]
          exact (map_ratCast_derivPolyAuxQ 1 (b :: bs)).symm

def isLcPosQ (p : List ℚ) : Bool :=
  decide (0 < (trimPolyQ p).getLast?.getD 0)

def evalPAtRootQ (S L' : List (List ℚ)) (p : List ℚ) (j : Nat) (row : List Sign3) : Sign3 :=
  match S[j]? with
  | none => .zero
  | some g =>
      match (trimPolyQ g).getLast? with
      | none => .zero
      | some lc =>
          let rem := signedPseudoRemQ p g
          let lcSign := Sign3.ofRat lc
          (lcSign.pow rem.2).mul (lookupSign L' row rem.1)

private theorem evalPAtRootQ_eq {S L' : List (List ℚ)} {p : List ℚ} {j : Nat} {row : List Sign3}
    {g : List ℚ} (hget : S[j]? = some g) (hne : trimPolyQ g ≠ []) :
    evalPAtRootQ S L' p j row =
      ((Sign3.ofRat ((trimPolyQ g).getLast hne)).pow (signedPseudoRemQ p g).2).mul
        (lookupSign L' row (signedPseudoRemQ p g).1) := by
  simp only [evalPAtRootQ, hget, List.getLast?_eq_getLast_of_ne_nil hne]

/-- Computable Cohen–Hörmander 1D sign table for trimmed nonconstant polynomials (`length ≥ 2`). -/
def hormanderNonConst (L : List (List ℚ)) : SignTable :=
  if hnil : L = [] then
    [[]]
  else
    let m := maxPolyLen L
    if hm : m < 2 then
      [List.replicate L.length .zero]
    else
      let pick := pickMaxLen L
      let idx := pick.1
      let p := pick.2.1
      let Q := pick.2.2
      let dp := derivPolyQ p
      let dpList := if 2 ≤ dp.length then [dp] else []
      let S := Q ++ dpList
      let remDp := if 2 ≤ dp.length then [(signedPseudoRemQ p dp).1] else []
      let remsQ := Q.filterMap (fun q =>
        if 2 ≤ (trimPolyQ q).length then some (signedPseudoRemQ p q).1 else none)
      let R_nc := dedupList ((remDp ++ remsQ).filter (fun r => 2 ≤ r.length))
      let L' := S ++ R_nc
      let tbl' := hormanderNonConst L'
      let degPEven := decide (Even (p.length - 1))
      let lcPosP := isLcPosQ p
      let projQ (row : List Sign3) : List Sign3 := Q.map (lookupSign L' row)
      let projDp (row : List Sign3) : Sign3 :=
        if 2 ≤ dp.length then lookupSign L' row dp
        else Sign3.ofRat (dp.headD 0)
      let projS (row : List Sign3) : List Sign3 := S.map (lookupSign L' row)
      let evalP := evalPAtRootQ S L' p
      splitInsertTable idx degPEven lcPosP projQ projDp projS evalP tbl'
termination_by (maxPolyLen L, countPolyLen (maxPolyLen L) L)
decreasing_by
  have hspec := pickMaxLen_spec hnil
  set pick := pickMaxLen L
  set m := maxPolyLen L
  have hidx : pick.1 < L.length := hspec.1
  have hp_eq : pick.2.1 = L[pick.1] := hspec.2.1
  have hp_len : pick.2.1.length = m := hspec.2.2.1
  have hQ_eq : pick.2.2 = L.eraseIdx pick.1 := hspec.2.2.2
  have hm2 : 2 ≤ m := Nat.le_of_not_lt hm
  have hdp_lt : (derivPolyQ pick.2.1).length < m := by
    rw [← hp_len]
    exact derivPolyQ_length_lt_of_length (hp_len.symm ▸ hm2)
  set dp := derivPolyQ pick.2.1
  set dpList := if 2 ≤ dp.length then [dp] else []
  set remDp := if 2 ≤ dp.length then [(signedPseudoRemQ pick.2.1 dp).1] else []
  set remsQ := pick.2.2.filterMap (fun q =>
    if 2 ≤ (trimPolyQ q).length then some (signedPseudoRemQ pick.2.1 q).1 else none)
  set R_nc := dedupList ((remDp ++ remsQ).filter (fun r => 2 ≤ r.length))
  set extra := dpList ++ R_nc
  have hextra_lt : ∀ r ∈ extra, r.length < m := by
    intro r hr
    rcases List.mem_append.mp hr with hr_dp | hr_rem
    · dsimp only [dpList] at hr_dp
      split at hr_dp
      · simp only [List.mem_singleton] at hr_dp; subst r; exact hdp_lt
      · simp at hr_dp
    · have hr' : r ∈ (remDp ++ remsQ).filter (fun r => 2 ≤ r.length) := mem_dedupList.mp hr_rem
      have hr'' : r ∈ remDp ∨ r ∈ remsQ := List.mem_append.mp (List.mem_filter.mp hr').1
      rcases hr'' with hrdp | hrq
      · dsimp only [remDp] at hrdp
        split at hrdp
        · next h2 =>
            simp only [List.mem_singleton] at hrdp
            subst r
            have hdp_trim : trimPolyQ dp = dp := derivPolyQ_trimmed _
            have hrem := signedPseudoRemQ_trimmed_len_lt (p := pick.2.1) (q := dp)
              (by simpa [hdp_trim] using h2)
            dsimp only at hrem
            rw [signedPseudoRemQ_trimmed, hdp_trim] at hrem
            rcases hrem with he | hlt
            · rw [he]; simp; omega
            · exact hlt.trans hdp_lt
        · simp at hrdp
      · simp only [remsQ, List.mem_filterMap] at hrq
        obtain ⟨q, hqQ, hqsome⟩ := hrq
        split at hqsome
        · next hq2 =>
            simp only [Option.some.injEq] at hqsome
            subst r
            have hrem := signedPseudoRemQ_trimmed_len_lt (p := pick.2.1) (q := q) hq2
            dsimp only at hrem
            rw [signedPseudoRemQ_trimmed] at hrem
            have hqL : q ∈ L := by
              rw [hQ_eq] at hqQ
              exact List.mem_of_mem_eraseIdx hqQ
            have hqlen : q.length ≤ m := length_le_maxPolyLen_of_mem hqL
            have hqtlen : (trimPolyQ q).length ≤ q.length := trimPolyQ_length_le q
            rcases hrem with he | hlt
            · rw [he]; simp; omega
            · exact lt_of_lt_of_le hlt (hqlen.trans' hqtlen)
        · contradiction
  have hQ_le : ∀ q ∈ pick.2.2, q.length ≤ m := fun q hq => by
    rw [hQ_eq] at hq
    exact length_le_maxPolyLen_of_mem (List.mem_of_mem_eraseIdx hq)
  have hL'_le : maxPolyLen ((pick.2.2 ++ dpList) ++ R_nc) ≤ m := by
    rw [List.append_assoc]
    apply maxPolyLen_le_of_forall
    intro r hr
    rcases List.mem_append.mp hr with hq | he
    · exact hQ_le r hq
    · exact (hextra_lt r he).le
  change Prod.Lex (· < ·) (· < ·)
    (maxPolyLen ((pick.2.2 ++ dpList) ++ R_nc),
      countPolyLen (maxPolyLen ((pick.2.2 ++ dpList) ++ R_nc)) ((pick.2.2 ++ dpList) ++ R_nc))
    (m, countPolyLen m L)
  by_cases hlt : maxPolyLen ((pick.2.2 ++ dpList) ++ R_nc) < m
  · exact Prod.Lex.left _ _ hlt
  · have heq : maxPolyLen ((pick.2.2 ++ dpList) ++ R_nc) = m := Nat.le_antisymm hL'_le (Nat.le_of_not_lt hlt)
    have hcnt : countPolyLen m ((pick.2.2 ++ dpList) ++ R_nc) < countPolyLen m L := by
      rw [List.append_assoc, countPolyLen_append, countPolyLen_eq_zero_of_lt hextra_lt, Nat.add_zero]
      have hc := countPolyLen_eraseIdx_eq m L hidx (by rw [← hp_eq, hp_len])
      rw [← hQ_eq] at hc
      omega
    change Prod.Lex (· < ·) (· < ·)
      (maxPolyLen ((pick.2.2 ++ dpList) ++ R_nc),
        countPolyLen (maxPolyLen ((pick.2.2 ++ dpList) ++ R_nc)) ((pick.2.2 ++ dpList) ++ R_nc))
      (m, countPolyLen m L)
    rw [heq]
    exact Prod.Lex.right m hcnt

private theorem map_eraseIdx {α β : Type*} (f : α → β) :
    ∀ (xs : List α) (i : Nat), (xs.eraseIdx i).map f = (xs.map f).eraseIdx i
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: as, i + 1 => by simp [map_eraseIdx f as i]

private theorem lookupSign_eq_of_row_R {L : List (List ℚ)} {row : List Sign3} {z : ℝ}
    (hrow : row = (L.map (List.map (Rat.cast : ℚ → ℝ))).map (fun f => Sign3.ofReal (evalPolyRR z f)))
    {p : List ℚ} (htrim : trimPolyQ p = p) (hp : 2 ≤ p.length → p ∈ L) :
    lookupSign L row p = Sign3.ofReal (evalPolyRR z (p.map (Rat.cast : ℚ → ℝ))) := by
  rw [← evalPolyR_eq_evalPolyRR]
  apply lookupSign_eq_of_row _ htrim hp
  simpa [List.map_map, Function.comp_def, evalPolyR_eq_evalPolyRR] using hrow

private theorem getLast_map_ratCast {p : List ℚ} (h : p ≠ []) :
    (p.map (Rat.cast : ℚ → ℝ)).getLast (by simpa using h) = (p.getLast h : ℝ) := by
  induction p with
  | nil => exact (h rfl).elim
  | cons a as ih =>
      cases as with
      | nil => simp
      | cons b bs =>
          have hne : b :: bs ≠ [] := by simp
          simp only [List.map_cons]
          rw [List.getLast_cons hne, List.getLast_cons (by simp)]
          exact ih hne

private theorem hormanderNonConst_valid_aux :
    ∀ (L : List (List ℚ)),
      (∀ p ∈ L, trimPolyQ p = p ∧ 2 ≤ p.length) →
      ValidSignTable L (hormanderNonConst L) := by
  intro L
  induction hn : (maxPolyLen L, countPolyLen (maxPolyLen L) L) using
      WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf generalizing L with
  | h pair ih =>
      intro hL
      by_cases hnil : L = []
      · subst L
        simp only [hormanderNonConst, ↓reduceDIte]
        exact ⟨[], List.Pairwise.nil, rfl, fun c hc _ _ => by
          have hc0 : c = 0 := by simp at hc; exact hc
          subst c; rfl⟩
      · have hex := exists_mem_length_eq_maxPolyLen hnil
        obtain ⟨p0, hp0, _⟩ := hex
        have hm2 : ¬ maxPolyLen L < 2 := by
          have h2 := (hL p0 hp0).2
          have := length_le_maxPolyLen_of_mem hp0
          omega
        conv in hormanderNonConst L => rw [hormanderNonConst]
        simp only [hnil, ↓reduceDIte, hm2]
        have hspec := pickMaxLen_spec hnil
        set pick := pickMaxLen L
        set idx := pick.1
        set p := pick.2.1
        set Q := pick.2.2
        have hidx : idx < L.length := hspec.1
        have hp_eq : p = L[idx] := hspec.2.1
        have hp_mem : p ∈ L := by rw [hp_eq]; exact List.getElem_mem hidx
        have hp_trim : trimPolyQ p = p := (hL p hp_mem).1
        have hp_len2 : 2 ≤ p.length := (hL p hp_mem).2
        have hQ_eq : Q = L.eraseIdx idx := hspec.2.2.2
        have hQ_prop : ∀ q ∈ Q, trimPolyQ q = q ∧ 2 ≤ q.length := fun q hq => by
          rw [hQ_eq] at hq
          exact hL q (List.mem_of_mem_eraseIdx hq)
        set dp := derivPolyQ p
        set dpList := if 2 ≤ dp.length then [dp] else []
        set S := Q ++ dpList
        set remDp := if 2 ≤ dp.length then [(signedPseudoRemQ p dp).1] else []
        set remsQ := Q.filterMap (fun q =>
          if 2 ≤ (trimPolyQ q).length then some (signedPseudoRemQ p q).1 else none)
        set R_nc := dedupList ((remDp ++ remsQ).filter (fun r => 2 ≤ r.length))
        set L' := S ++ R_nc
        have hL'_prop : ∀ r ∈ L', trimPolyQ r = r ∧ 2 ≤ r.length := by
          intro r hr
          rcases List.mem_append.mp hr with hrs | hrem
          · rcases List.mem_append.mp hrs with hq | hdp
            · exact hQ_prop r hq
            · dsimp only [dpList] at hdp
              split at hdp
              · next h2 => simp only [List.mem_singleton] at hdp; subst r; exact ⟨derivPolyQ_trimmed p, h2⟩
              · simp at hdp
          · have hr1 := List.mem_filter.mp (mem_dedupList.mp hrem)
            refine ⟨?_, of_decide_eq_true hr1.2⟩
            rcases List.mem_append.mp hr1.1 with hrdp | hrq
            · dsimp only [remDp] at hrdp
              split at hrdp
              · simp only [List.mem_singleton] at hrdp; subst r; exact signedPseudoRemQ_trimmed _ _
              · simp at hrdp
            · simp only [remsQ, List.mem_filterMap] at hrq
              obtain ⟨q, _, hqsome⟩ := hrq
              split at hqsome
              · simp only [Option.some.injEq] at hqsome; subst r; exact signedPseudoRemQ_trimmed _ _
              · contradiction
        have hdec : Prod.Lex (· < ·) (· < ·) (maxPolyLen L', countPolyLen (maxPolyLen L') L') pair := by
          rw [← hn]
          have hdp_lt : dp.length < maxPolyLen L := by
            rw [← hspec.2.2.1]
            exact derivPolyQ_length_lt_of_length hp_len2
          have hextra_lt : ∀ r ∈ dpList ++ R_nc, r.length < maxPolyLen L := by
            intro r hr
            rcases List.mem_append.mp hr with hr_dp | hr_rem
            · dsimp only [dpList] at hr_dp
              split at hr_dp
              · simp only [List.mem_singleton] at hr_dp; subst r; exact hdp_lt
              · simp at hr_dp
            · have hr' := List.mem_filter.mp (mem_dedupList.mp hr_rem)
              rcases List.mem_append.mp hr'.1 with hrdp | hrq
              · dsimp only [remDp] at hrdp
                split at hrdp
                · next h2 =>
                    simp only [List.mem_singleton] at hrdp; subst r
                    have hdp_trim : trimPolyQ dp = dp := derivPolyQ_trimmed p
                    have hrem := signedPseudoRemQ_trimmed_len_lt (p := p) (q := dp) (by simpa [hdp_trim] using h2)
                    dsimp only at hrem
                    rw [signedPseudoRemQ_trimmed, hdp_trim] at hrem
                    rcases hrem with he | hlt
                    · rw [he]; simp; omega
                    · exact hlt.trans hdp_lt
                · simp at hrdp
              · simp only [remsQ, List.mem_filterMap] at hrq
                obtain ⟨q, hqQ, hqsome⟩ := hrq
                split at hqsome
                · next hq2 =>
                    simp only [Option.some.injEq] at hqsome; subst r
                    have hrem := signedPseudoRemQ_trimmed_len_lt (p := p) (q := q) hq2
                    dsimp only at hrem
                    rw [signedPseudoRemQ_trimmed] at hrem
                    have hqL : q ∈ L := by rw [hQ_eq] at hqQ; exact List.mem_of_mem_eraseIdx hqQ
                    have hqlen : q.length ≤ maxPolyLen L := length_le_maxPolyLen_of_mem hqL
                    have hqtlen := trimPolyQ_length_le q
                    rcases hrem with he | hlt
                    · rw [he]; simp; omega
                    · exact lt_of_lt_of_le hlt (hqlen.trans' hqtlen)
                · contradiction
          have hQ_le : ∀ q ∈ Q, q.length ≤ maxPolyLen L := fun q hq => by
            rw [hQ_eq] at hq
            exact length_le_maxPolyLen_of_mem (List.mem_of_mem_eraseIdx hq)
          have hL'_le : maxPolyLen L' ≤ maxPolyLen L := by
            dsimp only [L', S]
            rw [List.append_assoc]
            apply maxPolyLen_le_of_forall
            intro r hr
            rcases List.mem_append.mp hr with hq | he
            · exact hQ_le r hq
            · exact (hextra_lt r he).le
          by_cases hlt : maxPolyLen L' < maxPolyLen L
          · exact Prod.Lex.left _ _ hlt
          · have heq : maxPolyLen L' = maxPolyLen L := Nat.le_antisymm hL'_le (Nat.le_of_not_lt hlt)
            have hcnt : countPolyLen (maxPolyLen L) L' < countPolyLen (maxPolyLen L) L := by
              dsimp only [L', S] at heq ⊢
              rw [List.append_assoc, countPolyLen_append, countPolyLen_eq_zero_of_lt hextra_lt, Nat.add_zero]
              have hc := countPolyLen_eraseIdx_eq (maxPolyLen L) L hidx (by rw [← hp_eq, hspec.2.2.1])
              rw [← hQ_eq] at hc
              omega
            change Prod.Lex (· < ·) (· < ·) (maxPolyLen L', countPolyLen (maxPolyLen L') L')
              (maxPolyLen L, countPolyLen (maxPolyLen L) L)
            rw [heq]
            exact Prod.Lex.right (maxPolyLen L) hcnt
        have hrecR : ValidSignTableR (L'.map (List.map (Rat.cast : ℚ → ℝ))) (hormanderNonConst L') :=
          (validSignTable_iff_validSignTableR L' _).mp (ih _ hdec L' rfl hL'_prop)
        let PR : List ℝ := p.map (Rat.cast : ℚ → ℝ)
        let QR : List (List ℝ) := Q.map (List.map (Rat.cast : ℚ → ℝ))
        let LR : List (List ℝ) := L'.map (List.map (Rat.cast : ℚ → ℝ))
        let SR : List (List ℝ) := S.map (List.map (Rat.cast : ℚ → ℝ))
        have hPR2 : 2 ≤ PR.length := by simpa [PR] using hp_len2
        have hPRne : PR ≠ [] := by intro h; simp [h] at hPR2
        have hpne : p ≠ [] := by intro h; simp [h] at hp_len2
        have hplast : p.getLast hpne ≠ 0 := by
          have := trimPolyQ_ne_nil_getLast (p := p) (by rw [hp_trim]; exact hpne)
          simpa [hp_trim] using this
        have hPRlast : PR.getLast hPRne ≠ 0 := by
          dsimp only [PR]
          rw [getLast_map_ratCast hpne]
          exact Rat.cast_ne_zero.mpr hplast
        let lcPosP := isLcPosQ p
        have hLcPos : lcPosP = true ↔ 0 < PR.getLast hPRne := by
          dsimp only [lcPosP, isLcPosQ, PR]
          rw [getLast_map_ratCast hpne, hp_trim, List.getLast?_eq_getLast_of_ne_nil hpne,
            Option.getD_some, decide_eq_true_eq]
          exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
        have hdp_map : derivPolyR PR = dp.map (Rat.cast : ℚ → ℝ) :=
          derivPolyR_map_ratCast_eq_of_trimmed hp_trim
        have hdp_const_of_lt : ¬ 2 ≤ dp.length → ∃ c : ℚ, dp = [c] ∨ dp = [] := by
          intro hlt
          cases hdp : dp with
          | nil => exact ⟨0, Or.inr rfl⟩
          | cons c cs =>
              cases cs with
              | nil => exact ⟨c, Or.inl rfl⟩
              | cons d ds => simp [hdp] at hlt
        have hDpS : derivPolyR PR ∈ SR ∨ ∃ s_dp : Sign3,
            ∀ z, Sign3.ofReal (evalPolyRR z (derivPolyR PR)) = s_dp := by
          by_cases hdp2 : 2 ≤ dp.length
          · left
            rw [hdp_map]
            exact List.mem_map.mpr ⟨dp, by simp [S, dpList, hdp2], rfl⟩
          · right
            rcases hdp_const_of_lt hdp2 with ⟨c, hc | hc⟩
            · refine ⟨Sign3.ofRat c, fun z => ?_⟩
              rw [hdp_map, hc]
              simp
            · refine ⟨.zero, fun z => ?_⟩
              rw [hdp_map, hc]
              simp
        have hQS : ∀ q ∈ QR, q ∈ SR := fun q hq => by
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact List.mem_map.mpr ⟨q₀, by simp [S, hq₀], rfl⟩
        have hQ_fn : ∀ z row, row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            Q.map (lookupSign L' row) = QR.map (fun q => Sign3.ofReal (evalPolyRR z q)) := by
          intro z row hrow
          dsimp only [QR]
          rw [List.map_map]
          apply List.map_congr_left
          intro q hq
          exact lookupSign_eq_of_row_R hrow (hQ_prop q hq).1 (fun _ => by simp [L', S, hq])
        have hDp_fn : ∀ z row, row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            (if 2 ≤ dp.length then lookupSign L' row dp else Sign3.ofRat (dp.headD 0)) =
            Sign3.ofReal (evalPolyRR z (derivPolyR PR)) := by
          intro z row hrow
          rw [hdp_map]
          by_cases hdp2 : 2 ≤ dp.length
          · simp only [hdp2, ↓reduceIte]
            exact lookupSign_eq_of_row_R hrow (derivPolyQ_trimmed p) (fun _ => by simp [L', S, dpList, hdp2])
          · simp only [eq_false hdp2, ↓reduceIte]
            rcases hdp_const_of_lt hdp2 with ⟨c, hc | hc⟩
            · simp [hc]
            · simp [hc]; rfl
        have hS_fn : ∀ z row, row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            S.map (lookupSign L' row) = SR.map (fun g => Sign3.ofReal (evalPolyRR z g)) := by
          intro z row hrow
          dsimp only [SR]
          rw [List.map_map]
          apply List.map_congr_left
          intro g hg
          have hgprop : trimPolyQ g = g ∧ 2 ≤ g.length := by
            rcases List.mem_append.mp hg with hq | hdp
            · exact hQ_prop g hq
            · dsimp only [dpList] at hdp
              split at hdp
              · next h2 => simp only [List.mem_singleton] at hdp; rw [hdp]; exact ⟨derivPolyQ_trimmed p, hdp ▸ h2⟩
              · simp at hdp
          exact lookupSign_eq_of_row_R hrow hgprop.1 (fun _ => by simp [L', hg])
        have hEvalP_fn : ∀ z row j (hj : j < (S.map (lookupSign L' row)).length),
            row = LR.map (fun f => Sign3.ofReal (evalPolyRR z f)) →
            (S.map (lookupSign L' row))[j] = .zero →
            evalPAtRootQ S L' p j row = Sign3.ofReal (evalPolyRR z PR) := by
          intro z row j hj hrow hjZero
          have hjS : j < S.length := by simpa using hj
          set g := S[j]
          have hgS : g ∈ S := List.getElem_mem hjS
          have hg_prop : trimPolyQ g = g ∧ 2 ≤ g.length := by
            rcases List.mem_append.mp hgS with hq | hdp
            · exact hQ_prop g hq
            · dsimp only [dpList] at hdp
              split at hdp
              · next h2 => simp only [List.mem_singleton] at hdp; rw [hdp]; exact ⟨derivPolyQ_trimmed p, hdp ▸ h2⟩
              · simp at hdp
          have hget : S[j]? = some g := List.getElem?_eq_getElem hjS
          have hg_zero : evalPolyR z (trimPolyQ g) = 0 := by
            have hlk : lookupSign L' row g = Sign3.ofReal (evalPolyR z g) := by
              rw [evalPolyR_eq_evalPolyRR]
              exact lookupSign_eq_of_row_R hrow hg_prop.1 (fun _ => by simp [L', hgS])
            have hidx_lk : (S.map (lookupSign L' row))[j] = lookupSign L' row g := by simp [g]
            rw [hidx_lk, hlk] at hjZero
            rw [hg_prop.1]
            exact (Sign3.ofReal_eq_zero_iff _).mp hjZero
          have hg2 : 2 ≤ (trimPolyQ g).length := by rw [hg_prop.1]; exact hg_prop.2
          have hsign_id := sign_eval_signedPseudoRemQ_at_root (p := p) hg2 hg_zero
          have hrem_mem : 2 ≤ (signedPseudoRemQ p g).1.length → (signedPseudoRemQ p g).1 ∈ L' := by
            intro hr2
            apply List.mem_append_right
            apply mem_dedupList.mpr
            rw [List.mem_filter]
            refine ⟨?_, decide_eq_true hr2⟩
            rcases List.mem_append.mp hgS with hq | hdp
            · apply List.mem_append_right
              simp only [remsQ, List.mem_filterMap]
              exact ⟨g, hq, by simp [hg2]⟩
            · dsimp only [dpList] at hdp
              split at hdp
              · next h2 =>
                  simp only [List.mem_singleton] at hdp
                  apply List.mem_append_left
                  simp [remDp, h2, hdp]
              · simp at hdp
          have hlk_rem : lookupSign L' row (signedPseudoRemQ p g).1 =
              Sign3.ofReal (evalPolyR z (signedPseudoRemQ p g).1) := by
            rw [evalPolyR_eq_evalPolyRR]
            exact lookupSign_eq_of_row_R hrow (signedPseudoRemQ_trimmed p g) hrem_mem
          have hne_g : trimPolyQ g ≠ [] := by intro h; simp [h] at hg2
          rw [evalPAtRootQ_eq hget hne_g, hlk_rem, ← hsign_id, ← evalPolyR_eq_evalPolyRR]
        have hresR := splitInsertTable_validR idx LR QR SR PR hPR2 hPRne hPRlast
          (decide (Even (p.length - 1))) lcPosP (by simp [PR]) hLcPos hQS hDpS
          (fun row => Q.map (lookupSign L' row))
          (fun row => if 2 ≤ dp.length then lookupSign L' row dp else Sign3.ofRat (dp.headD 0))
          (fun row => S.map (lookupSign L' row))
          (evalPAtRootQ S L' p)
          hQ_fn hDp_fn hS_fn hEvalP_fn hrecR
        rw [validSignTable_iff_validSignTableR]
        have hins_eq : insertAt idx PR QR = L.map (List.map (Rat.cast : ℚ → ℝ)) := by
          dsimp only [PR, QR]
          rw [hQ_eq, ← map_insertAt, hp_eq, insertAt_eraseIdx L hidx]
        rw [hins_eq] at hresR
        exact hresR

theorem hormanderNonConst_valid {L : List (List ℚ)}
    (hL : ∀ p ∈ L, trimPolyQ p = p ∧ 2 ≤ p.length) :
    ValidSignTable L (hormanderNonConst L) :=
  hormanderNonConst_valid_aux L hL

/-! ## Top-Level Table, `nraDecide1`, Soundness, and `√2` Example -/

def hormanderTable1D (polys : List (List ℚ)) : SignTable :=
  let L := dedupList ((polys.map trimPolyQ).filter (fun p => 2 ≤ p.length))
  let tbl := hormanderNonConst L
  tbl.map (fun row => polys.map (fun p => lookupSign L row (trimPolyQ p)))

theorem hormanderTable1D_valid (polys : List (List ℚ)) :
    ValidSignTable polys (hormanderTable1D polys) := by
  let L := dedupList ((polys.map trimPolyQ).filter (fun p => 2 ≤ p.length))
  have hL : ∀ p ∈ L, trimPolyQ p = p ∧ 2 ≤ p.length := by
    intro p hp
    have h1 := List.mem_filter.mp (mem_dedupList.mp hp)
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1.1
    exact ⟨trimPolyQ_idem q, by simpa using h1.2⟩
  obtain ⟨pts, hpts, hlen, hrow⟩ := hormanderNonConst_valid hL
  refine ⟨pts, hpts, by simpa [hormanderTable1D, L] using hlen, ?_⟩
  intro c hc z hz
  have hc' : c < (hormanderNonConst L).length := by simpa [hormanderTable1D, L] using hc
  simp only [hormanderTable1D, List.getElem_map]
  apply List.map_congr_left
  intro p hp
  rw [← evalPolyR_trimPolyQ z p]
  apply lookupSign_eq_of_row (hrow c hc' z hz) (trimPolyQ_idem p)
  intro hp2
  apply mem_dedupList.mpr
  rw [List.mem_filter]
  exact ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simpa using hp2⟩

def evalBoolNRAOnRow (L : List (List ℚ)) (row : List Sign3) : BoolNRA → Bool
  | .guard b => b
  | .atom p op => op.holdsSign (lookupSign L row (trimPolyQ p))
  | .neg φ => !(evalBoolNRAOnRow L row φ)
  | .conj φ ψ => evalBoolNRAOnRow L row φ && evalBoolNRAOnRow L row ψ
  | .disj φ ψ => evalBoolNRAOnRow L row φ || evalBoolNRAOnRow L row ψ

private theorem evalBoolNRAOnRow_iff {L : List (List ℚ)} {row : List Sign3} {z : ℝ}
    (hrow : row = L.map (fun f => Sign3.ofReal (evalPolyR z f))) :
    ∀ (φ : BoolNRA),
      (∀ p ∈ φ.polysOf, 2 ≤ (trimPolyQ p).length → trimPolyQ p ∈ L) →
      (evalBoolNRAOnRow L row φ = true ↔ φ.eval z)
  | .guard b, _ => by simp [evalBoolNRAOnRow, BoolNRA.eval]
  | .atom p op, hp => by
      have hp' : 2 ≤ (trimPolyQ p).length → trimPolyQ p ∈ L := hp p (by simp [BoolNRA.polysOf])
      have hlk : lookupSign L row (trimPolyQ p) = Sign3.ofReal (evalPolyR z p) := by
        rw [← evalPolyR_trimPolyQ z p]
        exact lookupSign_eq_of_row hrow (trimPolyQ_idem p) hp'
      simp [evalBoolNRAOnRow, BoolNRA.eval, hlk, holdsSign_iff]
  | .neg φ, hp => by
      have ih := evalBoolNRAOnRow_iff hrow φ (fun p h => hp p (by simpa [BoolNRA.polysOf] using h))
      cases hb : evalBoolNRAOnRow L row φ <;> simp [evalBoolNRAOnRow, BoolNRA.eval, hb] at ih ⊢ <;> exact ih
  | .conj φ ψ, hp => by
      have ih1 := evalBoolNRAOnRow_iff hrow φ (fun p h => hp p (by simp [BoolNRA.polysOf, h]))
      have ih2 := evalBoolNRAOnRow_iff hrow ψ (fun p h => hp p (by simp [BoolNRA.polysOf, h]))
      simp [evalBoolNRAOnRow, BoolNRA.eval, ih1, ih2]
  | .disj φ ψ, hp => by
      have ih1 := evalBoolNRAOnRow_iff hrow φ (fun p h => hp p (by simp [BoolNRA.polysOf, h]))
      have ih2 := evalBoolNRAOnRow_iff hrow ψ (fun p h => hp p (by simp [BoolNRA.polysOf, h]))
      simp [evalBoolNRAOnRow, BoolNRA.eval, ih1, ih2]

/-- Computable complete 1D nonlinear real arithmetic decision procedure. -/
def nraDecide1 (φ : BoolNRA) : Bool :=
  let L := dedupList ((φ.polysOf.map trimPolyQ).filter (fun p => 2 ≤ p.length))
  let tbl := hormanderNonConst L
  tbl.any (fun row => evalBoolNRAOnRow L row φ)

theorem nraDecide1_sound (φ : BoolNRA) :
    nraDecide1 φ = true ↔ ∃ z : ℝ, φ.eval z := by
  let L := dedupList ((φ.polysOf.map trimPolyQ).filter (fun p => 2 ≤ p.length))
  have hL : ∀ p ∈ L, trimPolyQ p = p ∧ 2 ≤ p.length := by
    intro p hp
    have h1 := List.mem_filter.mp (mem_dedupList.mp hp)
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1.1
    exact ⟨trimPolyQ_idem q, by simpa using h1.2⟩
  have hmem : ∀ p ∈ φ.polysOf, 2 ≤ (trimPolyQ p).length → trimPolyQ p ∈ L := by
    intro p hp hp2
    apply mem_dedupList.mpr
    rw [List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simpa using hp2⟩
  obtain ⟨pts, hpts, hlen, hrow⟩ := hormanderNonConst_valid hL
  dsimp only [nraDecide1]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨row, hrowMem, heval⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hrowMem
    obtain ⟨z, hz⟩ := cellAt_nonempty pts hpts (hlen ▸ hc)
    exact ⟨z, (evalBoolNRAOnRow_iff (hrow c hc z hz) φ hmem).mp heval⟩
  · rintro ⟨z, hz⟩
    obtain ⟨c, hc, hzc⟩ := exists_cellAt_mem pts hpts z
    have hc' : c < (hormanderNonConst L).length := hlen ▸ hc
    refine ⟨(hormanderNonConst L)[c], List.getElem_mem hc', ?_⟩
    exact (evalBoolNRAOnRow_iff (hrow c hc' z hzc) φ hmem).mpr hz

/-! ## Concrete `√2` Verification Example -/

def sqrt2Formula : BoolNRA :=
  .conj (.atom [-2, 0, 1] .eq) (.atom [-1, 1] .gt)

theorem nra_sqrt2_example :
    nraDecide1 sqrt2Formula = true ∧ (∃ z : ℝ, z ^ 2 - 2 = 0 ∧ z > 1) := by
  have hhex : ∃ z : ℝ, sqrt2Formula.eval z := by
    refine ⟨Real.sqrt 2, ?_⟩
    simp only [sqrt2Formula, BoolNRA.eval, evalPolyR, CmpOp.eval]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    constructor
    · push_cast; linarith
    · have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      push_cast; linarith
  have hdec : nraDecide1 sqrt2Formula = true := (nraDecide1_sound sqrt2Formula).mpr hhex
  refine ⟨hdec, ?_⟩
  obtain ⟨z, hz⟩ := hhex
  refine ⟨z, ?_⟩
  simp only [sqrt2Formula, BoolNRA.eval, evalPolyR, CmpOp.eval] at hz
  constructor <;> (push_cast at hz; linarith)

end CRV
