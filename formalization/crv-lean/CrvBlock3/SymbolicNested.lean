module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SortedCells

@[expose] public section

namespace CRV

/-! A deliberately small, executable affine language.  Coefficients are
 rationals; consequently solving an atom for the distinguished variable never
 introduces a division by a run-time expression. -/
inductive ConstAffineExpr (V : Type) where
  | const : ℚ → ConstAffineExpr V
  | var : V → ConstAffineExpr V
  | add : ConstAffineExpr V → ConstAffineExpr V → ConstAffineExpr V
  | sub : ConstAffineExpr V → ConstAffineExpr V → ConstAffineExpr V
  | smul : ℚ → ConstAffineExpr V → ConstAffineExpr V
  deriving Repr, DecidableEq

namespace ConstAffineExpr

def eval (ν : V → ℝ) : ConstAffineExpr V → ℝ
  | .const q => q
  | .var v => ν v
  | .add a b => eval ν a + eval ν b
  | .sub a b => eval ν a - eval ν b
  | .smul q a => q * eval ν a

def map (f : V → W) : ConstAffineExpr V → ConstAffineExpr W
  | .const q => .const q
  | .var v => .var (f v)
  | .add a b => .add (map f a) (map f b)
  | .sub a b => .sub (map f a) (map f b)
  | .smul q a => .smul q (map f a)

def subst (z : ConstAffineExpr V) : ConstAffineExpr (Option V) → ConstAffineExpr V
  | .const q => .const q
  | .var none => z
  | .var (some v) => .var v
  | .add a b => .add (subst z a) (subst z b)
  | .sub a b => .sub (subst z a) (subst z b)
  | .smul q a => .smul q (subst z a)

theorem eval_map (f : V → W) (ν : W → ℝ) (a : ConstAffineExpr V) :
    eval ν (map f a) = eval (fun v => ν (f v)) a := by
  induction a <;> simp [map, eval, *]

theorem eval_subst (z : ConstAffineExpr V) (ν : V → ℝ)
    (a : ConstAffineExpr (Option V)) :
    eval ν (subst z a) = eval (RV.extend ν (eval ν z)) a := by
  induction a with
  | const q => rfl
  | var a => cases a <;> simp [subst, eval, RV.extend]
  | add a b ia ib => simp [subst, eval, ia, ib]
  | sub a b ia ib => simp [subst, eval, ia, ib]
  | smul q a ia => simp [subst, eval, ia]

end ConstAffineExpr

inductive ConstAffineAtom (V : Type) where
  | cmp : CmpOp → ConstAffineExpr V → ConstAffineExpr V → ConstAffineAtom V
  deriving Repr, DecidableEq

namespace ConstAffineAtom

def eval (ν : V → ℝ) : ConstAffineAtom V → Prop
  | .cmp op a b => op.eval (ConstAffineExpr.eval ν a) (ConstAffineExpr.eval ν b)

def subst (z : ConstAffineExpr V) : ConstAffineAtom (Option V) → ConstAffineAtom V
  | .cmp op a b => .cmp op (ConstAffineExpr.subst z a) (ConstAffineExpr.subst z b)

end ConstAffineAtom

inductive QFLinearFormula (V : Type) : Type where
  | atom : ConstAffineAtom V → QFLinearFormula V
  | neg : QFLinearFormula V → QFLinearFormula V
  | conj : QFLinearFormula V → QFLinearFormula V → QFLinearFormula V
  | disj : QFLinearFormula V → QFLinearFormula V → QFLinearFormula V

namespace QFLinearFormula

def sat (ν : V → ℝ) : QFLinearFormula V → Prop
  | .atom a => a.eval ν
  | .neg p => ¬ sat ν p
  | .conj p q => sat ν p ∧ sat ν q
  | .disj p q => sat ν p ∨ sat ν q

def subst (z : ConstAffineExpr V) : QFLinearFormula (Option V) → QFLinearFormula V
  | .atom a => .atom (ConstAffineAtom.subst z a)
  | .neg p => .neg (subst z p)
  | .conj p q => .conj (subst z p) (subst z q)
  | .disj p q => .disj (subst z p) (subst z q)

def split (a : ConstAffineExpr (Option V)) : ℚ × ConstAffineExpr V :=
  match a with
  | .const q => (0, .const q)
  | .var none => (1, .const 0)
  | .var (some v) => (0, .var v)
  | .add a b => let x := split a; let y := split b; (x.1+y.1, .add x.2 y.2)
  | .sub a b => let x := split a; let y := split b; (x.1-y.1, .sub x.2 y.2)
  | .smul q a => let x := split a; (q*x.1, .smul q x.2)

theorem split_reconstruct (a : ConstAffineExpr (Option V)) (z : ℝ) (ν : V → ℝ) :
    ConstAffineExpr.eval (RV.extend ν z) a =
      (split a).1 * z + ConstAffineExpr.eval ν (split a).2 := by
  induction a with
  | const q => simp [split, ConstAffineExpr.eval]
  | var a => cases a <;> simp [split, ConstAffineExpr.eval, RV.extend]
  | add a b ia ib => simp [split, ConstAffineExpr.eval, ia, ib]; ring
  | sub a b ia ib => simp [split, ConstAffineExpr.eval, ia, ib]; ring
  | smul q a ia => simp [split, ConstAffineExpr.eval, ia]; ring

def boundary (a : ConstAffineAtom (Option V)) : Option (ConstAffineExpr V) :=
  match a with
  | .cmp _ l r =>
    let x := split l; let y := split r
    if x.1 - y.1 = 0 then none else some ((y.2.sub x.2).smul ((x.1-y.1)⁻¹))

def boundaries : QFLinearFormula (Option V) → List (ConstAffineExpr V)
  | .atom a => (boundary a).toList
  | .neg p => boundaries p
  | .conj p q | .disj p q => boundaries p ++ boundaries q
def evalQ (ν : V → ℚ) : ConstAffineExpr V → ℚ
  | .const q => q | .var v => ν v | .add a b => evalQ ν a + evalQ ν b
  | .sub a b => evalQ ν a - evalQ ν b | .smul q a => q * evalQ ν a

theorem evalQ_cast_local (ν : V → ℚ) (a : ConstAffineExpr V) :
    (evalQ ν a : ℝ) = ConstAffineExpr.eval (fun v => (ν v : ℝ)) a := by
  induction a <;> simp [evalQ, ConstAffineExpr.eval, *]

def evalQAtom (ν : V → ℚ) : ConstAffineAtom V → Bool
  | .cmp op a b => decide (op.eval (evalQ ν a) (evalQ ν b))

def evalQFormula (ν : V → ℚ) : QFLinearFormula V → Bool
  | .atom a => evalQAtom ν a
  | .neg p => !evalQFormula ν p
  | .conj p q => evalQFormula ν p && evalQFormula ν q
  | .disj p q => evalQFormula ν p || evalQFormula ν q

theorem evalQAtom_iff (ν : V → ℚ) (a : ConstAffineAtom V) :
    evalQAtom ν a = true ↔ a.eval (fun v => (ν v : ℝ)) := by
  cases a with
  | cmp op l r =>
    simp only [evalQAtom, ConstAffineAtom.eval, decide_eq_true_eq, ← evalQ_cast_local,
      CmpOp.ratCast_eval]

theorem evalQ_iff (ν : V → ℚ) (p : QFLinearFormula V) :
    evalQFormula ν p = true ↔ sat (fun v => (ν v : ℝ)) p := by
  induction p <;> simp [evalQFormula, sat, Bool.eq_false_iff, evalQAtom_iff, *]

theorem sat_subst (ν : V → ℝ) (z : ConstAffineExpr V) (p : QFLinearFormula (Option V)) :
    sat ν (subst z p) ↔ sat (RV.extend ν (z.eval ν)) p := by
  induction p with
  | atom a =>
      cases a
      simp [subst, sat, ConstAffineAtom.subst, ConstAffineAtom.eval, ConstAffineExpr.eval_subst]
  | neg p ih => simp [subst, sat, ih]
  | conj p q ihp ihq => simp [subst, sat, ihp, ihq]
  | disj p q ihp ihq => simp [subst, sat, ihp, ihq]

theorem cmp_rearrange (op : CmpOp) (a b l r z : ℝ) :
    op.eval (a * z + l) (b * z + r) ↔ op.eval ((a - b) * z) (r - l) := by
  have he : a * z + l = b * z + r ↔ (a - b) * z = r - l := by
    constructor <;> intro h <;> linarith
  cases op <;> simp only [CmpOp.eval]
  · exact he
  · exact not_congr he
  all_goals constructor <;> intro h <;> linarith

private theorem atom_sat_congr (ν : V → ℝ) (a : ConstAffineAtom (Option V)) {x y : ℝ}
    (h : ∀ b ∈ (boundary a).toList,
      (x < b.eval ν ↔ y < b.eval ν) ∧ (b.eval ν < x ↔ b.eval ν < y)) :
    a.eval (RV.extend ν x) ↔ a.eval (RV.extend ν y) := by
  cases a with
  | cmp op l r =>
    let k : ℚ := (split l).1 - (split r).1
    let d := ConstAffineExpr.eval ν (split r).2 - ConstAffineExpr.eval ν (split l).2
    have normalize (z : ℝ) :
        (ConstAffineAtom.cmp op l r).eval (RV.extend ν z) ↔
          (LinearAtom1D.mk (k : ℝ) d op).eval z := by
      simp only [ConstAffineAtom.eval, LinearAtom1D.eval, split_reconstruct,
        k, d, Rat.cast_sub]
      exact cmp_rearrange ..
    rw [normalize x, normalize y]
    apply sorted_cell_sign_invariant _ (((boundary (.cmp op l r)).toList).map (ConstAffineExpr.eval ν))
    · intro hk
      change (k : ℝ) ≠ 0 at hk
      have hkq : k ≠ 0 := by exact_mod_cast hk
      have he : boundary (.cmp op l r) =
          some (.smul k⁻¹ (.sub (split r).2 (split l).2)) := by
        simpa [boundary, k] using hkq
      simp [he, ConstAffineExpr.eval, d, div_eq_mul_inv, mul_comm]
    · intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact h e he

theorem sat_congr_boundaries (ν : V → ℝ) (p : QFLinearFormula (Option V)) {x y : ℝ}
    (h : ∀ b ∈ boundaries p,
      (x < b.eval ν ↔ y < b.eval ν) ∧ (b.eval ν < x ↔ b.eval ν < y)) :
    sat (RV.extend ν x) p ↔ sat (RV.extend ν y) p := by
  induction p with
  | atom a => exact atom_sat_congr ν a h
  | neg p ih => exact not_congr (ih h)
  | conj p q ihp ihq =>
      exact and_congr (ihp (fun a ha => h a (List.mem_append_left _ ha)))
        (ihq (fun a ha => h a (List.mem_append_right _ ha)))
  | disj p q ihp ihq =>
      exact or_congr (ihp (fun a ha => h a (List.mem_append_left _ ha)))
        (ihq (fun a ha => h a (List.mem_append_right _ ha)))

def pairMidpoints : List (ConstAffineExpr V) → List (ConstAffineExpr V)
  | [] => []
  | r :: rs => rs.map (fun t => .smul (1 / 2) (.add r t)) ++ pairMidpoints rs

private theorem mem_pairMidpoints_eval (ν : V → ℝ) (rs : List (ConstAffineExpr V))
    (r t : ConstAffineExpr V) (hr : r ∈ rs) (ht : t ∈ rs) (hne : r.eval ν ≠ t.eval ν) :
    ∃ c ∈ pairMidpoints rs, c.eval ν = (r.eval ν + t.eval ν) / 2 := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with hrEq | hrTail
    · subst r
      rcases List.mem_cons.mp ht with htEq | htTail
      · subst t
        exact (hne rfl).elim
      · refine ⟨.smul (1 / 2) (.add a t), ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨t, htTail, rfl⟩)
        · norm_num [ConstAffineExpr.eval]
          ring
    · rcases List.mem_cons.mp ht with htEq | htTail
      · subst t
        refine ⟨.smul (1 / 2) (.add a r), ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hrTail, rfl⟩)
        · norm_num [ConstAffineExpr.eval]
          ring
      · obtain ⟨c, hc, he⟩ := ih hrTail htTail
        exact ⟨c, List.mem_append_right _ hc, he⟩

def samples (rs : List (ConstAffineExpr V)) : List (ConstAffineExpr V) :=
  match rs with
  | [] => [.const 0]
  | _ :: _ =>
      rs.flatMap (fun r => [r, r.sub (.const 1), r.add (.const 1)]) ++
      pairMidpoints rs

private theorem samples_cover (ν : V → ℝ) (rs : List (ConstAffineExpr V)) {w : ℝ}
    (hw : w ∈ samplePointsK (sortDedup (rs.map (ConstAffineExpr.eval ν)))) :
    ∃ c ∈ samples rs, c.eval ν = w := by
  cases rs with
  | nil =>
      have h : w = 0 := by simpa [sortDedup, dedupSorted, samplePointsK] using hw
      exact ⟨.const 0, by simp [samples], by simpa [ConstAffineExpr.eval] using h.symm⟩
  | cons a rs =>
      let roots := sortDedup ((a :: rs).map (ConstAffineExpr.eval ν))
      have locate (r : ℝ) (hr : r ∈ roots) :=
        List.mem_map.mp (mem_sortDedup.mp hr)
      rcases samplePointsK_origin roots hw with ⟨hempty, _⟩ | ⟨r, hr, hw⟩ |
        ⟨r, hr, hw⟩ | ⟨r, hr, hw⟩ | ⟨r, hr, t, ht, hw⟩
      · have : a.eval ν ∈ roots := mem_sortDedup.mpr (by simp)
        simp [hempty] at this
      · obtain ⟨e, he, rfl⟩ := locate r hr
        exact ⟨e, List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩), hw.symm⟩
      · obtain ⟨e, he, rfl⟩ := locate r hr
        exact ⟨.sub e (.const 1), List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
          by rw [hw]; norm_num [ConstAffineExpr.eval]⟩
      · obtain ⟨e, he, rfl⟩ := locate r hr
        exact ⟨.add e (.const 1), List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
          by rw [hw]; norm_num [ConstAffineExpr.eval]⟩
      · obtain ⟨e, he, rfl⟩ := locate r hr
        obtain ⟨f, hf, rfl⟩ := locate t ht
        by_cases h : e.eval ν = f.eval ν
        · refine ⟨e, List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩), ?_⟩
          rw [hw, ← h]
          ring
        · obtain ⟨c, hc, hc'⟩ := mem_pairMidpoints_eval ν _ e f he hf h
          exact ⟨c, List.mem_append_right _ hc, hc'.trans hw.symm⟩

def falsum : QFLinearFormula V := .atom (.cmp .eq (.const 0) (.const 1))

def verum : QFLinearFormula V := .atom (.cmp .eq (.const 0) (.const 0))

@[simp] theorem sat_falsum (ν : V → ℝ) : ¬ sat ν (falsum : QFLinearFormula V) := by
  norm_num [falsum, sat, ConstAffineAtom.eval, ConstAffineExpr.eval, CmpOp.eval]

@[simp] theorem sat_verum (ν : V → ℝ) : sat ν (verum : QFLinearFormula V) := by
  rfl

def orAll (ps : List (QFLinearFormula V)) : QFLinearFormula V := ps.foldr .disj falsum

def andAll (ps : List (QFLinearFormula V)) : QFLinearFormula V := ps.foldr .conj verum

@[simp] theorem sat_orAll (ν : V → ℝ) (ps : List (QFLinearFormula V)) :
    sat ν (orAll ps) ↔ ∃ p ∈ ps, sat ν p := by
  induction ps with
  | nil => simp [orAll]
  | cons p ps ih =>
    change (sat ν p ∨ sat ν (orAll ps)) ↔ _
    simp [ih]

@[simp] theorem sat_andAll (ν : V → ℝ) (ps : List (QFLinearFormula V)) :
    sat ν (andAll ps) ↔ ∀ p ∈ ps, sat ν p := by
  induction ps with
  | nil => simp [andAll]
  | cons p ps ih =>
    change (sat ν p ∧ sat ν (andAll ps)) ↔ _
    simp [ih]

def symbolicElim1 (p : QFLinearFormula (Option V)) : QFLinearFormula V :=
  orAll ((samples (boundaries p)).map (fun c => subst c p))

theorem symbolicElim1_sound (p : QFLinearFormula (Option V)) (ν : V → ℝ) :
    (∃ z : ℝ, sat (RV.extend ν z) p) ↔ sat ν (symbolicElim1 p) := by
  simp only [symbolicElim1, sat_orAll, List.mem_map]
  constructor
  · rintro ⟨z, hz⟩
    let roots := sortDedup ((boundaries p).map (ConstAffineExpr.eval ν))
    obtain ⟨w, hw, hc⟩ := samplePointsK_cover roots (sortDedup_pairwise _) z
    obtain ⟨c, hcm, hcw⟩ := samples_cover ν (boundaries p) hw
    refine ⟨subst c p, ⟨c, hcm, rfl⟩, (sat_subst ν c p).mpr ?_⟩
    rw [hcw]
    apply (sat_congr_boundaries ν p _).mp hz
    intro b hb
    exact hc (b.eval ν) (mem_sortDedup.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩))
  · rintro ⟨_, ⟨c, _, rfl⟩, hc⟩
    exact ⟨c.eval ν, (sat_subst ν c p).mp hc⟩

/-- The variable type of a matrix under n successive Option binders. -/
abbrev Bind (V : Type) : Nat → Type
  | 0 => V
  | n + 1 => Option (Bind V n)

def symbolicElimMany : (n : Nat) → QFLinearFormula (Bind V n) → QFLinearFormula V
  | 0, p => p
  | n + 1, p => symbolicElimMany n (symbolicElim1 p)

def ExistsMany : (n : Nat) → (V → ℝ) → ((Bind V n → ℝ) → Prop) → Prop
  | 0, ν, p => p ν
  | n + 1, ν, p => ExistsMany n ν (fun ρ => ∃ z : ℝ, p (RV.extend ρ z))

private theorem existsMany_congr (n : Nat) (ν : V → ℝ) {a b : (Bind V n → ℝ) → Prop}
    (h : ∀ ρ, a ρ ↔ b ρ) : ExistsMany n ν a ↔ ExistsMany n ν b := by
  induction n with
  | zero => exact h ν
  | succ n ih =>
      apply ih
      intro ρ
      exact exists_congr (fun z => h (RV.extend ρ z))

theorem symbolicElimMany_sound (n : Nat) (p : QFLinearFormula (Bind V n)) (ν : V → ℝ) :
    ExistsMany n ν (fun ρ => sat ρ p) ↔ sat ν (symbolicElimMany n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact (existsMany_congr n ν (symbolicElim1_sound p)).trans (ih (symbolicElim1 p))

end QFLinearFormula

open QFLinearFormula in
def m1Matrix : QFLinearFormula (Bind Empty 2) :=
  .conj (.atom (.cmp .eq (.var none) (.var (some none))))
    (.atom (.cmp .eq (.var none) (.sub (.const 4) (.var (some none)))))

open QFLinearFormula in
theorem nested_example_m1 :
    (∀ x : ℝ, sat (RV.extend (fun v : Empty => nomatch v) x) (symbolicElim1 m1Matrix) ↔ x = 2) ∧
    evalQFormula (fun v : Empty => nomatch v) (symbolicElimMany 2 m1Matrix) = true := by
  have inner (x : ℝ) :
      sat (RV.extend (fun v : Empty => nomatch v) x) (symbolicElim1 m1Matrix) ↔ x = 2 := by
    rw [← symbolicElim1_sound]
    change (∃ y : ℝ, y = x ∧ y = (↑(4 : ℚ) : ℝ) - x) ↔ x = 2
    constructor
    · rintro ⟨y, hy, hy'⟩
      norm_num at hy'
      linarith
    · rintro rfl
      exact ⟨2, rfl, by norm_num⟩
  refine ⟨inner, ?_⟩
  rw [evalQ_iff, ← symbolicElimMany_sound]
  change ∃ x y : ℝ, y = x ∧ y = (↑(4 : ℚ) : ℝ) - x
  exact ⟨2, 2, rfl, by norm_num⟩

abbrev evalQF (ν : V → ℝ) (p : QFLinearFormula V) : Prop := p.sat ν

export QFLinearFormula (symbolicElim1 symbolicElim1_sound symbolicElimMany symbolicElimMany_sound)

end CRV
