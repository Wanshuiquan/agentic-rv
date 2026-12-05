module

public import Extensions.UniformTC0.LIA.CutSampling

@[expose] public section

/-!
# Bound-variable coefficients and affine cuts

This module isolates the atom-preservation step used by cut-and-residue
sampling.  It does not perform symbolic quantifier elimination.
-/

namespace RV.Extensions.UniformTC0.LIA

namespace Affine

/-- Split an affine term into the coefficient of the distinguished variable
`none` and a residual affine term over the remaining variables. -/
def splitBound {V : Type u} : Affine (Option V) → Int × Affine V
  | .const z => (0, .const z)
  | .var none => (1, .const 0)
  | .var (some v) => (0, .var v)
  | .add p q =>
      let ps := splitBound p
      let qs := splitBound q
      (ps.1 + qs.1, .add ps.2 qs.2)
  | .neg p =>
      let ps := splitBound p
      (-ps.1, .neg ps.2)
  | .smul a p =>
      let ps := splitBound p
      (a * ps.1, .smul a ps.2)

@[simp] theorem eval_splitBound {V : Type u} (ν : V → Int) (x : Int)
    (p : Affine (Option V)) :
    p.eval (extendInt ν x) =
      p.splitBound.1 * x + p.splitBound.2.eval ν := by
  induction p with
  | const z => simp [splitBound, eval]
  | var v =>
      cases v <;> simp [splitBound, eval]
  | add p q ihp ihq =>
      simp [splitBound, eval, ihp, ihq]
      ring
  | neg p ih =>
      simp [splitBound, eval, ih]
      ring
  | smul a p ih =>
      simp [splitBound, eval, ih]
      ring

end Affine

/-- Floor cutoff for a positive coefficient. -/
def floorCut (a b : Int) : Int := (-b) / a

/-- Ceiling cutoff for a negative coefficient, written with Euclidean
division by the positive integer `-a`. -/
def ceilCut (a b : Int) : Int := -((-b) / (-a))

theorem affine_le_zero_iff_le_floorCut {a b x : Int} (ha : 0 < a) :
    a * x + b ≤ 0 ↔ x ≤ floorCut a b := by
  change a * x + b ≤ 0 ↔ x ≤ (-b) / a
  rw [Int.le_ediv_iff_mul_le ha]
  constructor <;> intro h <;> nlinarith

theorem affine_le_zero_iff_ceilCut_le {a b x : Int} (ha : a < 0) :
    a * x + b ≤ 0 ↔ ceilCut a b ≤ x := by
  have hp : 0 < -a := by omega
  constructor
  · intro h
    have hmul : (-x) * (-a) ≤ -b := by nlinarith
    have hdiv : -x ≤ (-b) / (-a) :=
      (Int.le_ediv_iff_mul_le hp).2 hmul
    simp only [ceilCut]
    omega
  · intro h
    have hdiv : -x ≤ (-b) / (-a) := by
      simp only [ceilCut] at h
      omega
    have hmul : (-x) * (-a) ≤ -b :=
      (Int.le_ediv_iff_mul_le hp).1 hdiv
    nlinarith

/-- The single integer cut controlling `a*x+b ≤ 0`; no cut is needed when
the coefficient vanishes. -/
def affineLeCuts (a b : Int) : Finset Int :=
  if 0 < a then {floorCut a b}
  else if a < 0 then {ceilCut a b}
  else ∅

theorem le_iff_le_of_sameCutOrder_singleton {c x y : Int}
    (h : SameCutOrder {c} x y) : (x ≤ c ↔ y ≤ c) := by
  have hc := h c (by simp)
  constructor
  · intro hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact (hc.1.mp hlt).le
    · exact (hc.2.mp heq).le
  · intro hy
    rcases lt_or_eq_of_le hy with hlt | heq
    · exact (hc.1.mpr hlt).le
    · exact (hc.2.mpr heq).le

theorem le_iff_le_of_sameCutOrder_singleton_left {c x y : Int}
    (h : SameCutOrder {c} x y) : (c ≤ x ↔ c ≤ y) := by
  have hc := h c (by simp)
  constructor
  · intro hx
    by_contra hcy
    have hyc : y < c := lt_of_not_ge hcy
    have hxc : x < c := hc.1.mpr hyc
    omega
  · intro hy
    by_contra hcx
    have hxc : x < c := lt_of_not_ge hcx
    have hyc : y < c := hc.1.mp hxc
    omega

/-- Affine inequality truth is invariant under the order type over its
canonical integer cut. -/
theorem affine_le_zero_invariant {a b x y : Int}
    (h : SameCutOrder (affineLeCuts a b) x y) :
    (a * x + b ≤ 0 ↔ a * y + b ≤ 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hc : SameCutOrder {ceilCut a b} x y := by
      simpa [affineLeCuts, ha, not_lt_of_ge ha.le] using h
    rw [affine_le_zero_iff_ceilCut_le ha,
      affine_le_zero_iff_ceilCut_le ha]
    exact le_iff_le_of_sameCutOrder_singleton_left hc
  · subst a
    simp
  · have hc : SameCutOrder {floorCut a b} x y := by
      simpa [affineLeCuts, ha] using h
    rw [affine_le_zero_iff_le_floorCut ha,
      affine_le_zero_iff_le_floorCut ha]
    exact le_iff_le_of_sameCutOrder_singleton hc

/-- A common period preserves every affine congruence whose modulus divides
that period. -/
theorem dvd_affine_invariant {q period a b r x y : Int}
    (hqperiod : q ∣ period) (hperiod : period ∣ x - y) :
    (q ∣ a * x + b - r ↔ q ∣ a * y + b - r) := by
  obtain ⟨d, hd⟩ := hqperiod
  obtain ⟨k, hk⟩ := hperiod
  have hqxy : q ∣ x - y := by
    refine ⟨d * k, ?_⟩
    calc
      x - y = period * k := hk
      _ = (q * d) * k := by rw [hd]
      _ = q * (d * k) := by ring
  obtain ⟨t, ht⟩ := hqxy
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s - a * t, ?_⟩
    calc
      a * y + b - r = (a * x + b - r) - a * (x - y) := by ring
      _ = q * s - a * (q * t) := by rw [hs, ht]
      _ = q * (s - a * t) := by ring
  · rintro ⟨s, hs⟩
    refine ⟨s + a * t, ?_⟩
    calc
      a * x + b - r = (a * y + b - r) + a * (x - y) := by ring
      _ = q * s + a * (q * t) := by rw [hs, ht]
      _ = q * (s + a * t) := by ring

/-- The preceding scalar lemma applied to a syntactic congruence atom after
splitting its bound-variable coefficient. -/
theorem Congruence.eval_extend_invariant {V : Type u}
    (c : Congruence (Option V)) (ν : V → Int) {period x y : Int}
    (hmodulus : (c.modulus : Int) ∣ period)
    (hperiod : period ∣ x - y) :
    c.eval (extendInt ν x) ↔ c.eval (extendInt ν y) := by
  simp only [Congruence.eval, Affine.eval_splitBound]
  exact dvd_affine_invariant hmodulus hperiod


namespace Affine

/-- The valuation-dependent cut of a syntactic affine term after extracting
the distinguished variable coefficient. -/
def boundLeCuts {V : Type u} (ν : V → Int)
    (p : Affine (Option V)) : Finset Int :=
  affineLeCuts p.splitBound.1 (p.splitBound.2.eval ν)

/-- Syntactic affine inequalities inherit the scalar cutoff theorem. -/
theorem eval_le_zero_invariant {V : Type u} (ν : V → Int)
    (p : Affine (Option V)) {x y : Int}
    (h : SameCutOrder (p.boundLeCuts ν) x y) :
    (p.eval (extendInt ν x) ≤ 0 ↔ p.eval (extendInt ν y) ≤ 0) := by
  rw [eval_splitBound, eval_splitBound]
  exact affine_le_zero_invariant h

end Affine

theorem dvd_sub_of_emod_eq {period x y : Int}
    (h : x % period = y % period) : period ∣ x - y := by
  apply Int.dvd_iff_emod_eq_zero.mpr
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h

/-- Remainder equality is the form supplied by `exists_cutSample`; this
corollary feeds it directly to congruence-atom preservation. -/
theorem Congruence.eval_extend_invariant_of_emod_eq {V : Type u}
    (c : Congruence (Option V)) (ν : V → Int) {period x y : Int}
    (hmodulus : (c.modulus : Int) ∣ period)
    (hperiod : x % period = y % period) :
    c.eval (extendInt ν x) ↔ c.eval (extendInt ν y) :=
  c.eval_extend_invariant ν hmodulus (dvd_sub_of_emod_eq hperiod)

end RV.Extensions.UniformTC0.LIA
