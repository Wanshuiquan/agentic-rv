module

public import Extensions.RQC.Arithmetic.QE.MonotoneCell
public import Extensions.RQC.Sampling.Basic

@[expose] public section

/-!
# Critical-point sampling for finite polynomial sign families

Remove identically-zero members of a finite polynomial family and let `P` be
the product of the remaining polynomials.  Every realized sign vector is
realized either at a root of `P`, at a root of `P.derivative`, or in one of
the two unbounded root-free tails of `P`.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial Set

noncomputable section

theorem Sampling.SameComparisons.sign_eq {ps : Finset ℝ[X]} {x y : ℝ}
    (h : Sampling.SameComparisons ps x y) {p : ℝ[X]} (hp : p ∈ ps) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  have hall := Sampling.all_comparisons_of_zero_pos (h p hp).1 (h p hp).2
  by_cases hx0 : p.eval x = 0
  · have hy0 := hall.1.mp hx0
    simp [hx0, hy0]
  by_cases hxpos : 0 < p.eval x
  · have hypos := hall.2.2.2.2.1.mp hxpos
    rw [sign_pos hxpos, sign_pos hypos]
  · have hxneg : p.eval x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
    have hyneg := hall.2.2.1.mp hxneg
    rw [sign_neg hxneg, sign_neg hyneg]

/-- Product of the nonzero members of a finite polynomial family. -/
def familyProduct (ps : Finset ℝ[X]) : ℝ[X] :=
  (ps.erase 0).prod id

theorem familyProduct_ne_zero (ps : Finset ℝ[X]) : familyProduct ps ≠ 0 := by
  rw [familyProduct, Finset.prod_ne_zero_iff]
  intro p hp
  exact (Finset.mem_erase.mp hp).1

@[simp] theorem eval_familyProduct_eq_zero_iff {ps : Finset ℝ[X]} {x : ℝ} :
    (familyProduct ps).eval x = 0 ↔
      ∃ p ∈ ps, p ≠ 0 ∧ p.eval x = 0 := by
  simp only [familyProduct, Polynomial.eval_prod, id_eq, Finset.prod_eq_zero_iff,
    Finset.mem_erase]
  aesop

/-- If the roots of `P` are exactly the roots contributed by the nonzero
members of `ps`, a `P`-root-free segment preserves all family signs. -/
theorem sameComparisons_of_no_root_of_root_iff
    (ps : Finset ℝ[X]) (P : ℝ[X]) {x y : ℝ}
    (hP_root : ∀ z, P.eval z = 0 ↔
      ∃ p ∈ ps, p ≠ 0 ∧ p.eval z = 0)
    (hx : P.eval x ≠ 0) (hy : P.eval y ≠ 0)
    (hroot : ∀ z ∈ uIcc x y, P.eval z ≠ 0) :
    Sampling.SameComparisons ps x y := by
  intro p hp
  by_cases hp0 : p = 0
  · subst p
    simp
  have hpx : p.eval x ≠ 0 := by
    intro h
    exact hx ((hP_root x).mpr ⟨p, hp, hp0, h⟩)
  have hpy : p.eval y ≠ 0 := by
    intro h
    exact hy ((hP_root y).mpr ⟨p, hp, hp0, h⟩)
  refine ⟨⟨fun h => (hpx h).elim, fun h => (hpy h).elim⟩, ?_⟩
  apply Sampling.polynomial_eval_pos_iff_of_no_root p hpx hpy
  intro z hz hpz
  exact hroot z hz ((hP_root z).mpr ⟨p, hp, hp0, hpz⟩)

/-- The specialization to the canonical product of distinct nonzero family
members. -/
theorem sameComparisons_of_familyProduct_no_root
    (ps : Finset ℝ[X]) {x y : ℝ}
    (hx : (familyProduct ps).eval x ≠ 0)
    (hy : (familyProduct ps).eval y ≠ 0)
    (hroot : ∀ z ∈ uIcc x y, (familyProduct ps).eval z ≠ 0) :
    Sampling.SameComparisons ps x y :=
  sameComparisons_of_no_root_of_root_iff ps (familyProduct ps)
    (fun _ => eval_familyProduct_eq_zero_iff) hx hy hroot

/-- A semantic location sufficient to realize every sign vector. -/
inductive CriticalLocation (P : ℝ[X]) (y : ℝ) : Prop where
  | root (h : P.eval y = 0)
  | critical (hne : P.derivative ≠ 0) (h : P.derivative.eval y = 0)
  | leftTail (h : ∀ r, P.eval r = 0 → y < r)
  | rightTail (h : ∀ r, P.eval r = 0 → r < y)

/-- Every sign vector realized at `x` is realized at a root of an arbitrary
nonzero covering product `P`, at a critical point of `P`, or in a tail.  This
version permits an indexed product with duplicate factors. -/
theorem exists_criticalPoint_representative_of_root_iff
    (ps : Finset ℝ[X]) (P : ℝ[X]) (hP : P ≠ 0)
    (hP_root : ∀ z, P.eval z = 0 ↔
      ∃ p ∈ ps, p ≠ 0 ∧ p.eval z = 0)
    (x : ℝ) :
    ∃ y, Sampling.SameComparisons ps x y ∧ CriticalLocation P y := by
  let rs : Finset ℝ := P.roots.toFinset
  by_cases hxroot : P.eval x = 0
  · exact ⟨x, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, .root hxroot⟩
  by_cases hrs : rs = ∅
  · refine ⟨x, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, .leftTail ?_⟩
    intro r hr
    change P.eval r = 0 at hr
    have hrmem : r ∈ rs := by
      simp [rs, Polynomial.mem_roots', Polynomial.IsRoot, hP, hr]
    simp [hrs] at hrmem
  have hrsne : rs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hrs
  let mn := rs.min' hrsne
  let mx := rs.max' hrsne
  by_cases hleft : x < mn
  · refine ⟨x, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, .leftTail ?_⟩
    intro r hr
    change P.eval r = 0 at hr
    have hrmem : r ∈ rs := by
      simp [rs, Polynomial.mem_roots', Polynomial.IsRoot, hP, hr]
    exact lt_of_lt_of_le hleft (rs.min'_le r hrmem)
  by_cases hright : mx < x
  · refine ⟨x, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, .rightTail ?_⟩
    intro r hr
    change P.eval r = 0 at hr
    have hrmem : r ∈ rs := by
      simp [rs, Polynomial.mem_roots', Polynomial.IsRoot, hP, hr]
    exact lt_of_le_of_lt (rs.le_max' r hrmem) hright
  have hxmem : x ∉ rs := by
    intro hx
    have : P.eval x = 0 := by
      simpa [rs, Polynomial.mem_roots', Polynomial.IsRoot, hP] using hx
    exact hxroot this
  have hmnx : mn < x := by
    exact lt_of_le_of_ne (le_of_not_gt hleft) (fun h =>
      hxmem (h ▸ rs.min'_mem hrsne))
  have hxmx : x < mx := by
    exact lt_of_le_of_ne (le_of_not_gt hright) (fun h =>
      hxmem (h ▸ rs.max'_mem hrsne))
  let below := rs.filter (fun r => r < x)
  let above := rs.filter (fun r => x < r)
  have hbelow : below.Nonempty := by
    refine ⟨mn, ?_⟩
    simp [below, mn, rs.min'_mem hrsne, hmnx]
  have habove : above.Nonempty := by
    refine ⟨mx, ?_⟩
    simp [above, mx, rs.max'_mem hrsne, hxmx]
  let lo := below.max' hbelow
  let hi := above.min' habove
  have hlo : lo ∈ rs ∧ lo < x := by
    simpa [lo, below] using below.max'_mem hbelow
  have hhi : hi ∈ rs ∧ x < hi := by
    simpa [hi, above] using above.min'_mem habove
  have hloRoot : P.eval lo = 0 := by
    simpa [rs, Polynomial.mem_roots', Polynomial.IsRoot, hP] using hlo.1
  have hhiRoot : P.eval hi = 0 := by
    simpa [rs, Polynomial.mem_roots', Polynomial.IsRoot, hP] using hhi.1
  have hadjacent : ∀ z ∈ Ioo lo hi, P.eval z ≠ 0 := by
    intro z hz hzroot
    have hzmem : z ∈ rs := by
      simp [rs, Polynomial.mem_roots', Polynomial.IsRoot, hP, hzroot]
    have hzxne : z ≠ x := by
      intro h
      subst z
      exact hxmem hzmem
    rcases lt_or_gt_of_ne hzxne with hzx | hxz
    · have hzbelow : z ∈ below := by simp [below, hzmem, hzx]
      exact (not_lt_of_ge (below.le_max' z hzbelow)) hz.1
    · have hzabove : z ∈ above := by simp [above, hzmem, hxz]
      exact (not_lt_of_ge (above.min'_le z hzabove)) hz.2
  obtain ⟨c, hc, hcderiv⟩ :=
    exists_deriv_eq_zero (lt_trans hlo.2 hhi.2) P.continuous.continuousOn
      (hloRoot.trans hhiRoot.symm)
  have hcCritical : P.derivative.eval c = 0 := by
    simpa only [Polynomial.deriv] using hcderiv
  have hderivative : P.derivative ≠ 0 := by
    intro hzero
    have hdeg : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp hzero
    have hconst : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hcoeff : P.coeff 0 = 0 := by
      have h := hloRoot
      rw [hconst] at h
      simpa using h
    apply hP
    rw [hconst, hcoeff, map_zero]
  have hcxNoRoot : ∀ z ∈ uIcc x c, P.eval z ≠ 0 := by
    intro z hz
    apply hadjacent z
    rcases mem_uIcc.mp hz with hz | hz
    · exact ⟨lt_of_lt_of_le hlo.2 hz.1, lt_of_le_of_lt hz.2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 hz.1, lt_of_le_of_lt hz.2 hhi.2⟩
  have hc0 : P.eval c ≠ 0 := hadjacent c hc
  refine ⟨c, sameComparisons_of_no_root_of_root_iff ps P hP_root hxroot hc0 hcxNoRoot,
    .critical hderivative hcCritical⟩

/-- Every sign vector realized at `x` is realized at a canonical family-product
root, a critical point, or in an unbounded tail. -/
theorem exists_criticalPoint_representative (ps : Finset ℝ[X]) (x : ℝ) :
    ∃ y, Sampling.SameComparisons ps x y ∧
      CriticalLocation (familyProduct ps) y :=
  exists_criticalPoint_representative_of_root_iff ps (familyProduct ps)
    (familyProduct_ne_zero ps) (fun _ => eval_familyProduct_eq_zero_iff) x

end

end RV.Extensions.RQC.Arithmetic.QE
