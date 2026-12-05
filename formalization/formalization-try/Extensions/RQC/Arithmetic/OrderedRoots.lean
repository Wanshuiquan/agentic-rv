module

public import Extensions.RQC.Arithmetic.RootDefinability

@[expose] public section

/-!
# Finite ordered roots and the degree bound

This module connects the syntactic root predicate to mathlib's finite multiset
of real roots.  It proves that every valid finite root index denotes the
unique root of that rank, and that indices beyond the syntactic degree bound
are totalized to zero.
-/

namespace RV.Extensions.RQC.Arithmetic

open Polynomial

noncomputable section

variable {σ : Vocabulary}

theorem RootChain.le_card_filter {s : Finset ℝ} {upper : ℝ} {n : Nat}
    (h : RootChain (fun x => x ∈ s) upper n) :
    n ≤ (s.filter fun x => x < upper).card := by
  induction n generalizing upper with
  | zero => simp
  | succ n ih =>
      rcases h with ⟨y, hyu, hys, htail⟩
      have hle := ih htail
      have hsub :
          (s.filter fun x => x < y) ⊂ (s.filter fun x => x < upper) := by
        have hsubset :
            (s.filter fun x => x < y) ⊆ (s.filter fun x => x < upper) := by
          intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hyu⟩
        rw [Finset.ssubset_iff_of_subset hsubset]
        exact ⟨y, by simp [hys, hyu], by simp⟩
      exact Nat.succ_le_iff.mpr (lt_of_le_of_lt hle (Finset.card_lt_card hsub))

theorem rootChain_orderEmbOfFin (s : Finset ℝ) (n : Nat) (hn : n < s.card) :
    RootChain (fun x => x ∈ s)
      (s.orderEmbOfFin rfl ⟨n, hn⟩) n := by
  induction n generalizing s with
  | zero => simp [RootChain]
  | succ n ih =>
      have hn' : n < s.card := lt_trans (Nat.lt_succ_self n) hn
      refine ⟨s.orderEmbOfFin rfl ⟨n, hn'⟩, ?_,
        Finset.orderEmbOfFin_mem s rfl ⟨n, hn'⟩, ih s hn'⟩
      exact (s.orderEmbOfFin rfl).lt_iff_lt.mpr (by simp)

theorem rootChain_true (upper : ℝ) (n : Nat) :
    RootChain (fun _ : ℝ => True) upper n := by
  induction n generalizing upper with
  | zero => simp [RootChain]
  | succ n ih =>
      exact ⟨upper - 1, by linarith, trivial, ih (upper - 1)⟩

theorem card_filter_lt_orderEmbOfFin (s : Finset ℝ)
    (j : Fin s.card) :
    (s.filter fun x => x < s.orderEmbOfFin rfl j).card = j.val := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have himage :
      (Finset.Iio j).image (fun i : Fin s.card => (e i : ℝ)) =
        s.filter (fun x => x < (e j : ℝ)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    constructor
    · rintro ⟨i, hij, rfl⟩
      exact ⟨(e i).property, e.lt_iff_lt.mpr hij⟩
    · rintro ⟨hxs, hxj⟩
      let i : Fin s.card := e.symm ⟨x, hxs⟩
      refine ⟨i, ?_, ?_⟩
      · apply e.lt_iff_lt.mp
        change (e i : ℝ) < (e j : ℝ)
        simpa [i] using hxj
      · simp [i]
  change (s.filter fun x => x < (e j : ℝ)).card = j.val
  rw [← himage, Finset.card_image_of_injective]
  · exact Fin.card_Iio j
  · exact fun _ _ h => e.injective (Subtype.ext h)

/-- The distinct real roots of one polynomial. -/
def distinctRealRoots (q : ℝ[X]) : Finset ℝ := q.roots.toFinset

/-- Increasing enumeration of the distinct real roots. -/
def orderedRoot (q : ℝ[X])
    (j : Fin (distinctRealRoots q).card) : ℝ :=
  (distinctRealRoots q).orderEmbOfFin rfl j

theorem orderedRoot_mem (q : ℝ[X])
    (j : Fin (distinctRealRoots q).card) :
    orderedRoot q j ∈ distinctRealRoots q :=
  Finset.orderEmbOfFin_mem _ rfl j

theorem card_distinctRealRoots_le_natDegree (q : ℝ[X]) :
    (distinctRealRoots q).card ≤ q.natDegree :=
  (Multiset.toFinset_card_le q.roots).trans q.card_roots'

theorem rankedRoot_orderedRoot (q : ℝ[X])
    (j : Fin (distinctRealRoots q).card) :
    RankedRoot (fun x => q.eval x = 0) j.val (orderedRoot q j) := by
  have hq : q ≠ 0 := by
    intro hq
    subst q
    exact Fin.elim0 (Fin.cast (by simp [distinctRealRoots]) j)
  have hmem_iff (x : ℝ) : x ∈ distinctRealRoots q ↔ q.eval x = 0 := by
    simp [distinctRealRoots, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  have hlower :
      RootChain (fun x => q.eval x = 0) (orderedRoot q j) j.val :=
    (RootChain.congr hmem_iff _ _).mp
      (rootChain_orderEmbOfFin (distinctRealRoots q) j.val j.isLt)
  refine ⟨(hmem_iff _).mp (orderedRoot_mem q j), hlower, ?_⟩
  intro htooMany
  have hchain :
      RootChain (fun x => x ∈ distinctRealRoots q) (orderedRoot q j)
        (j.val + 1) :=
    (RootChain.congr hmem_iff _ _).mpr htooMany
  have hle := RootChain.le_card_filter hchain
  change j.val + 1 ≤
    ((distinctRealRoots q).filter fun x =>
      x < (distinctRealRoots q).orderEmbOfFin rfl j).card at hle
  rw [card_filter_lt_orderEmbOfFin] at hle
  omega

theorem RankedRoot.index_lt_card {q : ℝ[X]} {j : Nat} {x : ℝ}
    (h : RankedRoot (fun y => q.eval y = 0) j x) :
    j < (distinctRealRoots q).card := by
  have hq : q ≠ 0 := by
    intro hq
    subst q
    exact h.2.2 (by simpa using rootChain_true x (j + 1))
  have hmem_iff (y : ℝ) : y ∈ distinctRealRoots q ↔ q.eval y = 0 := by
    simp [distinctRealRoots, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  have hchain : RootChain (fun y => y ∈ distinctRealRoots q) x j :=
    (RootChain.congr hmem_iff x j).mpr h.2.1
  have hle := RootChain.le_card_filter hchain
  have hproper :
      (distinctRealRoots q).filter (fun y => y < x) ⊂ distinctRealRoots q := by
    have hsubset :
        (distinctRealRoots q).filter (fun y => y < x) ⊆ distinctRealRoots q :=
      Finset.filter_subset _ _
    rw [Finset.ssubset_iff_of_subset hsubset]
    exact ⟨x, (hmem_iff x).mpr h.1, by simp⟩
  exact lt_of_le_of_lt hle (Finset.card_lt_card hproper)

/-- Every actual distinct root receives a rank below the polynomial degree. -/
theorem exists_rankedRoot_of_mem_distinctRealRoots (q : ℝ[X]) (r : ℝ)
    (hr : r ∈ distinctRealRoots q) :
    ∃ j : Nat, j < q.natDegree ∧
      RankedRoot (fun x => q.eval x = 0) j r := by
  let e : Fin (distinctRealRoots q).card ≃o distinctRealRoots q :=
    (distinctRealRoots q).orderIsoOfFin rfl
  let i : Fin (distinctRealRoots q).card := e.symm ⟨r, hr⟩
  have hi : orderedRoot q i = r := by
    change (e i : ℝ) = r
    simp [i]
  refine ⟨i.val, lt_of_lt_of_le i.isLt
    (card_distinctRealRoots_le_natDegree q), ?_⟩
  rw [← hi]
  exact rankedRoot_orderedRoot q i

theorem card_distinctRoots_asUnivariate_le_degreeBound {V : Type}
    (ν : V → ℝ) (p : Poly (Option V)) :
    (distinctRealRoots (p.asUnivariate ν)).card ≤ p.degreeBound :=
  (card_distinctRealRoots_le_natDegree _).trans
    (Poly.natDegree_asUnivariate_le ν p)

theorem exists_sat_isJthRoot_of_lt_card {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (p : Poly (Option V)) (j : Nat)
    (hj : j < (distinctRealRoots (p.asUnivariate ν)).card) :
    ∃ x : ℝ, FOFormula.sat M t (extend ν x) (isJthRoot p j) := by
  let i : Fin (distinctRealRoots (p.asUnivariate ν)).card := ⟨j, hj⟩
  refine ⟨orderedRoot (p.asUnivariate ν) i, (sat_isJthRoot M t ν p j _).mpr ?_⟩
  simpa [i, Poly.eval_asUnivariate] using
    rankedRoot_orderedRoot (p.asUnivariate ν) i

/-- A root index is missing exactly when it is beyond the actual number of
distinct specialized roots.  This also covers the zero polynomial. -/
theorem sat_missingJthRoot_iff_card_le {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (p : Poly (Option V)) (j : Nat) :
    FOFormula.sat M t ν (missingJthRoot p j) ↔
      (distinctRealRoots (p.asUnivariate ν)).card ≤ j := by
  rw [sat_missingJthRoot]
  constructor
  · intro hnone
    by_contra hnot
    have hj : j < (distinctRealRoots (p.asUnivariate ν)).card :=
      Nat.lt_of_not_ge hnot
    let i : Fin (distinctRealRoots (p.asUnivariate ν)).card := ⟨j, hj⟩
    apply hnone
    refine ⟨orderedRoot (p.asUnivariate ν) i, ?_⟩
    simpa [i, Poly.eval_asUnivariate] using
      rankedRoot_orderedRoot (p.asUnivariate ν) i
  · intro hcard
    rintro ⟨x, hx⟩
    have hlt : j < (distinctRealRoots (p.asUnivariate ν)).card := by
      apply RankedRoot.index_lt_card
      simpa [Poly.eval_asUnivariate] using hx
    omega

theorem missingJthRoot_of_degreeBound_le {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (p : Poly (Option V)) (j : Nat) (hj : p.degreeBound ≤ j) :
    FOFormula.sat M t ν (missingJthRoot p j) := by
  apply (sat_missingJthRoot M t ν p j).mpr
  rintro ⟨x, hx⟩
  have hlt : j < (distinctRealRoots (p.asUnivariate ν)).card := by
    apply RankedRoot.index_lt_card
    simpa [Poly.eval_asUnivariate] using hx
  have hcard := card_distinctRoots_asUnivariate_le_degreeBound ν p
  omega

theorem defaultJthRoot_zero_of_degreeBound_le {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (p : Poly (Option V)) (j : Nat) (hj : p.degreeBound ≤ j) :
    FOFormula.sat M t (extend ν 0) (isDefaultJthRoot p j) := by
  apply (sat_isDefaultJthRoot M t ν p j 0).mpr
  right
  refine ⟨rfl, ?_⟩
  simpa [sat_missingJthRoot] using missingJthRoot_of_degreeBound_le M t ν p j hj

end

end RV.Extensions.RQC.Arithmetic
