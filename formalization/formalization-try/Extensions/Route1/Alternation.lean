module

public import Extensions.Route1.Core

@[expose] public section

/-!
# A compiled real/active-domain alternation slice

This module eliminates a particular unrestricted real witness outside two
finite active-domain universal blocks.  The result is a pairwise separation
condition using active-domain quantifiers only.  Predicates selecting lower and
upper bounds may depend on all old free variables and on the database.

This is a substantive instance of `RealExistsEliminationStatement`, but it is
not the generic statement: arbitrary matrices need not have this order form.

DeepSeek Flash worker
`broker:deepseek-official-flash-ro-572a59b0e735c236:01a20304-7c4a-7883-9cca-34334a0f4b19`
supplied the four-case strict interpolation proof and the accepted
`Finset.mem_filter`/`and_imp` reduction.  The capture-safe FO lifting,
environment lemma, semantic equivalence, and `OnlyAdom` proof were reviewed
and compiled locally.
-/

namespace RV.Extensions

noncomputable section

variable {σ : Vocabulary}

/-! ## Strict interpolation for finite filtered sets -/

theorem exists_strict_between_finsets_iff (L U : Finset ℝ) :
    (∃ x : ℝ, (∀ l ∈ L, l < x) ∧ (∀ u ∈ U, x < u)) ↔
      ∀ l ∈ L, ∀ u ∈ U, l < u := by
  constructor
  · rintro ⟨x, hxL, hxU⟩ l hl u hu
    exact lt_trans (hxL l hl) (hxU u hu)
  · intro h
    by_cases hL : L.Nonempty
    · by_cases hU : U.Nonempty
      · let l := L.max' hL
        let u := U.min' hU
        have hlu : l < u :=
          h l (Finset.max'_mem L hL) u (Finset.min'_mem U hU)
        refine ⟨(l + u) / 2, ?_, ?_⟩
        · intro a ha
          have hal : a ≤ l := Finset.le_max' L a ha
          linarith
        · intro b hb
          have hub : u ≤ b := Finset.min'_le U b hb
          linarith
      · refine ⟨L.max' hL + 1, ?_, ?_⟩
        · intro l hl
          have := Finset.le_max' L l hl
          linarith
        · intro u hu
          exact False.elim (hU ⟨u, hu⟩)
    · by_cases hU : U.Nonempty
      · refine ⟨U.min' hU - 1, ?_, ?_⟩
        · intro l hl
          exact False.elim (hL ⟨l, hl⟩)
        · intro u hu
          have := Finset.min'_le U u hu
          linarith
      · refine ⟨0, ?_, ?_⟩
        · intro l hl
          exact False.elim (hL ⟨l, hl⟩)
        · intro u hu
          exact False.elim (hU ⟨u, hu⟩)

theorem exists_strict_between_filtered_iff (B : Finset ℝ)
    (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q] :
    (∃ x : ℝ,
      (∀ l ∈ B, P l → l < x) ∧
      (∀ u ∈ B, Q u → x < u)) ↔
      ∀ l ∈ B, P l → ∀ u ∈ B, Q u → l < u := by
  simpa only [Finset.mem_filter, and_imp] using
    (exists_strict_between_finsets_iff (B.filter P) (B.filter Q))

/-! ## Capture-safe formula patterns -/

/-- Under a fresh inner binder, map a predicate's distinguished variable to
the new `none` and its old variables through two `some` layers. -/
def liftAdomPredicate {V : Type} (P : FOFormula σ (Option V)) :
    FOFormula σ (Option (Option V)) :=
  P.rename (Option.map some)

def lowerUniversal {V : Type} (P : FOFormula σ (Option V)) :
    FOFormula σ (Option V) :=
  FOFormula.allAdom (FOFormula.imp (liftAdomPredicate P)
    (.atom (.lt (.var none) (.var (some none)))))

def upperUniversal {V : Type} (Q : FOFormula σ (Option V)) :
    FOFormula σ (Option V) :=
  FOFormula.allAdom (FOFormula.imp (liftAdomPredicate Q)
    (.atom (.lt (.var (some none)) (.var none))))

/-- `∃ x : ℝ`, every selected active lower bound is below `x`, and `x` is
below every selected active upper bound. -/
def realBetweenMatrix {V : Type}
    (P Q : FOFormula σ (Option V)) : FOFormula σ (Option V) :=
  .conj (lowerUniversal P) (upperUniversal Q)

def realBetweenFormula {V : Type}
    (P Q : FOFormula σ (Option V)) : FOFormula σ V :=
  .ex (realBetweenMatrix P Q)

/-- Every selected active lower bound is below every selected active upper
bound.  Both binders are active-domain binders. -/
def pairwiseSeparatedFormula {V : Type}
    (P Q : FOFormula σ (Option V)) : FOFormula σ V :=
  FOFormula.allAdom (FOFormula.imp P
    (FOFormula.allAdom (FOFormula.imp (liftAdomPredicate Q)
      (.atom (.lt (.var (some none)) (.var none))))))

theorem onlyAdom_rename {V W : Type} (f : V → W)
    {φ : FOFormula σ V} (h : OnlyAdom φ) :
    OnlyAdom (φ.rename f) := by
  induction h generalizing W with
  | atom a => exact .atom _
  | rel r z xs => exact .rel _ _ _
  | time x => exact .time _
  | data x => exact .data _
  | neg h ih => exact .neg (ih f)
  | conj hφ hψ ihφ ihψ => exact .conj (ihφ f) (ihψ f)
  | exAdom h ih => exact .exAdom (ih (Option.map f))

theorem liftAdomPredicate_onlyAdom {V : Type}
    {P : FOFormula σ (Option V)} (hP : OnlyAdom P) :
    OnlyAdom (liftAdomPredicate P) :=
  onlyAdom_rename (Option.map some) hP

theorem lowerUniversal_onlyAdom {V : Type}
    {P : FOFormula σ (Option V)} (hP : OnlyAdom P) :
    OnlyAdom (lowerUniversal P) :=
  onlyAdom_allAdom (onlyAdom_imp
    (liftAdomPredicate_onlyAdom hP) (.atom _))

theorem upperUniversal_onlyAdom {V : Type}
    {Q : FOFormula σ (Option V)} (hQ : OnlyAdom Q) :
    OnlyAdom (upperUniversal Q) :=
  onlyAdom_allAdom (onlyAdom_imp
    (liftAdomPredicate_onlyAdom hQ) (.atom _))

theorem realBetweenMatrix_onlyAdom {V : Type}
    {P Q : FOFormula σ (Option V)}
    (hP : OnlyAdom P) (hQ : OnlyAdom Q) :
    OnlyAdom (realBetweenMatrix P Q) :=
  .conj (lowerUniversal_onlyAdom hP) (upperUniversal_onlyAdom hQ)

theorem pairwiseSeparatedFormula_onlyAdom {V : Type}
    {P Q : FOFormula σ (Option V)}
    (hP : OnlyAdom P) (hQ : OnlyAdom Q) :
    OnlyAdom (pairwiseSeparatedFormula P Q) := by
  exact onlyAdom_allAdom (onlyAdom_imp hP
    (onlyAdom_allAdom (onlyAdom_imp
      (liftAdomPredicate_onlyAdom hQ) (.atom _))))

/-! ## Environment and satisfaction helpers -/

theorem extend_extend_optionMap_some {V : Type} (ν : V → ℝ) (x a : ℝ) :
    (fun o : Option V =>
      extend (extend ν x) a (Option.map some o)) = extend ν a := by
  funext o
  cases o <;> rfl

theorem sat_liftAdomPredicate {V : Type} (M : EventSequence σ) (s : ℝ)
    (ν : V → ℝ) (x a : ℝ) (P : FOFormula σ (Option V)) :
    FOFormula.sat M s (extend (extend ν x) a) (liftAdomPredicate P) ↔
      FOFormula.sat M s (extend ν a) P := by
  rw [liftAdomPredicate, FOFormula.sat_rename]
  rw [extend_extend_optionMap_some]

theorem realBetweenFormula_eliminated {V : Type} (M : EventSequence σ)
    (s : ℝ) (ν : V → ℝ) (P Q : FOFormula σ (Option V)) :
    FOFormula.sat M s ν (realBetweenFormula P Q) ↔
      FOFormula.sat M s ν (pairwiseSeparatedFormula P Q) := by
  classical
  unfold realBetweenFormula realBetweenMatrix lowerUniversal upperUniversal
    pairwiseSeparatedFormula
  simp only [FOFormula.sat, FOFormula.sat_allAdom, sat_imp,
    sat_liftAdomPredicate, ArithAtom.eval, Poly.eval,
    extend_none, extend_some]
  exact exists_strict_between_filtered_iff M.activeDomain
    (fun l => FOFormula.sat M s (extend ν l) P)
    (fun u => FOFormula.sat M s (extend ν u) Q)

/-- A uniform active-domain formula for this real/finite alternation pattern. -/
theorem realBetweenFormula_collapse {V : Type}
    (P Q : FOFormula σ (Option V))
    (hP : OnlyAdom P) (hQ : OnlyAdom Q) :
    ∃ χ : FOFormula σ V, OnlyAdom χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        FOFormula.sat M 0 ν (realBetweenFormula P Q) ↔
          FOFormula.sat M 0 ν χ := by
  exact ⟨pairwiseSeparatedFormula P Q,
    pairwiseSeparatedFormula_onlyAdom hP hQ,
    fun M ν => realBetweenFormula_eliminated M 0 ν P Q⟩

end

end RV.Extensions
