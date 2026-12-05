module

public import Extensions.UniformTC0.LIA.NormalForm

@[expose] public section

/-!
# Explicit boundary for Presburger quantifier elimination

No inhabitant of `QEResult` is postulated here.  Producing one requires a
formal Cooper elimination, including the divisibility atoms introduced during
elimination.  Presburger RQC is a separate embedded-model theorem and does not
by itself provide this pure arithmetic QE result.

This boundary concerns pure integer arithmetic.  It supplies no casts between
integer and real variables and therefore makes no claim about mixed
integer/real arithmetic.
-/

namespace RV.Extensions.UniformTC0.LIA

namespace CoreFormula

/-- Syntactic quantifier-freeness. -/
inductive QuantifierFree : {V : Type u} → CoreFormula V → Prop where
  | atom {V : Type u} (a : CoreAtom V) : QuantifierFree (.atom a)
  | neg {V : Type u} {φ : CoreFormula V} :
      QuantifierFree φ → QuantifierFree (.neg φ)
  | conj {V : Type u} {φ ψ : CoreFormula V} :
      QuantifierFree φ → QuantifierFree ψ → QuantifierFree (.conj φ ψ)

def quantifierRank {V : Type u} : CoreFormula V → Nat
  | .atom _ => 0
  | .neg φ => quantifierRank φ
  | .conj φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | .ex φ => quantifierRank φ + 1

theorem quantifierFree_rank_zero {V : Type u} {φ : CoreFormula V}
    (h : QuantifierFree φ) : quantifierRank φ = 0 := by
  induction h <;> simp_all [quantifierRank]

end CoreFormula

/-- A checked output contract for quantifier elimination of one formula.
The equivalence quantifies over integer valuations. -/
structure QEResult {V : Type u} (φ : CoreFormula V) where
  output : CoreFormula V
  quantifierFree : output.QuantifierFree
  correct : ∀ ν : V → Int, CoreFormula.sat ν output ↔ CoreFormula.sat ν φ

/-- The exact missing arithmetic theorem after the proved normalization. -/
def PresburgerQEObligation : Prop :=
  ∀ {V : Type} (φ : CoreFormula V), Nonempty (QEResult φ)

theorem normalized_qe_correct {V : Type u} (φ : Formula V)
    (q : QEResult (normalize φ)) (ν : V → Int) :
    CoreFormula.sat ν q.output ↔ Formula.sat ν φ := by
  exact (q.correct ν).trans (normalize_correct ν φ)

end RV.Extensions.UniformTC0.LIA
