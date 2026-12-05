module

public import Extensions.Structured.NumericFeeds
public import Extensions.Structured.Arithmetic.PolynomialLowering
public import Extensions.Structured.Arithmetic.ComparisonFamily

@[expose] public section

namespace RV.Extensions.Structured

open Arithmetic ThresholdCircuit

noncomputable section

abbrev codedExpression {m : Nat} (e : NatExpr (Fin m × NumericComponent)) :
    NatExpr (Fin (m*3)) := NatExpr.rename numericVariable e

def polynomialLeft {m : Nat} (p q : Poly (Fin m)) : NatCircuitFamily (m*3) :=
  NatCircuitFamily.compile (codedExpression
    (RationalExpression.crossLeft (RationalExpression.lower p) (RationalExpression.lower q)))

def polynomialRight {m : Nat} (p q : Poly (Fin m)) : NatCircuitFamily (m*3) :=
  NatCircuitFamily.compile (codedExpression
    (RationalExpression.crossRight (RationalExpression.lower p) (RationalExpression.lower q)))

def atomFamily {m : Nat} : ArithAtom (Fin m) → NatPredicateCircuitFamily (m*3)
  | .eq p q => (polynomialLeft p q).eq (polynomialRight p q)
  | .ne p q => ((polynomialLeft p q).eq (polynomialRight p q)).not
  | .lt p q => (polynomialLeft p q).lt (polynomialRight p q)
  | .le p q => ((polynomialRight p q).lt (polynomialLeft p q)).not
  | .gt p q => (polynomialRight p q).lt (polynomialLeft p q)
  | .ge p q => ((polynomialLeft p q).lt (polynomialRight p q)).not

private theorem eval_codedExpression {m : Nat}
    (e : NatExpr (Fin m × NumericComponent)) (ν : Fin m → NatRat)
    (env : Fin (m*3) → Nat)
    (h : ∀ v c, env (numericVariable (v,c)) = RationalExpression.environment ν (v,c)) :
    (NatCircuitFamily.compile (codedExpression e)).semantics env =
      e.eval (RationalExpression.environment ν) := by
  rw [NatCircuitFamily.compile_semantics, NatExpr.eval_rename]
  congr 1
  funext ⟨v,c⟩
  exact h v c

theorem atomFamily_correct {m : Nat} (a : ArithAtom (Fin m))
    (ν : Fin m → NatRat) (env : Fin (m*3) → Nat)
    (h : ∀ v c, env (numericVariable (v,c)) = RationalExpression.environment ν (v,c)) :
    (atomFamily a).semantics env ↔ ArithAtom.eval (fun v => (ν v).value) a := by
  have hp : ∀ p q, (polynomialLeft p q).semantics env =
      (RationalExpression.crossLeft (RationalExpression.lower p)
        (RationalExpression.lower q)).eval (RationalExpression.environment ν) :=
    fun p q => eval_codedExpression _ ν env h
  have hq : ∀ p q, (polynomialRight p q).semantics env =
      (RationalExpression.crossRight (RationalExpression.lower p)
        (RationalExpression.lower q)).eval (RationalExpression.environment ν) :=
    fun p q => eval_codedExpression _ ν env h
  have heq : ∀ p q, (polynomialLeft p q).semantics env =
      (polynomialRight p q).semantics env ↔
      Poly.eval (fun v => (ν v).value) p = Poly.eval (fun v => (ν v).value) q := by
    intro p q
    rw [hp, hq]
    exact (RationalExpression.eq_iff_natural ν p q).symm
  have hlt : ∀ p q, (polynomialLeft p q).semantics env <
      (polynomialRight p q).semantics env ↔
      Poly.eval (fun v => (ν v).value) p < Poly.eval (fun v => (ν v).value) q := by
    intro p q
    rw [hp, hq]
    exact (RationalExpression.lt_iff_natural ν p q).symm
  have hgt : ∀ p q, (polynomialRight p q).semantics env <
      (polynomialLeft p q).semantics env ↔
      Poly.eval (fun v => (ν v).value) q < Poly.eval (fun v => (ν v).value) p := by
    intro p q
    rw [hp, hq]
    simpa only [RationalExpression.crossRight] using
      (RationalExpression.lt_iff_natural ν q p).symm
  cases a with
  | eq p q => exact heq p q
  | ne p q => exact not_congr (heq p q)
  | lt p q => exact hlt p q
  | le p q =>
    change (¬ (polynomialRight p q).semantics env < (polynomialLeft p q).semantics env) ↔ _
    rw [hgt]
    exact not_lt
  | gt p q => exact hgt p q
  | ge p q =>
    change (¬ (polynomialLeft p q).semantics env < (polynomialRight p q).semantics env) ↔ _
    rw [hlt]
    exact not_lt

/-- A polynomial arithmetic atom compiled from ordinary input wires. -/
def compileAtom {σ : Vocabulary} {n m N : Nat}
    (a : ArithAtom (Fin m)) (ρ : Fin m → ValueRef σ n N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  subst (numericFeed ρ) ((atomFamily a).circuit N)

theorem compileAtom_correct {σ : Vocabulary} {n m N : Nat}
    (a : ArithAtom (Fin m)) (ρ : Fin m → ValueRef σ n N)
    (x : FixedInput σ n N) (h : x.Valid) :
    (compileAtom a ρ).eval x.wireBits = true ↔
      ArithAtom.eval (fun v => x.refValue (ρ v)) a := by
  rw [compileAtom, eval_subst, (atomFamily a).correct]
  have hc := atomFamily_correct a (fun v => NatRat.ofBinaryRat (x.refRat (ρ v)))
    (inputNat (fun i => (numericFeed ρ i).eval x.wireBits)) (by
      intro v c
      rw [inputNat_numericFeed x h]
      cases c <;> rfl)
  simpa only [NatRat.value_ofBinaryRat, FixedInput.refValue] using hc

theorem depth_compileAtom_le {σ : Vocabulary} {n m N : Nat}
    (a : ArithAtom (Fin m)) (ρ : Fin m → ValueRef σ n N) :
    (compileAtom a ρ).depth ≤ (atomFamily a).depthBound + 4 := by
  exact (depth_subst_le _ _ 4 (depth_numericFeed_le ρ)).trans
    (Nat.add_le_add_right ((atomFamily a).depth_le N) 4)

theorem size_compileAtom_le {σ : Vocabulary} {n m N : Nat}
    (a : ArithAtom (Fin m)) (ρ : Fin m → ValueRef σ n N) :
    (compileAtom a ρ).size ≤ (atomFamily a).sizeBound N * (4+6*N) := by
  exact (size_subst_le _ _ (4+6*N) (by omega) (size_numericFeed_le ρ)).trans
    (Nat.mul_le_mul_right _ ((atomFamily a).size_le N))

theorem compileAtom_size_poly {m : Nat} (a : ArithAtom (Fin m)) :
    PolyBound (fun N => (atomFamily a).sizeBound N * (4+6*N)) :=
  PolyBound.mul (atomFamily a).size_poly
    (PolyBound.add (PolyBound.const 4) (PolyBound.scale 6 PolyBound.id))

end
end RV.Extensions.Structured
