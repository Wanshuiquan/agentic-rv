module

public import Extensions.RQC.Syntax.Compiler.TwoGraph

@[expose] public section

/-! # The constant-zero candidate -/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section

variable {σ : Vocabulary}

/-- Replace the erased target by zero and project every other variable. -/
def zeroSubst {W U : Type} (C : Erasure W U) (x : W) : Poly U :=
  if hx : C.target.test x = true then .const 0
  else .var (C.project x (Bool.eq_false_of_not_eq_true hx))

theorem eval_zeroSubst {W U : Type} (C : Erasure W U) (μ : U → ℝ) :
    (fun x => (zeroSubst C x).eval μ) = C.sourceVal μ 0 := by
  funext x
  by_cases hx : C.target.test x = true
  · simp [zeroSubst, Erasure.sourceVal, Poly.eval, hx]
  · simp [zeroSubst, Erasure.sourceVal, Poly.eval, hx]

def zeroLeaf : LeafCompiler σ := fun C a => .atom (a.substitute (zeroSubst C))

def compileZero {W U : Type} (C : Erasure W U) (φ : FOFormula σ W) :
    FOFormula σ U := compileFormula zeroLeaf C φ

theorem compileZero_onlyAdom {W U : Type} (C : Erasure W U)
    {φ : FOFormula σ W} (hφ : OnlyAdom φ)
    (hdb : Syntax.NoTargetDBWith C.target φ) :
    OnlyAdom (compileZero C φ) := by
  exact compileFormula_onlyAdom zeroLeaf (fun C a => .atom _) C hφ hdb

theorem compileZero_sat {W U : Type} (C : Erasure W U)
    {φ : FOFormula σ W} (hφ : OnlyAdom φ)
    (hdb : Syntax.NoTargetDBWith C.target φ)
    (M : EventSequence σ) (μ : U → ℝ) :
    FOFormula.sat M 0 μ (compileZero C φ) ↔
      FOFormula.sat M 0 (C.sourceVal μ 0) φ := by
  apply compileFormula_sat zeroLeaf C hφ hdb M 0 μ 0
  intro W' U' C' a μ'
  change a.eval (C'.sourceVal μ' 0) ↔
    (a.substitute (zeroSubst C')).eval μ'
  rw [ArithAtom.eval_substitute, eval_zeroSubst]

end

end RV.Extensions.RQC.Syntax.Compiler
