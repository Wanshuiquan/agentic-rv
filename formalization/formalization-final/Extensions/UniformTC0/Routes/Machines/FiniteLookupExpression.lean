module
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.NumericExpression

/-- A schema-fixed finite table is compiled into finite branching code. -/
def finiteLookup {f p : Nat} : {m : Nat} → (Fin m → Nat) → Expr f p → Expr f p
  | 0, _, _ => .literal 0
  | m+1, table, index => .ifEqual index (.literal 0) (.literal (table 0))
      (finiteLookup (fun i : Fin m => table i.succ) (.predecessor index))

theorem eval_finiteLookup {f p m : Nat} (table : Fin m → Nat) (index : Expr f p)
    (v : Fin f → Nat) (e : Fin p → Nat) (i : Fin m)
    (h : index.eval v e = i.val) :
    (finiteLookup table index).eval v e = table i := by
  induction m generalizing index with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      simp [finiteLookup, Expr.eval, h]
    · intro h
      simp only [finiteLookup, Expr.eval, h, Fin.val_succ, Nat.add_one_ne_zero,
        ↓reduceIte]
      exact ih (fun j => table j.succ) (.predecessor index) j
        (by simp [Expr.eval,h])

end RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
