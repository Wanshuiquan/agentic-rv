module

public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler
public import Extensions.UniformTC0.Layout.Bridge

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorWireAddressExpr

open RV.Extensions.UniformTC0.Routes.Machines.NumericExpression

/-- Multiplication by formula-fixed control data, expanded into a fixed
addition expression. -/
def scale {fields powers : Nat} : Nat → Expr fields powers → Expr fields powers
  | 0, _ => .literal 0
  | c+1, x => .add x (scale c x)

@[simp] theorem eval_scale {fields powers : Nat} (c : Nat)
    (x : Expr fields powers) (v : Fin fields → Nat) (e : Fin powers → Nat) :
    (scale c x).eval v e = c * x.eval v e := by
  induction c with
  | zero => simp [scale, Expr.eval]
  | succ c ih => simp [scale, Expr.eval, ih, Nat.succ_mul, Nat.add_comm]

/-- The exact left-to-right mixed-radix formula from `Layout.rank_val`.
Only the capacity factors are runtime dyadic shifts; all schema and variable
radices are fixed finite control. -/
def rank {fields : Nat} (relationSlots argumentSlots variableSlots : Nat)
    (capacity : Fin 1)
    (tag time relation row argument ratPart bit freeVar : Expr fields 1) :
    Expr fields 1 :=
  let a₁ := .add (.shift capacity tag) time
  let a₂ := .add (scale relationSlots a₁) relation
  let a₃ := .add (.shift capacity a₂) row
  let a₄ := .add (scale argumentSlots a₃) argument
  let a₅ := .add (scale 4 a₄) ratPart
  let a₆ := .add (.shift capacity a₅) bit
  .add (scale variableSlots a₆) freeVar

@[simp] theorem eval_rank {fields : Nat}
    (relationSlots argumentSlots variableSlots : Nat)
    (tag time relation row argument ratPart bit freeVar : Expr fields 1)
    (v : Fin fields → Nat) (e : Fin 1 → Nat) :
    (rank relationSlots argumentSlots variableSlots 0 tag time relation row
      argument ratPart bit freeVar).eval v e =
      (((((((tag.eval v e * 2 ^ e 0 + time.eval v e) * relationSlots +
        relation.eval v e) * 2 ^ e 0 + row.eval v e) * argumentSlots +
        argument.eval v e) * 4 + ratPart.eval v e) * 2 ^ e 0 +
        bit.eval v e) * variableSlots + freeVar.eval v e) := by
  simp [rank, Expr.eval]
  ring

end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorWireAddressExpr
