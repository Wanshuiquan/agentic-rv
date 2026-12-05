module

public import Logic

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic

/-- Division-free natural arithmetic used by the binary circuit compiler. -/
inductive NatExpr (V : Type) : Type where
  | var : V → NatExpr V
  | const : Nat → NatExpr V
  | add : NatExpr V → NatExpr V → NatExpr V
  | mul : NatExpr V → NatExpr V → NatExpr V

namespace NatExpr

def eval {V : Type} (ν : V → Nat) : NatExpr V → Nat
  | .var v => ν v
  | .const c => c
  | .add a b => eval ν a + eval ν b
  | .mul a b => eval ν a * eval ν b

def rename {V W : Type} (f : V → W) : NatExpr V → NatExpr W
  | .var v => .var (f v)
  | .const c => .const c
  | .add a b => .add (rename f a) (rename f b)
  | .mul a b => .mul (rename f a) (rename f b)

@[simp] theorem eval_rename {V W : Type} (f : V → W) (ν : W → Nat) (a : NatExpr V) :
    eval ν (rename f a) = eval (fun v => ν (f v)) a := by
  induction a <;> simp_all [eval, rename]

/-- A budget parameter that includes the bit widths of constants and is
independent of variable names. -/
def complexity {V : Type} : NatExpr V → Nat
  | .var _ => 1
  | .const c => c.bits.length + 1
  | .add a b => complexity a + complexity b + 1
  | .mul a b => complexity a + complexity b + 1

@[simp] theorem complexity_rename {V W : Type} (f : V → W) (a : NatExpr V) :
    complexity (rename f a) = complexity a := by
  induction a <;> simp_all [complexity, rename]

theorem complexity_pos {V : Type} (a : NatExpr V) : 0 < complexity a := by
  cases a <;> simp [complexity]

end NatExpr
end RV.Extensions.Structured.Arithmetic
