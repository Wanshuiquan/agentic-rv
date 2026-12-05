module

public import Extensions.RQC.Arithmetic.Interface

@[expose] public section

namespace RV

namespace Poly

/-- Capture-free substitution of polynomial expressions for free variables. -/
def substitute {V W : Type} (θ : V → Poly W) : Poly V → Poly W
  | .var v => θ v
  | .const c => .const c
  | .add p q => .add (p.substitute θ) (q.substitute θ)
  | .sub p q => .sub (p.substitute θ) (q.substitute θ)
  | .mul p q => .mul (p.substitute θ) (q.substitute θ)

theorem eval_substitute {V W : Type} (θ : V → Poly W) (ν : W → ℝ) (p : Poly V) :
    (p.substitute θ).eval ν = p.eval (fun v => (θ v).eval ν) := by
  induction p with
  | var v => rfl
  | const c => rfl
  | add p q ihp ihq => simp [substitute, eval, ihp, ihq]
  | sub p q ihp ihq => simp [substitute, eval, ihp, ihq]
  | mul p q ihp ihq => simp [substitute, eval, ihp, ihq]

theorem substitute_rename {U V W : Type} (f : U → V) (θ : V → Poly W) (p : Poly U) :
    (p.rename f).substitute θ = p.substitute (fun v => θ (f v)) := by
  induction p with
  | var v => rfl
  | const c => rfl
  | add p q ihp ihq => simp [rename, substitute, ihp, ihq]
  | sub p q ihp ihq => simp [rename, substitute, ihp, ihq]
  | mul p q ihp ihq => simp [rename, substitute, ihp, ihq]

theorem rename_substitute {U V W : Type} (f : V → W) (θ : U → Poly V) (p : Poly U) :
    (p.substitute θ).rename f = p.substitute (fun v => (θ v).rename f) := by
  induction p with
  | var v => rfl
  | const c => rfl
  | add p q ihp ihq => simp [rename, substitute, ihp, ihq]
  | sub p q ihp ihq => simp [rename, substitute, ihp, ihq]
  | mul p q ihp ihq => simp [rename, substitute, ihp, ihq]

theorem substitute_substitute {U V W : Type} (θ : U → Poly V) (η : V → Poly W)
    (p : Poly U) :
    (p.substitute θ).substitute η = p.substitute (fun v => (θ v).substitute η) := by
  induction p with
  | var v => rfl
  | const c => rfl
  | add p q ihp ihq => simp [substitute, ihp, ihq]
  | sub p q ihp ihq => simp [substitute, ihp, ihq]
  | mul p q ihp ihq => simp [substitute, ihp, ihq]

/-- Replace the distinguished variable by an arbitrary polynomial. -/
def plug {V : Type} (p : Poly (Option V)) (q : Poly V) : Poly V :=
  p.substitute (fun v => match v with | none => q | some w => .var w)

theorem eval_plug {V : Type} (p : Poly (Option V)) (q : Poly V) (ν : V → ℝ) :
    (p.plug q).eval ν = p.eval (extend ν (q.eval ν)) := by
  rw [plug, eval_substitute]
  congr 1
  funext v
  cases v <;> rfl

end Poly

namespace ArithAtom

def substitute {V W : Type} (θ : V → Poly W) : ArithAtom V → ArithAtom W
  | .eq p q => .eq (p.substitute θ) (q.substitute θ)
  | .ne p q => .ne (p.substitute θ) (q.substitute θ)
  | .lt p q => .lt (p.substitute θ) (q.substitute θ)
  | .le p q => .le (p.substitute θ) (q.substitute θ)
  | .gt p q => .gt (p.substitute θ) (q.substitute θ)
  | .ge p q => .ge (p.substitute θ) (q.substitute θ)

theorem eval_substitute {V W : Type} (θ : V → Poly W) (ν : W → ℝ)
    (a : ArithAtom V) :
    (a.substitute θ).eval ν ↔ a.eval (fun v => (θ v).eval ν) := by
  cases a <;> simp only [substitute, eval, Poly.eval_substitute]

end ArithAtom

namespace Extensions.RQC.Arithmetic

theorem PureArithmetic.rename {σ : Vocabulary} {V W : Type}
    {φ : FOFormula σ V} (h : PureArithmetic φ) (f : V → W) :
    PureArithmetic (φ.rename f) := by
  induction h generalizing W with
  | atom a => exact .atom _
  | neg h ih => exact .neg (ih f)
  | conj h k ih ik => exact .conj (ih f) (ik f)
  | ex h ih => exact .ex (ih (Option.map f))

theorem QuantifierFreeArithmetic.rename {σ : Vocabulary} {V W : Type}
    {φ : FOFormula σ V} (h : QuantifierFreeArithmetic φ) (f : V → W) :
    QuantifierFreeArithmetic (φ.rename f) := by
  induction h generalizing W with
  | atom a => exact .atom _
  | neg h ih => exact .neg (ih f)
  | conj h k ih ik => exact .conj (ih f) (ik f)

theorem PureArithmetic.or {σ : Vocabulary} {V : Type} {φ ψ : FOFormula σ V}
    (h : PureArithmetic φ) (k : PureArithmetic ψ) : PureArithmetic (φ.or ψ) :=
  .neg (.conj (.neg h) (.neg k))

theorem QuantifierFreeArithmetic.or {σ : Vocabulary} {V : Type}
    {φ ψ : FOFormula σ V} (h : QuantifierFreeArithmetic φ)
    (k : QuantifierFreeArithmetic ψ) : QuantifierFreeArithmetic (φ.or ψ) :=
  .neg (.conj (.neg h) (.neg k))

end Extensions.RQC.Arithmetic
end RV
