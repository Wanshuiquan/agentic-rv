module

public import Extensions.Structured.Arithmetic.Addition
public import Extensions.Structured.Arithmetic.NaturalExpression

@[expose] public section

/-!
# Polynomially bounded natural-valued circuit vectors

This packages the invariants needed to compose the arithmetic circuits: a
polynomial output width, one uniform constant depth, a polynomial per-output
bit size bound, and exact decoding to a natural-number semantics.
-/

namespace RV.Extensions.Structured.Arithmetic

open RV.Extensions
open RV.Extensions.ThresholdCircuit

/-- A nonnegative function is bounded by one fixed natural polynomial. -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ N, f N ≤ c * (N + 1) ^ k

namespace PolyBound

private theorem pow_le_pow_add (N a b : Nat) :
    (N + 1) ^ a ≤ (N + 1) ^ (a + b) := by
  rw [pow_add]
  have hp : 1 ≤ (N + 1) ^ b := one_le_pow₀ (by omega)
  simpa using Nat.mul_le_mul_left ((N + 1) ^ a) hp

theorem mono {f g : Nat → Nat} (hfg : ∀ N, f N ≤ g N)
    (hg : PolyBound g) : PolyBound f := by
  rcases hg with ⟨c, k, hg⟩
  exact ⟨c, k, fun N => (hfg N).trans (hg N)⟩

theorem const (c : Nat) : PolyBound (fun _ => c) := by
  refine ⟨c, 0, ?_⟩
  intro N
  simp

theorem id : PolyBound (fun N => N) := by
  refine ⟨1, 1, ?_⟩
  intro N
  simp

theorem add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun N => f N + g N) := by
  rcases hf with ⟨cf, kf, hf⟩
  rcases hg with ⟨cg, kg, hg⟩
  refine ⟨cf + cg, kf + kg, ?_⟩
  intro N
  have hfp := pow_le_pow_add N kf kg
  have hgp : (N + 1) ^ kg ≤ (N + 1) ^ (kf + kg) := by
    simpa [Nat.add_comm] using pow_le_pow_add N kg kf
  have h₁ := hf N
  have h₂ := hg N
  nlinarith

theorem mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun N => f N * g N) := by
  rcases hf with ⟨cf, kf, hf⟩
  rcases hg with ⟨cg, kg, hg⟩
  refine ⟨cf * cg, kf + kg, ?_⟩
  intro N
  have h₁ := hf N
  have h₂ := hg N
  calc
    f N * g N ≤ (cf * (N + 1) ^ kf) * (cg * (N + 1) ^ kg) :=
      Nat.mul_le_mul h₁ h₂
    _ = (cf * cg) * (N + 1) ^ (kf + kg) := by
      rw [pow_add]
      ring

theorem succ {f : Nat → Nat} (hf : PolyBound f) :
    PolyBound (fun N => f N + 1) :=
  add hf (const 1)

theorem one_add {f : Nat → Nat} (hf : PolyBound f) :
    PolyBound (fun N => 1 + f N) :=
  add (const 1) hf

theorem scale (c : Nat) {f : Nat → Nat} (hf : PolyBound f) :
    PolyBound (fun N => c * f N) :=
  mul (const c) hf

theorem sum3 {f g h : Nat → Nat}
    (hf : PolyBound f) (hg : PolyBound g) (hh : PolyBound h) :
    PolyBound (fun N => f N + g N + h N) :=
  add (add hf hg) hh

end PolyBound

/-- Input variable `v` occupies the ordinary `N`-bit row selected by the
canonical product equivalence. -/
def inputNat {arity N : Nat} (x : Fin (arity * N) → Bool)
    (v : Fin arity) : Nat :=
  binaryValue (fun k : Fin N => x (finProdFinEquiv (v, k)))

/-- A vector of threshold formulas with exact natural-value semantics. -/
structure NatCircuitFamily (arity : Nat) where
  semantics : (Fin arity → Nat) → Nat
  width : Nat → Nat
  bit : ∀ N, Fin (width N) → ThresholdCircuit (arity * N)
  width_poly : PolyBound width
  depthBound : Nat
  depth_le : ∀ N k, (bit N k).depth ≤ depthBound
  sizeBound : Nat → Nat
  size_poly : PolyBound sizeBound
  size_le : ∀ N k, (bit N k).size ≤ sizeBound N
  correct : ∀ N (x : Fin (arity * N) → Bool),
    binaryValue (fun k => (bit N k).eval x) =
      semantics (inputNat x)

namespace NatCircuitFamily

noncomputable section

/-- One input variable as an exact natural-valued circuit vector. -/
def inputVariable (arity : Nat) (v : Fin arity) : NatCircuitFamily arity where
  semantics env := env v
  width N := N
  bit N k := .input (finProdFinEquiv (v, k))
  width_poly := PolyBound.id
  depthBound := 0
  depth_le := by intros; rfl
  sizeBound _ := 1
  size_poly := PolyBound.const 1
  size_le := by intros; rfl
  correct := by intros; rfl

private theorem lt_two_pow_succ (c : Nat) : c < 2 ^ (c + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [pow_succ]
      have hp := Nat.two_pow_pos (c + 1)
      omega

/-- A fixed natural constant, represented by a fixed padded binary vector. -/
def constant (arity c : Nat) : NatCircuitFamily arity where
  semantics _ := c
  width _ := c + 1
  bit _ k := .const (c.testBit k.val)
  width_poly := PolyBound.const (c + 1)
  depthBound := 0
  depth_le := by intros; rfl
  sizeBound _ := 1
  size_poly := PolyBound.const 1
  size_le := by intros; rfl
  correct := by
    intro N x
    exact binaryValue_testBit (c + 1) c (lt_two_pow_succ c)

/-- Put two child vectors next to each other for a binary arithmetic circuit. -/
def pairFeed {arity N a b : Nat}
    (left : Fin a → ThresholdCircuit (arity * N))
    (right : Fin b → ThresholdCircuit (arity * N)) :
    Fin (a + b) → ThresholdCircuit (arity * N) :=
  Fin.addCases left right

@[simp] theorem eval_pairFeed {arity N a b : Nat}
    (left : Fin a → ThresholdCircuit (arity * N))
    (right : Fin b → ThresholdCircuit (arity * N))
    (x : Fin (arity * N) → Bool) :
    (fun i => (pairFeed left right i).eval x) =
      Fin.addCases (fun i => (left i).eval x) (fun i => (right i).eval x) := by
  funext i
  exact Fin.addCases (motive := fun i =>
      (pairFeed left right i).eval x =
        Fin.addCases (fun j => (left j).eval x) (fun j => (right j).eval x) i)
    (fun j => by simp [pairFeed]) (fun j => by simp [pairFeed]) i

/-- Exact addition closure by substitution into the concrete adder. -/
def add {arity : Nat} (F G : NatCircuitFamily arity) : NatCircuitFamily arity where
  semantics env := F.semantics env + G.semantics env
  width N := additionWidth (F.width N) (G.width N)
  bit N k := subst (pairFeed (F.bit N) (G.bit N))
    (additionBit (F.width N) (G.width N) k)
  width_poly := by
    have hsum := PolyBound.add F.width_poly G.width_poly
    simpa [additionWidth_eq] using PolyBound.scale 2 (PolyBound.succ hsum)
  depthBound := 11 + max F.depthBound G.depthBound
  depth_le := by
    intro N k
    refine (depth_subst_le _ _ (max F.depthBound G.depthBound) ?_).trans ?_
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa [pairFeed] using
          (F.depth_le N j).trans (Nat.le_max_left F.depthBound G.depthBound)
      · intro j
        simpa [pairFeed] using
          (G.depth_le N j).trans (Nat.le_max_right F.depthBound G.depthBound)
    · have ha := depth_additionBit_le (F.width N) (G.width N) k
      omega
  sizeBound N := additionBudget (F.width N) (G.width N) *
    (1 + F.sizeBound N + G.sizeBound N)
  size_poly := by
    have hsum := PolyBound.add F.width_poly G.width_poly
    let L : Nat := 1 + 16 * (1 + 16 * (9 + 4 * 6))
    have hrough : PolyBound (fun N =>
        (1 + 16 * (4 + 2 * 6) + (6 + 2 * L)) +
          2 * (F.width N + G.width N) *
            (1 + (F.width N + G.width N + 1) * L)) := by
      exact PolyBound.add
        (PolyBound.const (1 + 16 * (4 + 2 * 6) + (6 + 2 * L)))
        (PolyBound.mul (PolyBound.scale 2 hsum)
          (PolyBound.one_add
            (PolyBound.mul (PolyBound.succ hsum) (PolyBound.const L))))
    have hbudget : PolyBound (fun N =>
        additionBudget (F.width N) (G.width N)) := by
      apply PolyBound.mono (g := fun N =>
        (1 + 16 * (4 + 2 * 6) + (6 + 2 * L)) +
          2 * (F.width N + G.width N) *
            (1 + (F.width N + G.width N + 1) * L)) ?_ hrough
      intro N
      simp only [additionBudget, L]
      omega
    exact PolyBound.mul hbudget (by
      simpa [Nat.add_assoc] using
        PolyBound.one_add (PolyBound.add F.size_poly G.size_poly))
  size_le := by
    intro N k
    refine (size_subst_le _ _ (1 + F.sizeBound N + G.sizeBound N) ?_ ?_).trans ?_
    · omega
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa [pairFeed] using (F.size_le N j).trans
          (show F.sizeBound N ≤ 1 + F.sizeBound N + G.sizeBound N by omega)
      · intro j
        simpa [pairFeed] using (G.size_le N j).trans
          (show G.sizeBound N ≤ 1 + F.sizeBound N + G.sizeBound N by omega)
    · exact Nat.mul_le_mul_right _ (size_additionBit_le _ _ k)
  correct := by
    intro N x
    simp only [eval_subst]
    rw [additionBit_value]
    simp only [pairFeed, Fin.addCases_left, Fin.addCases_right]
    rw [F.correct N x, G.correct N x]

/-- Exact multiplication closure by substitution into the concrete multiplier. -/
def mul (F G : NatCircuitFamily arity) : NatCircuitFamily arity where
  semantics env := F.semantics env * G.semantics env
  width N := multiplicationWidth (F.width N) (G.width N)
  bit N k := subst (pairFeed (F.bit N) (G.bit N))
    (multiplicationBit (F.width N) (G.width N) k)
  width_poly := by
    have hsum := PolyBound.add F.width_poly G.width_poly
    have hprod := PolyBound.mul F.width_poly G.width_poly
    have hinner := PolyBound.succ hprod
    apply PolyBound.mono
      (fun N => multiplicationWidth_le (F.width N) (G.width N))
    exact PolyBound.mul (PolyBound.succ hsum) (PolyBound.scale 2 hinner)
  depthBound := 12 + max F.depthBound G.depthBound
  depth_le := by
    intro N k
    refine (depth_subst_le _ _ (max F.depthBound G.depthBound) ?_).trans ?_
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa [pairFeed] using
          (F.depth_le N j).trans (Nat.le_max_left F.depthBound G.depthBound)
      · intro j
        simpa [pairFeed] using
          (G.depth_le N j).trans (Nat.le_max_right F.depthBound G.depthBound)
    · have hm := depth_multiplicationBit_le (F.width N) (G.width N) k
      omega
  sizeBound N := multiplicationBudget (F.width N) (G.width N) *
    (1 + F.sizeBound N + G.sizeBound N)
  size_poly := by
    have hsum := PolyBound.add F.width_poly G.width_poly
    have hprod := PolyBound.mul F.width_poly G.width_poly
    let B : Nat → Nat := fun N => 2 * (F.width N * G.width N + 1)
    let W : Nat → Nat := fun N => F.width N * G.width N * B N
    let L : Nat → Nat := fun N =>
      1 + B N * B N * (1 + B N * B N * (9 + 4 * W N))
    have hB : PolyBound B := PolyBound.scale 2 (PolyBound.succ hprod)
    have hW : PolyBound W := PolyBound.mul hprod hB
    have hL : PolyBound L := by
      exact PolyBound.one_add (PolyBound.mul (PolyBound.mul hB hB)
        (PolyBound.one_add (PolyBound.mul (PolyBound.mul hB hB)
          (PolyBound.add (PolyBound.const 9) (PolyBound.scale 4 hW)))))
    have hzero : PolyBound (fun N =>
        1 + B N * B N * (4 + 2 * W N)) := by
      exact PolyBound.one_add (PolyBound.mul (PolyBound.mul hB hB)
        (PolyBound.add (PolyBound.const 4) (PolyBound.scale 2 hW)))
    have hsucc : PolyBound (fun N =>
        6 + 2 * L N + 2 * (F.width N + G.width N) *
          (1 + (F.width N + G.width N + 1) * L N)) := by
      exact PolyBound.add
        (PolyBound.add (PolyBound.const 6) (PolyBound.scale 2 hL))
        (PolyBound.mul (PolyBound.scale 2 hsum)
          (PolyBound.one_add (PolyBound.mul (PolyBound.succ hsum) hL)))
    have hbudget : PolyBound (fun N =>
        multiplicationBudget (F.width N) (G.width N)) := by
      simpa [multiplicationBudget, B, W, L] using
        PolyBound.scale 3 (PolyBound.add hzero hsucc)
    exact PolyBound.mul hbudget (by
      simpa [Nat.add_assoc] using
        PolyBound.one_add (PolyBound.add F.size_poly G.size_poly))
  size_le := by
    intro N k
    refine (size_subst_le _ _ (1 + F.sizeBound N + G.sizeBound N) ?_ ?_).trans ?_
    · omega
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa [pairFeed] using (F.size_le N j).trans
          (show F.sizeBound N ≤ 1 + F.sizeBound N + G.sizeBound N by omega)
      · intro j
        simpa [pairFeed] using (G.size_le N j).trans
          (show G.sizeBound N ≤ 1 + F.sizeBound N + G.sizeBound N by omega)
    · exact Nat.mul_le_mul_right _ (size_multiplicationBit_le _ _ k)
  correct := by
    intro N x
    simp only [eval_subst]
    rw [multiplicationBit_value]
    simp only [pairFeed, Fin.addCases_left, Fin.addCases_right]
    rw [F.correct N x, G.correct N x]

/-- Compile a fixed division-free natural expression to a constant-depth
polynomial family.  The input layout contains one `N`-bit row per variable. -/
def compile {arity : Nat} : NatExpr (Fin arity) → NatCircuitFamily arity
  | .var v => inputVariable arity v
  | .const c => constant arity c
  | .add a b => add (compile a) (compile b)
  | .mul a b => mul (compile a) (compile b)

@[simp] theorem compile_semantics {arity : Nat} (e : NatExpr (Fin arity))
    (env : Fin arity → Nat) :
    (compile e).semantics env = NatExpr.eval env e := by
  induction e with
  | var v => rfl
  | const c => rfl
  | add a b iha ihb => simp [compile, NatExpr.eval, iha, ihb, add]
  | mul a b iha ihb => simp [compile, NatExpr.eval, iha, ihb, mul]

/-- Exact end-to-end semantics of expression compilation. -/
theorem compile_correct {arity N : Nat} (e : NatExpr (Fin arity))
    (x : Fin (arity * N) → Bool) :
    binaryValue (fun k => ((compile e).bit N k).eval x) =
      NatExpr.eval (inputNat x) e := by
  rw [(compile e).correct N x, compile_semantics]

/-- Output width is invariant under renaming variables, including a change in
variable arity. -/
theorem compile_width_rename {m n : Nat} (f : Fin m → Fin n)
    (e : NatExpr (Fin m)) (N : Nat) :
    (compile (NatExpr.rename f e)).width N = (compile e).width N := by
  induction e with
  | var v => rfl
  | const c => rfl
  | add a b iha ihb => simp [NatExpr.rename, compile, add, iha, ihb]
  | mul a b iha ihb => simp [NatExpr.rename, compile, mul, iha, ihb]

/-- The uniform depth budget is independent of variable names and arity. -/
theorem compile_depth_rename {m n : Nat} (f : Fin m → Fin n)
    (e : NatExpr (Fin m)) :
    (compile (NatExpr.rename f e)).depthBound = (compile e).depthBound := by
  induction e with
  | var v => rfl
  | const c => rfl
  | add a b iha ihb => simp [NatExpr.rename, compile, add, iha, ihb]
  | mul a b iha ihb => simp [NatExpr.rename, compile, mul, iha, ihb]

/-- The per-bit size bound is invariant under variable renaming and arity. -/
theorem compile_sizeBound_rename {m n : Nat} (f : Fin m → Fin n)
    (e : NatExpr (Fin m)) (N : Nat) :
    (compile (NatExpr.rename f e)).sizeBound N =
      (compile e).sizeBound N := by
  induction e with
  | var v => rfl
  | const c => rfl
  | add a b iha ihb =>
      simp [NatExpr.rename, compile, add, iha, ihb,
        compile_width_rename f a N, compile_width_rename f b N]
  | mul a b iha ihb =>
      simp [NatExpr.rename, compile, mul, iha, ihb,
        compile_width_rename f a N, compile_width_rename f b N]

end

end NatCircuitFamily

end RV.Extensions.Structured.Arithmetic
