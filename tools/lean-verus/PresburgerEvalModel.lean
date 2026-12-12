module

public import CrvBlock5.LiaCompiler
import all CrvBlock5.LiaCompiler

@[expose] public section

namespace LeanVerus.Presburger

/-! The representation functions record the finite environment and
snapshot lookup used to interpret the elaborated Lean equations. -/

def envAt (env : List Int) (v : Nat) : Int := (env[v]?).getD 0

def rowsFor (name : String) : List (String × List (List Int)) → List (List Int)
  | [] => []
  | (key, rows) :: rest => if key = name then rows else rowsFor name rest

def holdsRows (rows : List (List Int)) (args : List A) (value : A → Int) : Prop :=
  ∃ (r : Fin rows.length),
    (rows.get r).length = args.length ∧
      ∀ (i : Fin args.length) (h : i.val < (rows.get r).length),
        (rows.get r)[i.val] = value (args.get i)

def valueInWindow (member : Snapshot → Int → Prop) (snapshots : List Snapshot)
    (lo hi : Nat) (a : Int) : Prop :=
  ∃ (k : Fin snapshots.length), lo ≤ k.val ∧ k.val < hi ∧ member (snapshots.get k) a

def compiledBounds {σ : RV.Vocabulary} {V : Type} (p : CRV.LiaCTRAPlan σ V)
    (τ : CRV.IntIndexedTrace σ) (i : Fin τ.len) : Nat × Nat :=
  let h := CRV.windowNonempty τ.clock i p.past p.future p.pastNonnegative p.futureNonnegative
  (CRV.windowLo τ.clock i p.past p.future h, CRV.windowHi τ.clock i p.past p.future h + 1)

theorem compiledBounds_rebase {σ : RV.Vocabulary} {V : Type} (p : CRV.LiaCTRAPlan σ V)
    (τ : CRV.IntIndexedTrace σ) (i : Fin τ.len) :
    let lo := (compiledBounds p τ i).1
    let hi := (compiledBounds p τ i).2
    let w := τ.window i p.past p.future p.pastNonnegative p.futureNonnegative
    let j := τ.windowIndex i p.past p.future p.pastNonnegative p.futureNonnegative
    lo ≤ i.val ∧ i.val < hi ∧ hi ≤ τ.len ∧
      w.len = hi - lo ∧ w.baseIdx = τ.baseIdx + lo ∧ lo + j.val = i.val := by
  let h := CRV.windowNonempty τ.clock i p.past p.future p.pastNonnegative p.futureNonnegative
  let lo := CRV.windowLo τ.clock i p.past p.future h
  let hi := CRV.windowHi τ.clock i p.past p.future h
  have inside : lo ≤ i.val ∧ i.val ≤ hi :=
    CRV.mem_window_interval τ.clock i p.past p.future h
      (CRV.mem_windowSet_self τ.clock i p.pastNonnegative p.futureNonnegative)
  have last : hi < τ.len := CRV.windowHi_lt_len τ.clock i p.past p.future h
  change lo ≤ i.val ∧ i.val < hi + 1 ∧ hi + 1 ≤ τ.len ∧
    hi - lo + 1 = hi + 1 - lo ∧ τ.baseIdx + lo = τ.baseIdx + lo ∧ lo + (i.val - lo) = i.val
  omega

/-- Mathematical interpretation of a one-variable parametric atom. Runtime
period enumeration implements this predicate through the existing Lean
linearization and decision theorems. -/
def paramAtomSat (ν : V → Int) (z : Int) : CRV.ParametricLiaAtom V → Prop
  | .cmp slope bound op => op.eval (CRV.evalParamSlope ν slope * z) (bound.eval ν)
  | .congr slope intercept m _ rem =>
      (CRV.evalParamSlope ν slope * z + intercept.eval ν) % (m : Int) = rem % (m : Int)

def paramSat (ν : V → Int) (z : Int) : CRV.ParametricLiaMatrix V → Prop
  | .atom a => paramAtomSat ν z a
  | .neg p => ¬ paramSat ν z p
  | .conj p q => paramSat ν z p ∧ paramSat ν z q
  | .disj p q => paramSat ν z p ∨ paramSat ν z q

theorem paramAtomSat_iff (ν : V → Int) (z : Int) (a : CRV.ParametricLiaAtom V) :
    paramAtomSat ν z a ↔ (a.instantiate ν).eval z := by
  cases a <;> rfl

theorem paramSat_iff (ν : V → Int) (z : Int) (p : CRV.ParametricLiaMatrix V) :
    paramSat ν z p ↔ (p.instantiate ν).eval z := by
  induction p <;> simp [paramSat, CRV.ParametricLiaMatrix.instantiate, CRV.BoolLIA.eval, paramAtomSat_iff, *]

/-- Solver-independent denotation of a compiled query. The temporal cases
mirror `IntFormula.sat` and `LiaQueryPlan.sat`. The two executable leaves
share those semantics with the affine and parametric LIA models. -/
def compiledSat {σ : RV.Vocabulary} (τ : CRV.IntIndexedTrace σ) (i : Fin τ.len)
    (ν : V → Int) : CRV.LiaExecutableQuery σ V → Prop
  | .affine p => p.sat τ i ν
  | .parametric p => ∃ a : Int, paramSat ν a p
  | .neg p => ¬ compiledSat τ i ν p
  | .conj p q => compiledSat τ i ν p ∧ compiledSat τ i ν q
  | .disj p q => compiledSat τ i ν p ∨ compiledSat τ i ν q
  | .adom p => ∃ a ∈ τ.dataValues, compiledSat τ i (CRV.intExtend ν a) p
  | .prev I p =>
      ∃ _h : 0 < i.val,
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        CRV.containsQ I (τ.ts i - τ.ts j) = true ∧ compiledSat τ j ν p
  | .next I p =>
      ∃ h : i.val + 1 < τ.len,
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        CRV.containsQ I (τ.ts j - τ.ts i) = true ∧ compiledSat τ j ν p
  | .once I p =>
      ∃ j : Fin τ.len, j ≤ i ∧ CRV.containsQ I (τ.ts i - τ.ts j) = true ∧ compiledSat τ j ν p
  | .eventually I p =>
      ∃ j : Fin τ.len, i ≤ j ∧ CRV.containsQ I (τ.ts j - τ.ts i) = true ∧ compiledSat τ j ν p
  | .since I p q =>
      ∃ j : Fin τ.len, j ≤ i ∧ CRV.containsQ I (τ.ts i - τ.ts j) = true ∧ compiledSat τ j ν q ∧
        ∀ k : Fin τ.len, j < k → k ≤ i → compiledSat τ k ν p
  | .until I p q =>
      ∃ j : Fin τ.len, i ≤ j ∧ CRV.containsQ I (τ.ts j - τ.ts i) = true ∧ compiledSat τ j ν q ∧
        ∀ k : Fin τ.len, i ≤ k → k < j → compiledSat τ k ν p

theorem compiledSat_iff {σ : RV.Vocabulary} {V : Type} (τ : CRV.IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) (p : CRV.LiaExecutableQuery σ V) :
    compiledSat τ i ν p ↔ CRV.evalLiaProgram τ i ν p = true := by
  induction p generalizing i with
  | affine p => exact (CRV.evalLiaLocal_sound τ i ν p).symm
  | parametric p =>
    rw [compiledSat, CRV.evalLiaProgram, CRV.tieredLiaDecide1_sound]
    exact exists_congr fun z => paramSat_iff ν z p
  | neg p ih =>
    have h := ih i ν
    cases he : CRV.evalLiaProgram τ i ν p <;> simp [he] at h
    · simp [compiledSat, CRV.evalLiaProgram, he, h]
    · simp [compiledSat, CRV.evalLiaProgram, he, h]
  | conj p q ihp ihq | disj p q ihp ihq => simp [compiledSat, CRV.evalLiaProgram, ihp, ihq]
  | adom p ih => simp [compiledSat, CRV.evalLiaProgram, List.any_eq_true, ih]
  | prev I p ih | next I p ih =>
    simp only [compiledSat, CRV.evalLiaProgram]
    split <;> simp_all [Bool.and_eq_true]
  | once I p ih | eventually I p ih =>
    simp [compiledSat, CRV.evalLiaProgram, List.any_eq_true, ih, and_assoc]
  | since I p q ihp ihq | «until» I p q ihp ihq =>
    simp only [compiledSat, CRV.evalLiaProgram, List.any_eq_true, List.all_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, CRV.liaBoolWhen_iff,
      ihp, ihq, and_assoc, and_imp, true_implies]

/-- Restrict both the timestamp range and the active data domain to the very
same Lean slice. The Rust representation can retain absolute positions
inside the slice because its timepoint reads add the original base index. -/
def planSat {σ : RV.Vocabulary} (p : CRV.LiaCTRAPlan σ V) (τ : CRV.IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) : Prop :=
  let w := τ.window i p.past p.future p.pastNonnegative p.futureNonnegative
  let j := τ.windowIndex i p.past p.future p.pastNonnegative p.futureNonnegative
  compiledSat w j ν p.body

theorem planSat_iff {σ : RV.Vocabulary} {V : Type} (p : CRV.LiaCTRAPlan σ V) (τ : CRV.IntIndexedTrace σ)
    (i : Fin τ.len) (ν : V → Int) : planSat p τ i ν ↔ CRV.evalLiaPlan p τ i ν = true := by
  simpa only [planSat, CRV.evalLiaPlan] using compiledSat_iff _ _ ν p.body

theorem planSat_sound {σ : RV.Vocabulary} {V : Type} (p : CRV.LiaCTRAPlan σ V) (τ : CRV.IntIndexedTrace σ)
    (source : CRV.IntFormula σ V) (h : CRV.compileLIA source = .ok p)
    (i : Fin τ.len) (ν : V → Int) : planSat p τ i ν ↔ source.sat τ i ν :=
  (planSat_iff p τ i ν).trans (CRV.compileLIA_sound source p h τ i ν)

end LeanVerus.Presburger
