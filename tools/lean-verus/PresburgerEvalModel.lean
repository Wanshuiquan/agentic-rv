module

public import CrvBlock5.LiaCompiler
public import CrvBlock5.LiaSymbolicElim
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

/-- Admission and environment length are representation predicates in the Rust ABI.
The trace index maps to Lean's bounded index at the evaluator boundary. -/
def planEvalAdmission (planValid traceValid : Prop) (anchor len supplied needed : Nat) : Prop :=
  planValid ∧ traceValid ∧ anchor < len ∧ needed ≤ supplied

def planEvalResult {σ : RV.Vocabulary} {V : Type} (p : CRV.LiaCTRAPlan σ V)
    (τ : CRV.IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) (answer : Bool) : Prop :=
  answer = true ↔ planSat p τ i ν

theorem planEvalResult_iff {σ : RV.Vocabulary} {V : Type} (p : CRV.LiaCTRAPlan σ V)
    (τ : CRV.IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int) (answer : Bool) :
    planEvalResult p τ i ν answer ↔ answer = CRV.evalLiaPlan p τ i ν := by
  unfold planEvalResult
  rw [planSat_iff]
  cases answer <;> cases CRV.evalLiaPlan p τ i ν <;> simp

/-- Abstract the two Rust representation guards in the compiler's semantic
postcondition. Lean's finite event index discharges the anchor range. -/
def compiledEvalCorrect {σ : RV.Vocabulary} {V : Type}
    (source : CRV.IntFormula σ V) (p : CRV.LiaCTRAPlan σ V)
    (traceValid : CRV.IntIndexedTrace σ → Prop)
    (supplied : (V → Int) → Nat) (needed : Nat) : Prop :=
  ∀ (τ : CRV.IntIndexedTrace σ) (i : Fin τ.len) (ν : V → Int),
    traceValid τ → needed ≤ supplied ν → (planSat p τ i ν ↔ source.sat τ i ν)

theorem compiledEvalCorrect_of_compile {σ : RV.Vocabulary} {V : Type}
    (source : CRV.IntFormula σ V) (p : CRV.LiaCTRAPlan σ V)
    (h : CRV.compileLIA source = .ok p) (traceValid : CRV.IntIndexedTrace σ → Prop)
    (supplied : (V → Int) → Nat) (needed : Nat) :
    compiledEvalCorrect source p traceValid supplied needed := by
  intro τ i ν _ _
  exact planSat_sound p τ source h i ν

/-- The extra admission and exact machine arity are representation premises,
which the mathematical correctness theorem does not prove. -/
def compileResult {Plan Error : Type} (admitted : Plan → Prop)
    (arity : Plan → Nat) (sourceArity : Nat) (correct : Plan → Prop) :
    Except Error Plan → Prop
  | .ok p => admitted p ∧ arity p = sourceArity ∧ correct p
  | .error _ => True

inductive PlanEvalFault where
  | malformedEnv

/-- This records the existing Rust contract for read-only comparison. It
does not assert that the runtime always succeeds: allocation errors can
escape the current implementation even on admitted plans. -/
def planTryEvalContract (planValid traceValid : Prop) (anchor len supplied needed : Nat)
    (meaning : Bool) (res : Except PlanEvalFault Bool) : Prop :=
  (planEvalAdmission planValid traceValid anchor len supplied needed → res = .ok meaning) ∧
  (planValid ∧ traceValid ∧ anchor < len ∧ supplied < needed → res = .error .malformedEnv)

/-- The unit comparisons accepted in an unbounded one-sided projection.
    Both children must pass the same check, including under disjunction. -/
def unitTailUniform (positive : Bool) : CRV.QFIntFormula.UnitIntFormula V → Bool
  | .atom (.unitCmp .ne _) => true
  | .atom (.unitCmp .gt _) | .atom (.unitCmp .ge _) => positive
  | .atom (.unitCmp .lt _) | .atom (.unitCmp .le _) => !positive
  | .conj p q | .disj p q => unitTailUniform positive p && unitTailUniform positive q
  | _ => false

private def unitTailRadius (ν : V → Int) : CRV.QFIntFormula.UnitIntFormula V → Int
  | .atom (.unitCmp _ g) => |g.eval ν|
  | .conj p q | .disj p q => max (unitTailRadius ν p) (unitTailRadius ν q)
  | _ => 0

private theorem unitTailRadius_nonneg (ν : V → Int) (p : CRV.QFIntFormula.UnitIntFormula V) :
    0 ≤ unitTailRadius ν p := by
  induction p with
  | atom a => cases a <;> simp [unitTailRadius, abs_nonneg]
  | neg p _ => rfl
  | conj p q hp _ | disj p q hp _ =>
      exact hp.trans (le_max_left (unitTailRadius ν p) (unitTailRadius ν q))

private theorem unitTail_sat (ν : V → Int) (z : Int) (positive : Bool)
    (p : CRV.QFIntFormula.UnitIntFormula V) (hu : unitTailUniform positive p = true)
    (hz : unitTailRadius ν p < if positive then z else -z) :
    p.sat ν z := by
  induction p with
  | atom a =>
      cases a with
      | unitCmp op g =>
          have hl := neg_abs_le (g.eval ν)
          have hr := le_abs_self (g.eval ν)
          cases positive <;> cases op <;>
            simp [unitTailUniform, unitTailRadius, CRV.QFIntFormula.UnitIntFormula.sat,
              CRV.QFIntFormula.UnitIntAtom.eval, CRV.CmpOp.eval] at hu hz ⊢ <;> omega
      | freeCmp _ _ | unitCongr _ _ _ _ | freeCongr _ _ _ _ => simp [unitTailUniform] at hu
  | neg p _ => simp [unitTailUniform] at hu
  | conj p q hp hq | disj p q hp hq =>
      have huv : unitTailUniform positive p = true ∧ unitTailUniform positive q = true := by
        simpa only [unitTailUniform, Bool.and_eq_true] using hu
      have hl := hp huv.1 ((le_max_left (unitTailRadius ν p) (unitTailRadius ν q)).trans_lt hz)
      have hr := hq huv.2 ((le_max_right (unitTailRadius ν p) (unitTailRadius ν q)).trans_lt hz)
      first | exact And.intro hl hr | exact Or.inl hl

/-- An accepted formula has a witness on the indicated tail in the congruence
    class of zero, for every positive modulus. This is the divisibility atom
    conjoined with the scaled formula in `CRV.QFIntFormula.symbolicElimLia1`. -/
theorem unitTail_multiple (ν : V → Int) (p : CRV.QFIntFormula.UnitIntFormula V)
    (positive : Bool) (hu : unitTailUniform positive p = true)
    (period : Nat) (hperiod : 0 < period) :
    ∃ k : Int, (CRV.QFIntFormula.UnitIntFormula.conj
      (.atom (.unitCongr (.const 0) period hperiod 0)) p).sat ν ((period : Int) * k) := by
  let r := unitTailRadius ν p
  have hr := unitTailRadius_nonneg ν p
  have hperiodInt : (1 : Int) ≤ (period : Int) := by omega
  have hb : r + 1 ≤ (period : Int) * (r + 1) := by
    simpa using Int.mul_le_mul_of_nonneg_right hperiodInt (by omega : 0 ≤ r + 1)
  let k := if positive then r + 1 else -(r + 1)
  refine ⟨k, ?_, unitTail_sat ν _ positive p hu ?_⟩
  · simp [CRV.QFIntFormula.UnitIntFormula.sat, CRV.QFIntFormula.UnitIntAtom.eval, CRV.ConstIntAffineExpr.eval]
  · cases positive with
    | false =>
        change r < -((period : Int) * -(r + 1))
        rw [Int.mul_neg, neg_neg]
        omega
    | true =>
        change r < (period : Int) * (r + 1)
        omega

/-- The optimization can return a true formula for an accepted scaled query.
    The existing scaling theorem relates the integer multiplier back to a
    witness for the unscaled query. -/
theorem scaled_unitTail_elim_true (p : CRV.QFIntFormula (Option V)) (positive : Bool)
    (hu : unitTailUniform positive (CRV.QFIntFormula.UnitIntFormula.scaleFormula p.coeffLcm p) = true)
    (ν : V → Int) :
    (CRV.QFIntFormula.symbolicElimLia1 p).sat ν := by
  obtain ⟨z, _, hz⟩ := unitTail_multiple ν _ positive hu p.coeffLcm p.coeffLcm_pos
  apply (CRV.QFIntFormula.symbolicElimLia1_sound p ν).mpr
  exact ⟨z, (CRV.QFIntFormula.UnitIntFormula.scaleFormula_sound p.coeffLcm p.coeffLcm_pos p dvd_rfl ν z).mp hz⟩

def unitTailAccepted (f : CRV.QFIntFormula.UnitIntFormula V) (scale cap : Nat) : Bool :=
  decide (0 < scale ∧ scale ≤ cap) && (unitTailUniform true f || unitTailUniform false f)

theorem unitTailAccepted_sound (f : CRV.QFIntFormula.UnitIntFormula V) (scale cap : Nat)
    (accepted : unitTailAccepted f scale cap = true) :
    ∀ ν : V → Int, ∃ k : Int, f.sat ν (k * (scale : Int)) := by
  simp only [unitTailAccepted, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at accepted
  obtain ⟨⟨positive, _⟩, side⟩ := accepted
  have uniform : ∃ up, unitTailUniform up f = true :=
    side.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  obtain ⟨up, h⟩ := uniform
  intro ν
  obtain ⟨k, _, hk⟩ := unitTail_multiple ν f up h scale positive
  exact ⟨k, by rw [Int.mul_comm]; exact hk⟩

/-- A witness on the slice with outer coordinate zero also satisfies the
original projection. No conclusion follows from an empty slice. -/
theorem zeroSlice_sound {σ : RV.Vocabulary} {V : Type}
    (q : CRV.LiaQueryPlan σ (Option (Option V))) (ν : V → Int)
    (τ : CRV.IntIndexedTrace σ) (i : Fin τ.len)
    (h : ∃ z, q.sat τ i (CRV.intExtend (CRV.intExtend ν 0) z)) :
    (CRV.LiaQueryPlan.project (.project q)).sat τ i ν := by
  rw [CRV.LiaQueryPlan.sat]
  exact ⟨0, by rw [CRV.LiaQueryPlan.sat]; exact h⟩

/-- Use the same scaled formula and divisibility atom as symbolic Cooper
    elimination. Each candidate is substituted into this whole formula. -/
def liaStreamUnit (p : CRV.QFIntFormula (Option V)) : CRV.QFIntFormula.UnitIntFormula V :=
  .conj (.atom (.unitCongr (.const 0) p.coeffLcm p.coeffLcm_pos 0))
    (CRV.QFIntFormula.UnitIntFormula.scaleFormula p.coeffLcm p)

/-- The base residues and the inclusive radius-period neighborhood of every
    symbolic cut. The period is the period of the scaled formula including
    the divisibility atom. -/
def liaStreamCandidates (cuts : List (CRV.ConstIntAffineExpr V)) (period : Nat) :
    List (CRV.ConstIntAffineExpr V) :=
  ((List.range period).map (fun r : Nat => CRV.ConstIntAffineExpr.const (r : Int))) ++
    cuts.flatMap (fun g => (List.range (2 * period + 1)).map
      (fun k : Nat => CRV.ConstIntAffineExpr.add g (.const ((k : Int) - (period : Int)))))

private theorem liaStream_elim_sat (p : CRV.QFIntFormula (Option V)) (ν : V → Int) :
    (CRV.QFIntFormula.symbolicElimLia1 p).sat ν ↔
      ∃ t ∈ liaStreamCandidates (liaStreamUnit p).cuts (liaStreamUnit p).period,
        ((liaStreamUnit p).subst t).sat ν := by
  change (CRV.QFIntFormula.orAll
    ((liaStreamCandidates (liaStreamUnit p).cuts (liaStreamUnit p).period).map
      (fun t => (liaStreamUnit p).subst t))).sat ν ↔ _
  simp only [CRV.QFIntFormula.sat_orAll, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨_, ⟨t, ht, rfl⟩, h⟩

/-- The parameter of the outer existential may encode a tuple of any length.
A search can process one inner Cooper candidate at a time for the entire
positive existential block. -/
theorem liaStreamBlock_exists {Assignments : Type}
    (p : CRV.QFIntFormula (Option V)) (env : Assignments → V → Int) :
    (∃ t ∈ liaStreamCandidates (liaStreamUnit p).cuts (liaStreamUnit p).period,
      ∃ outer : Assignments, ((liaStreamUnit p).subst t).sat (env outer)) ↔
    ∃ (outer : Assignments) (inner : Int), p.sat (CRV.intExtend (env outer) inner) := by
  constructor
  · rintro ⟨t, ht, outer, h⟩
    have hh := (liaStream_elim_sat p (env outer)).mpr ⟨t, ht, h⟩
    obtain ⟨inner, hInner⟩ := (CRV.QFIntFormula.symbolicElimLia1_sound p _).mp hh
    exact ⟨outer, inner, hInner⟩
  · rintro ⟨outer, inner, h⟩
    have hh := (CRV.QFIntFormula.symbolicElimLia1_sound p (env outer)).mpr ⟨inner, h⟩
    obtain ⟨t, ht, hOuter⟩ := (liaStream_elim_sat p _).mp hh
    exact ⟨t, ht, outer, hOuter⟩

/-- Two consecutive existential projections commute with the finite
    disjunction of first-layer Cooper candidates. Each iteration substitutes
    one candidate and tests for an outer witness in the resulting formula. -/
theorem liaStreamTwo_exists (p : CRV.QFIntFormula (Option (Option V))) (ν : V → Int) :
    (∃ t ∈ liaStreamCandidates (liaStreamUnit p).cuts (liaStreamUnit p).period,
      ∃ outer : Int, ((liaStreamUnit p).subst t).sat (CRV.intExtend ν outer)) ↔
    ∃ outer inner : Int, p.sat (CRV.intExtend (CRV.intExtend ν outer) inner) :=
  liaStreamBlock_exists p (CRV.intExtend ν)

/-- A short-circuiting Boolean scan can use any correct one-variable decision
    on each substituted formula. The premise is over every enumerated
    candidate and includes the correctness of its final existential test. -/
theorem liaStreamTwo_any (p : CRV.QFIntFormula (Option (Option V))) (ν : V → Int)
    (decideOuter : CRV.QFIntFormula (Option V) → Bool)
    (hdecide : ∀ t ∈ liaStreamCandidates (liaStreamUnit p).cuts (liaStreamUnit p).period,
      decideOuter ((liaStreamUnit p).subst t) = true ↔
        ∃ outer : Int, ((liaStreamUnit p).subst t).sat (CRV.intExtend ν outer)) :
    (liaStreamCandidates (liaStreamUnit p).cuts (liaStreamUnit p).period).any
      (fun t => decideOuter ((liaStreamUnit p).subst t)) = true ↔
      ∃ outer inner : Int, p.sat (CRV.intExtend (CRV.intExtend ν outer) inner) := by
  rw [← liaStreamTwo_exists p ν, List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (hdecide t ht).mp h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (hdecide t ht).mpr h⟩

/-- The divisibility atom makes every surviving substitution sound, including
    for extra candidates that a conservative stream visits. -/
private theorem liaStream_subst_sound (p : CRV.QFIntFormula (Option V))
    (ν : V → Int) (t : CRV.ConstIntAffineExpr V)
    (ht : ((liaStreamUnit p).subst t).sat ν) :
    ∃ z : Int, p.sat (CRV.intExtend ν z) := by
  rw [CRV.QFIntFormula.UnitIntFormula.subst_sat] at ht
  have hdiv : ((t.eval ν + 0) % (p.coeffLcm : Int)) = 0 % (p.coeffLcm : Int) := ht.1
  have hscale : (CRV.QFIntFormula.UnitIntFormula.scaleFormula p.coeffLcm p).sat ν (t.eval ν) := ht.2
  simp only [add_zero, Int.zero_emod, ← Int.dvd_iff_emod_eq_zero] at hdiv
  obtain ⟨z, hz⟩ := hdiv
  rw [hz] at hscale
  exact ⟨z, (CRV.QFIntFormula.UnitIntFormula.scaleFormula_sound p.coeffLcm
    p.coeffLcm_pos p dvd_rfl ν z).mp hscale⟩

private theorem liaStream_candidate_cover (original cuts : List (CRV.ConstIntAffineExpr V))
    (period : Nat) (ν : V → Int)
    (hcover : ∀ g ∈ original, ∃ c ∈ cuts, c.eval ν = g.eval ν)
    (t : CRV.ConstIntAffineExpr V) (ht : t ∈ liaStreamCandidates original period) :
    ∃ t' ∈ liaStreamCandidates cuts period, t'.eval ν = t.eval ν := by
  rw [liaStreamCandidates, List.mem_append] at ht
  rcases ht with hbase | hoffset
  · exact ⟨t, List.mem_append_left _ hbase, rfl⟩
  · obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp hoffset
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c, hc, hEval⟩ := hcover g hg
    refine ⟨.add c (.const ((k : Int) - (period : Int))), List.mem_append_right _ ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
    · simp [CRV.ConstIntAffineExpr.eval, hEval]

/-- Canonicalization and duplicate removal are admissible whenever they cover
    the evaluated value of every original cut for every outer valuation.
    Candidate offsets still use the joint period of the scaled formula. -/
theorem liaStreamTwo_cover (p : CRV.QFIntFormula (Option (Option V))) (ν : V → Int)
    (cuts : List (CRV.ConstIntAffineExpr (Option V)))
    (hcover : ∀ (outer : Int) (g : CRV.ConstIntAffineExpr (Option V)),
      g ∈ (liaStreamUnit p).cuts →
      ∃ c ∈ cuts, c.eval (CRV.intExtend ν outer) = g.eval (CRV.intExtend ν outer)) :
    (∃ t ∈ liaStreamCandidates cuts (liaStreamUnit p).period,
      ∃ outer : Int, ((liaStreamUnit p).subst t).sat (CRV.intExtend ν outer)) ↔
    ∃ outer inner : Int, p.sat (CRV.intExtend (CRV.intExtend ν outer) inner) := by
  constructor
  · rintro ⟨t, _, outer, ht⟩
    obtain ⟨inner, hInner⟩ := liaStream_subst_sound p (CRV.intExtend ν outer) t ht
    exact ⟨outer, inner, hInner⟩
  · intro h
    obtain ⟨t, ht, outer, hOuter⟩ := (liaStreamTwo_exists p ν).mpr h
    obtain ⟨t', ht', he⟩ := liaStream_candidate_cover _ cuts _ (CRV.intExtend ν outer)
      (hcover outer) t ht
    refine ⟨t', ht', outer, ?_⟩
    rw [CRV.QFIntFormula.UnitIntFormula.subst_sat] at hOuter ⊢
    rw [he]
    exact hOuter

/-- A fixed outer valuation is preserved by the same cut coverage premise
used for two existential projections. -/
theorem liaStreamPoint_cover (p : CRV.QFIntFormula (Option V)) (ν : V → Int)
    (cuts : List (CRV.ConstIntAffineExpr V))
    (hcover : ∀ g ∈ (liaStreamUnit p).cuts, ∃ c ∈ cuts, c.eval ν = g.eval ν) :
    (∃ t ∈ liaStreamCandidates cuts (liaStreamUnit p).period,
      ((liaStreamUnit p).subst t).sat ν) ↔
    ∃ z : Int, p.sat (CRV.intExtend ν z) := by
  constructor
  · rintro ⟨t, _, ht⟩
    exact liaStream_subst_sound p ν t ht
  · intro h
    obtain ⟨t, ht, hsat⟩ := (liaStream_elim_sat p ν).mp
      ((CRV.QFIntFormula.symbolicElimLia1_sound p ν).mpr h)
    obtain ⟨t', ht', he⟩ := liaStream_candidate_cover _ cuts _ ν hcover t ht
    refine ⟨t', ht', ?_⟩
    rw [CRV.QFIntFormula.UnitIntFormula.subst_sat] at hsat ⊢
    rw [he]
    exact hsat

/-- The outer scan can visit base residues and the inclusive radius-period
neighborhood of every cut, with no ordering or deduplication prerequisite. -/
def liaStreamOuterSamples (cuts : List Int) (period : Nat) : List Int :=
  ((List.range period).map (fun r : Nat => (r : Int))) ++
    cuts.flatMap (fun c => (List.range (2 * period + 1)).map
      (fun k : Nat => c + ((k : Int) - (period : Int))))

private theorem liaStream_blocks_length {α β : Type} (cuts : List α) (width : Nat)
    (point : α → Nat → β) :
    (cuts.flatMap (fun c => (List.range width).map (point c))).length = cuts.length * width := by
  induction cuts with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Number of inner substitutions in a complete pass, before early exits. -/
theorem liaStreamCandidates_length (cuts : List (CRV.ConstIntAffineExpr V)) (M : Nat) :
    (liaStreamCandidates cuts M).length = M + cuts.length * (2 * M + 1) := by
  simp only [liaStreamCandidates, List.length_append, List.length_map, List.length_range]
  congr 1
  exact liaStream_blocks_length cuts _ (fun g k =>
    CRV.ConstIntAffineExpr.add g (.const ((k : Int) - (M : Int))))

/-- Number of outer probes when every cut neighborhood is scanned. -/
theorem liaStreamOuterSamples_length (cuts : List Int) (M : Nat) :
    (liaStreamOuterSamples cuts M).length = M + cuts.length * (2 * M + 1) := by
  simp only [liaStreamOuterSamples, List.length_append, List.length_map, List.length_range]
  congr 1
  exact liaStream_blocks_length cuts _ (fun c k => c + ((k : Int) - (M : Int)))

private theorem liaStream_block_mem (M : Nat) {cur y : Int} {rest : List Int}
    (hy : y ∈ CRV.liaBlocks M cur rest) :
    ∃ c ∈ cur :: rest, ∃ k : Nat, k ≤ M ∧ y = c + (k : Int) := by
  induction rest generalizing cur with
  | nil =>
      simp only [CRV.liaBlocks, List.mem_map, List.mem_range] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      exact ⟨cur, by simp, k, by omega, rfl⟩
  | cons next rest ih =>
      simp only [CRV.liaBlocks, List.mem_append, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨k, hk, rfl⟩ | hnext
      · exact ⟨cur, by simp, k, by omega, rfl⟩
      · obtain ⟨c, hc, k, hk, he⟩ := ih hnext
        exact ⟨c, List.mem_cons_of_mem _ hc, k, hk, he⟩

private theorem liaStream_outer_mem (cuts : List Int) (M : Nat) {y : Int}
    (hy : y ∈ CRV.buildLiaSamples cuts M) :
    y ∈ liaStreamOuterSamples cuts M := by
  unfold CRV.buildLiaSamples at hy
  cases hsorted : CRV.sortDedup cuts with
  | nil =>
      rw [hsorted] at hy
      exact List.mem_append_left _ hy
  | cons first rest =>
      rw [hsorted] at hy
      rcases List.mem_append.mp hy with hleft | hblocks
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hleft
        have hk' : k < M := List.mem_range.mp hk
        have hc : first ∈ cuts := CRV.mem_sortDedup.mp (by simp [hsorted])
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨first, hc, List.mem_map.mpr
          ⟨k, List.mem_range.mpr (by omega), by omega⟩⟩
      · obtain ⟨c, hc, k, hk, rfl⟩ := liaStream_block_mem M hblocks
        have hc' : c ∈ cuts := CRV.mem_sortDedup.mp (by simpa only [hsorted] using hc)
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨c, hc', List.mem_map.mpr
          ⟨k + M, List.mem_range.mpr (by omega), by omega⟩⟩

/-- Search the outer samples for an unsatisfiable inner slice. Inner
substitutions supply the finite cut and period cover. The test at each
outer sample can instead decide the original one-variable inner slice. -/
theorem liaStreamAlternating_samples (p : CRV.QFIntFormula (Option (Option V))) (ν : V → Int)
    (innerCuts : List (CRV.ConstIntAffineExpr (Option V)))
    (hinner : ∀ (outer : Int) (g : CRV.ConstIntAffineExpr (Option V)),
      g ∈ (liaStreamUnit p).cuts →
      ∃ c ∈ innerCuts, c.eval (CRV.intExtend ν outer) = g.eval (CRV.intExtend ν outer))
    (linearize : CRV.ConstIntAffineExpr (Option V) → CRV.BoolLIA)
    (cuts : List Int) {M : Nat} (hM : 0 < M)
    (hview : ∀ t ∈ liaStreamCandidates innerCuts (liaStreamUnit p).period, ∀ outer,
      (linearize t).eval outer ↔ ((liaStreamUnit p).subst t).sat (CRV.intExtend ν outer))
    (hcuts : ∀ t ∈ liaStreamCandidates innerCuts (liaStreamUnit p).period,
      ∀ c ∈ (linearize t).cutsOf, c ∈ cuts)
    (hperiod : ∀ t ∈ liaStreamCandidates innerCuts (liaStreamUnit p).period,
      (linearize t).periodOf ∣ M) :
    (∃ y ∈ liaStreamOuterSamples cuts M, ¬ ∃ z, p.sat (CRV.intExtend (CRV.intExtend ν y) z)) ↔
    ∃ y : Int, ¬ ∃ z, p.sat (CRV.intExtend (CRV.intExtend ν y) z) := by
  constructor
  · rintro ⟨y, _, h⟩
    exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    obtain ⟨sample, hsample, hmod, horder⟩ := CRV.exists_buildLiaSamples_witness cuts hM y
    refine ⟨sample, liaStream_outer_mem cuts M hsample, ?_⟩
    intro hs
    obtain ⟨t, ht, hs⟩ := (liaStreamPoint_cover p (CRV.intExtend ν sample) innerCuts (hinner sample)).mpr hs
    apply h
    apply (liaStreamPoint_cover p (CRV.intExtend ν y) innerCuts (hinner y)).mp
    refine ⟨t, ht, (hview t ht y).mp ?_⟩
    apply ((linearize t).eval_congr_cell_period (fun c hc => horder c (hcuts t ht c hc)) ?_).mpr
    · exact (hview t ht sample).mpr hs
    · have hdiv : ((linearize t).periodOf : Int) ∣ (M : Int) := by exact_mod_cast hperiod t ht
      rw [← Int.emod_emod_of_dvd sample hdiv, ← Int.emod_emod_of_dvd y hdiv, hmod]

/-- Exact one-dimensional affine view of a quantifier-free formula under
a fixed environment. -/
def liaStreamLinearize (ν : V → Int) : CRV.QFIntFormula (Option V) → CRV.BoolLIA
  | .atom (.cmp op lhs rhs) =>
      let a := lhs.split
      let b := rhs.split
      .cmp ⟨a.1 - b.1, b.2.eval ν - a.2.eval ν, op⟩
  | .atom (.congr e m hm r) =>
      let a := e.split
      .congr ⟨a.1, a.2.eval ν, m, hm, r⟩
  | .neg p => .neg (liaStreamLinearize ν p)
  | .conj p q => .conj (liaStreamLinearize ν p) (liaStreamLinearize ν q)
  | .disj p q => .disj (liaStreamLinearize ν p) (liaStreamLinearize ν q)

theorem liaStreamLinearize_sound (ν : V → Int) (p : CRV.QFIntFormula (Option V)) (z : Int) :
    (liaStreamLinearize ν p).eval z ↔ p.sat (CRV.intExtend ν z) := by
  induction p with
  | atom a =>
      cases a with
      | cmp op lhs rhs =>
          simp only [liaStreamLinearize, CRV.BoolLIA.eval, CRV.LinearIntAtom1D.eval,
            CRV.QFIntFormula.sat, CRV.ConstIntAtom.eval, CRV.ConstIntAffineExpr.split_reconstruct,
            sub_mul]
          cases op <;> simp only [CRV.CmpOp.eval] <;> omega
      | congr e m hm r =>
          simp only [liaStreamLinearize, CRV.BoolLIA.eval, CRV.CongrIntAtom1D.eval,
            CRV.QFIntFormula.sat, CRV.ConstIntAtom.eval, CRV.ConstIntAffineExpr.split_reconstruct]
  | neg p ih => exact not_congr ih
  | conj p q ihp ihq => exact and_congr ihp ihq
  | disj p q ihp ihq => exact or_congr ihp ihq

/-- This period includes congruences independent of the inner variable.
Substitution can preserve their dependence on the outer variable. -/
def liaStreamAllModuli : CRV.QFIntFormula.UnitIntFormula V → Nat
  | .atom (.unitCongr _ m _ _) | .atom (.freeCongr _ m _ _) => m
  | .atom _ => 1
  | .neg p => liaStreamAllModuli p
  | .conj p q | .disj p q => Nat.lcm (liaStreamAllModuli p) (liaStreamAllModuli q)

theorem liaStreamAllModuli_pos (p : CRV.QFIntFormula.UnitIntFormula V) :
    0 < liaStreamAllModuli p := by
  induction p with
  | atom a => cases a <;> simp [liaStreamAllModuli, *]
  | neg p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq => exact Nat.lcm_pos ihp ihq

private theorem liaStream_reducedPeriod_dvd (c : CRV.CongrIntAtom1D) :
    c.reducedPeriod ∣ c.modulus := by
  unfold CRV.CongrIntAtom1D.reducedPeriod
  split_ifs
  · exact Nat.one_dvd _
  · exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem liaStreamLinearize_period_dvd (ν : V → Int)
    (p : CRV.QFIntFormula.UnitIntFormula (Option V)) (t : CRV.ConstIntAffineExpr (Option V)) :
    (liaStreamLinearize ν (p.subst t)).periodOf ∣ liaStreamAllModuli p := by
  induction p with
  | atom a =>
      cases a with
      | unitCmp | freeCmp => simp [CRV.QFIntFormula.UnitIntFormula.subst, CRV.QFIntFormula.UnitIntAtom.subst,
          liaStreamLinearize, liaStreamAllModuli, CRV.BoolLIA.periodOf]
      | unitCongr g m hm r => exact liaStream_reducedPeriod_dvd _
      | freeCongr g m hm r => exact liaStream_reducedPeriod_dvd _
  | neg p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq =>
      exact Nat.lcm_dvd (dvd_trans ihp (Nat.dvd_lcm_left _ _)) (dvd_trans ihq (Nat.dvd_lcm_right _ _))

/-- The runtime can compute all outer cut neighborhoods from the exact
affine view and the LCM of the scaled moduli, before testing the original
inner slice at each prospective outer witness. -/
theorem liaStreamAlternating_affine (p : CRV.QFIntFormula (Option (Option V))) (ν : V → Int)
    (innerCuts : List (CRV.ConstIntAffineExpr (Option V)))
    (hinner : ∀ (outer : Int) (g : CRV.ConstIntAffineExpr (Option V)),
      g ∈ (liaStreamUnit p).cuts →
      ∃ c ∈ innerCuts, c.eval (CRV.intExtend ν outer) = g.eval (CRV.intExtend ν outer))
    (outerCuts : List Int)
    (hcuts : ∀ t ∈ liaStreamCandidates innerCuts (liaStreamUnit p).period,
      ∀ c ∈ (liaStreamLinearize ν ((liaStreamUnit p).subst t)).cutsOf, c ∈ outerCuts) :
    (∃ y ∈ liaStreamOuterSamples outerCuts (liaStreamAllModuli (liaStreamUnit p)),
      ¬ ∃ z, p.sat (CRV.intExtend (CRV.intExtend ν y) z)) ↔
    ∃ y : Int, ¬ ∃ z, p.sat (CRV.intExtend (CRV.intExtend ν y) z) :=
  liaStreamAlternating_samples p ν innerCuts hinner
    (fun t => liaStreamLinearize ν ((liaStreamUnit p).subst t)) outerCuts
    (liaStreamAllModuli_pos _) (fun _t _ y => liaStreamLinearize_sound ν _ y)
    hcuts (fun t _ => liaStreamLinearize_period_dvd ν _ t)

/-- The runtime can obtain an inclusive neighborhood using the existing
singleton call to the tight sample generator. -/
theorem liaStream_singleton_samples (cut : Int) (M : Nat) :
    CRV.buildLiaSamples [cut] M =
      (List.range M).map (fun k : Nat => cut + ((k : Int) - (M : Int))) ++
      (List.range (M + 1)).map (fun k : Nat => cut + (k : Int)) := by
  simp only [CRV.buildLiaSamples, CRV.sortDedup, List.mergeSort_singleton,
    CRV.dedupSorted, CRV.dedupAfter, CRV.liaBlocks, List.append_cancel_right_eq]
  congr 1
  funext k
  omega

/-- The scan uses the existing one-dimensional decision procedure on the
original matrix. Duplicate outer cuts can be removed before sampling. -/
theorem liaStreamAlternating_any (p : CRV.QFIntFormula (Option (Option V))) (ν : V → Int)
    (innerCuts : List (CRV.ConstIntAffineExpr (Option V)))
    (hinner : ∀ (outer : Int) (g : CRV.ConstIntAffineExpr (Option V)),
      g ∈ (liaStreamUnit p).cuts →
      ∃ c ∈ innerCuts, c.eval (CRV.intExtend ν outer) = g.eval (CRV.intExtend ν outer)) :
    let cuts := CRV.sortDedup ((liaStreamCandidates innerCuts (liaStreamUnit p).period).flatMap
      (fun t => (liaStreamLinearize ν ((liaStreamUnit p).subst t)).cutsOf))
    (liaStreamOuterSamples cuts (liaStreamAllModuli (liaStreamUnit p))).any
      (fun y => !(CRV.tieredLiaDecide1 (liaStreamLinearize (CRV.intExtend ν y) p))) = true ↔
    ∃ y : Int, ¬ ∃ z, p.sat (CRV.intExtend (CRV.intExtend ν y) z) := by
  dsimp only
  rw [← liaStreamAlternating_affine p ν innerCuts hinner _
    (fun t ht c hc => CRV.mem_sortDedup.mpr (List.mem_flatMap.mpr ⟨t, ht, hc⟩))]
  simp only [List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    CRV.tieredLiaDecide1_sound, liaStreamLinearize_sound]

/-- Two existential projections can instead short-circuit on the first
substitution for which the one-dimensional decision procedure succeeds. -/
theorem liaStreamTwo_decide (p : CRV.QFIntFormula (Option (Option V))) (ν : V → Int)
    (innerCuts : List (CRV.ConstIntAffineExpr (Option V)))
    (hinner : ∀ (outer : Int) (g : CRV.ConstIntAffineExpr (Option V)),
      g ∈ (liaStreamUnit p).cuts →
      ∃ c ∈ innerCuts, c.eval (CRV.intExtend ν outer) = g.eval (CRV.intExtend ν outer)) :
    (liaStreamCandidates innerCuts (liaStreamUnit p).period).any
      (fun t => CRV.tieredLiaDecide1 (liaStreamLinearize ν ((liaStreamUnit p).subst t))) = true ↔
    ∃ outer inner : Int, p.sat (CRV.intExtend (CRV.intExtend ν outer) inner) := by
  rw [← liaStreamTwo_cover p ν innerCuts hinner]
  simp only [List.any_eq_true, CRV.tieredLiaDecide1_sound, liaStreamLinearize_sound]

end LeanVerus.Presburger
