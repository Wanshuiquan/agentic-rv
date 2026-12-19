module

public import CrvBlock7.Operators
public import CrvBlock5.RqcLIA
public import CrvBlock6.RqcNRA

@[expose] public section

namespace CRV.Relational

open RV
open scoped Classical
noncomputable section

variable {σ : Vocabulary} {n : Nat}

theorem leftOK {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

theorem rightOK {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

def within (I : Interval) (b : Clock n) (i j : Fin n) : Prop :=
  containsQ I (b.ts i - b.ts j) = true

def realTables (τ : IndexedTrace σ) : Tables σ ℝ τ.len where
  clock := ⟨τ.baseIdx, τ.ts⟩
  domain := τ.dataDomain.toList
  facts r := (List.finRange τ.len).flatMap fun i =>
    (τ.snapshot i r).toList.map fun a => (i,a)

@[simp] theorem realTables_clock (τ : IndexedTrace σ) :
    (realTables τ).clock = ⟨τ.baseIdx, τ.ts⟩ := rfl

@[simp] theorem realTables_facts (τ : IndexedTrace σ) (i : Fin τ.len) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) :
    (i,a) ∈ (realTables τ).facts r ↔ τ.Holds i r a := by
  simp [realTables, IndexedTrace.Holds]

/-- Every context row supplies one outer assignment. The proof argument
prevents an unrestricted quantifier from reaching the finite backend. -/
def lowerReal (c : RA σ ℝ n A) (env : A → V → ℝ) :
    (p : CoreFormula σ V) → p.NoExR = true → Hits σ ℝ n A
  | .atom a, _ => .restrict (fun _ z => a.eval (env z.1)) (universeOf c)
  | .rel r xs, _ => matchFact c r (fun x k => env x (xs k))
  | .tp v, _ => .restrict (fun b z => ((b.base + z.2.val : Nat) : ℝ) = env z.1 v) (universeOf c)
  | .neg p, h => .diff (universeOf c) (lowerReal c env p h)
  | .conj p q, h => .inter (lowerReal c env p (leftOK h)) (lowerReal c env q (rightOK h))
  | .disj p q, h => .union (lowerReal c env p (leftOK h)) (lowerReal c env q (rightOK h))
  | .prev I p, h => shift (fun b i j => j.val + 1 = i.val ∧ within I b i j) (lowerReal c env p h)
  | .next I p, h => shift (fun b i j => i.val + 1 = j.val ∧ within I b j i) (lowerReal c env p h)
  | .once I p, h => shift (fun b i j => j ≤ i ∧ within I b i j) (lowerReal c env p h)
  | .eventually I p, h => shift (fun b i j => i ≤ j ∧ within I b j i) (lowerReal c env p h)
  | .since I p q, h =>
      guarded c (fun b i j => j ≤ i ∧ within I b i j) (fun i j k => j < k ∧ k ≤ i)
        (lowerReal c env p (leftOK h)) (lowerReal c env q (rightOK h))
  | .until I p q, h =>
      guarded c (fun b i j => i ≤ j ∧ within I b j i) (fun i j k => i ≤ k ∧ k < j)
        (lowerReal c env p (leftOK h)) (lowerReal c env q (rightOK h))
  | .exAdom p, h =>
      forget (lowerReal (bindData c) (fun z => extend (env z.1) z.2) p h)
  | .exR _, h => by cases h

theorem lowerReal_correct (τ : IndexedTrace σ) (p : CoreFormula σ V) (h : p.NoExR = true)
    (c : RA σ ℝ τ.len A) (env : A → V → ℝ) (x : A) (i : Fin τ.len) :
    (x,i) ∈ (lowerReal c env p h).eval (realTables τ) ↔
      x ∈ c.eval (realTables τ) ∧ p.sat τ i (env x) := by
  induction p generalizing A i with
  | exR _ => cases h
  | atom _ =>
      simp only [lowerReal, RA.eval, Finset.mem_filter, mem_universeOf, CoreFormula.sat]
  | tp _ =>
      simp only [lowerReal, RA.eval, Finset.mem_filter, mem_universeOf, CoreFormula.sat]
      rfl
  | rel _ _ => simp only [lowerReal, mem_matchFact, realTables_facts, CoreFormula.sat]
  | neg _ ih =>
      simp only [lowerReal, RA.eval, Finset.mem_sdiff, mem_universeOf, CoreFormula.sat, ih h]
      tauto
  | conj _ _ ih ih' | disj _ _ ih ih' =>
      simp only [lowerReal, RA.eval, Finset.mem_inter, Finset.mem_union,
        CoreFormula.sat, ih (leftOK h), ih' (rightOK h)]
      tauto
  | exAdom _ ih =>
      simp only [lowerReal, mem_forget, ih h, mem_bindData, CoreFormula.sat]
      simp only [realTables, Finset.mem_toList, and_assoc, exists_and_left]
  | prev _ _ ih | next _ _ ih | once _ _ ih | eventually _ _ ih =>
      by_cases hx : x ∈ c.eval (realTables τ) <;>
        simp [lowerReal, mem_shift, ih h, hx, CoreFormula.sat, and_assoc, prev_iff, next_iff,
          within, containsQ_iff, Rat.cast_sub]
  | since _ _ _ ih iq | «until» _ _ _ ih iq =>
      by_cases hx : x ∈ c.eval (realTables τ) <;>
        simp [lowerReal, mem_guarded, ih (leftOK h), iq (rightOK h), hx, CoreFormula.sat, and_assoc, and_imp,
          within, containsQ_iff, Rat.cast_sub]

def realQuery (p : CoreFormula σ V) (h : p.NoExR = true) (ν : V → ℝ) :
    SQL σ ℝ n (Fin n) :=
  (RA.project Prod.snd (lowerReal (.scan .seed) (fun _ => ν) p h)).query

theorem realQuery_correct (τ : IndexedTrace σ) (p : CoreFormula σ V) (h : p.NoExR = true)
    (ν : V → ℝ) (i : Fin τ.len) :
    i ∈ (realQuery p h ν).rows (realTables τ) ↔ p.sat τ i ν := by
  simp [realQuery, RA.eval, Prod.exists, lowerReal_correct, Source.rows]

def intTables (τ : IntIndexedTrace σ) : Tables σ Int τ.len where
  clock := ⟨τ.baseIdx, τ.ts⟩
  domain := τ.dataValues
  facts r := (List.finRange τ.len).flatMap fun i =>
    (τ.snapshot i r).map fun a => (i,a)

@[simp] theorem intTables_clock (τ : IntIndexedTrace σ) :
    (intTables τ).clock = ⟨τ.baseIdx, τ.ts⟩ := rfl

@[simp] theorem intTables_facts (τ : IntIndexedTrace σ) (i : Fin τ.len) (r : σ.Rel)
    (a : Fin (σ.arity r) → Int) :
    (i,a) ∈ (intTables τ).facts r ↔ τ.Holds i r a := by
  simp [intTables, IntIndexedTrace.Holds]

/-- Every context row supplies one outer assignment. The proof argument
prevents an unrestricted quantifier from reaching the finite backend. -/
def lowerInt (c : RA σ Int n A) (env : A → V → Int) :
    (p : IntFormula σ V) → p.NoExZ = true → Hits σ Int n A
  | .atom a, _ => .restrict (fun _ z => a.eval (env z.1)) (universeOf c)
  | .rel r xs, _ => matchFact c r (fun x k => env x (xs k))
  | .tp v, _ => .restrict (fun b z => (b.base + z.2.val : Int) = env z.1 v) (universeOf c)
  | .neg p, h => .diff (universeOf c) (lowerInt c env p h)
  | .conj p q, h => .inter (lowerInt c env p (leftOK h)) (lowerInt c env q (rightOK h))
  | .disj p q, h => .union (lowerInt c env p (leftOK h)) (lowerInt c env q (rightOK h))
  | .prev I p, h => shift (fun b i j => j.val + 1 = i.val ∧ within I b i j) (lowerInt c env p h)
  | .next I p, h => shift (fun b i j => i.val + 1 = j.val ∧ within I b j i) (lowerInt c env p h)
  | .once I p, h => shift (fun b i j => j ≤ i ∧ within I b i j) (lowerInt c env p h)
  | .eventually I p, h => shift (fun b i j => i ≤ j ∧ within I b j i) (lowerInt c env p h)
  | .since I p q, h =>
      guarded c (fun b i j => j ≤ i ∧ within I b i j) (fun i j k => j < k ∧ k ≤ i)
        (lowerInt c env p (leftOK h)) (lowerInt c env q (rightOK h))
  | .until I p q, h =>
      guarded c (fun b i j => i ≤ j ∧ within I b j i) (fun i j k => i ≤ k ∧ k < j)
        (lowerInt c env p (leftOK h)) (lowerInt c env q (rightOK h))
  | .exAdom p, h =>
      forget (lowerInt (bindData c) (fun z => intExtend (env z.1) z.2) p h)
  | .exZ _, h => by cases h

theorem lowerInt_correct (τ : IntIndexedTrace σ) (p : IntFormula σ V) (h : p.NoExZ = true)
    (c : RA σ Int τ.len A) (env : A → V → Int) (x : A) (i : Fin τ.len) :
    (x,i) ∈ (lowerInt c env p h).eval (intTables τ) ↔
      x ∈ c.eval (intTables τ) ∧ p.sat τ i (env x) := by
  induction p generalizing A i with
  | exZ _ => cases h
  | atom _ =>
      simp only [lowerInt, RA.eval, Finset.mem_filter, mem_universeOf, IntFormula.sat]
  | tp _ =>
      simp only [lowerInt, RA.eval, Finset.mem_filter, mem_universeOf, IntFormula.sat]
      rfl
  | rel _ _ => simp only [lowerInt, mem_matchFact, intTables_facts, IntFormula.sat]
  | neg _ ih =>
      simp only [lowerInt, RA.eval, Finset.mem_sdiff, mem_universeOf, IntFormula.sat, ih h]
      tauto
  | conj _ _ ih ih' | disj _ _ ih ih' =>
      simp only [lowerInt, RA.eval, Finset.mem_inter, Finset.mem_union,
        IntFormula.sat, ih (leftOK h), ih' (rightOK h)]
      tauto
  | exAdom _ ih =>
      simp only [lowerInt, mem_forget, ih h, mem_bindData, IntFormula.sat]
      simp only [intTables, and_assoc, exists_and_left]
  | prev _ _ ih | next _ _ ih | once _ _ ih | eventually _ _ ih =>
      by_cases hx : x ∈ c.eval (intTables τ) <;>
        simp [lowerInt, mem_shift, ih h, hx, IntFormula.sat, and_assoc, prev_iff, next_iff,
          within]
  | since _ _ _ ih iq | «until» _ _ _ ih iq =>
      by_cases hx : x ∈ c.eval (intTables τ) <;>
        simp [lowerInt, mem_guarded, ih (leftOK h), iq (rightOK h), hx, IntFormula.sat, and_assoc, and_imp,
          within]

def intQuery (p : IntFormula σ V) (h : p.NoExZ = true) (ν : V → Int) :
    SQL σ Int n (Fin n) :=
  (RA.project Prod.snd (lowerInt (.scan .seed) (fun _ => ν) p h)).query

theorem intQuery_correct (τ : IntIndexedTrace σ) (p : IntFormula σ V) (h : p.NoExZ = true)
    (ν : V → Int) (i : Fin τ.len) :
    i ∈ (intQuery p h ν).rows (intTables τ) ↔ p.sat τ i ν := by
  simp [intQuery, RA.eval, Prod.exists, lowerInt_correct, Source.rows]

end
end CRV.Relational
