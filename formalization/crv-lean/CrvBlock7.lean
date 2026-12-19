module

public import CrvBlock7.Lowering

@[expose] public section

/-! Composition with the three existing active-domain collapses.
Locality is applied to the source before collapse, so synthetic binders
introduced by elimination need no additional guardedness assumption. -/
namespace CRV.Relational

open RV
noncomputable section

variable {σ : Vocabulary} {V : Type} {n : Nat}

theorem noExR_eq (p : CoreFormula σ V) : p.NoExR = lraNoExR p := by
  induction p <;> simp [CoreFormula.NoExR, lraNoExR, *]

def lraSQL (sepTp : Bool) (p : CoreFormula σ V) (ν : V → ℝ) : SQL σ ℝ n (Fin n) :=
  realQuery (rqcCollapseLraPhilly sepTp p)
    ((noExR_eq _).trans (rqcCollapseLraPhilly_noExR sepTp p)) ν

def nraSQL (sepTp : Bool) (p : CoreFormula σ V) (ν : V → ℝ) : SQL σ ℝ n (Fin n) :=
  realQuery (rqcCollapseCoreWith sepTp p) (rqcCollapseCoreWith_noExR sepTp p) ν

def liaSQL (sepTp : Bool) (p : IntFormula σ V) (ν : V → Int) : SQL σ Int n (Fin n) :=
  intQuery (rqcCollapseLiaPhillyWith sepTp p) (rqcCollapseLiaPhillyWith_noExZ sepTp p) ν

theorem lraSQL_correct (sepTp : Bool) (τ : IndexedTrace σ) (p : CoreFormula σ V)
    (hl : isLinearTargetFormula LraTargeting.none p = true)
    (hd : sepTp = true → LraTimesInDataDomain τ)
    (ht : sepTp = false → noBoundRealLraTp p = true) (ν : V → ℝ) (i : Fin τ.len) :
    i ∈ (lraSQL sepTp p ν).rows (realTables τ) ↔ p.sat τ i ν :=
  (realQuery_correct τ _ _ ν i).trans (rqcCollapseLraPhilly_sound sepTp τ p hl hd ht i ν)

theorem nraSQL_correct (sepTp : Bool) (τ : IndexedTrace σ) (p : CoreFormula σ V)
    (hd : sepTp = true → TimesInDataDomain τ)
    (ht : sepTp = false → p.NoBoundRealTp = true) (ν : V → ℝ) (i : Fin τ.len) :
    i ∈ (nraSQL sepTp p ν).rows (realTables τ) ↔ p.sat τ i ν := by
  unfold nraSQL
  rw [realQuery_correct]
  cases sepTp
  · exact rqcCollapseCore_sound p (ht rfl) τ i ν
  · exact rqcCollapseCoreWith_sound_timesInAdom τ (hd rfl) p i ν

theorem liaSQL_correct (sepTp : Bool) (τ : IntIndexedTrace σ) (p : IntFormula σ V)
    (hl : p.LinearInExZ = true) (hd : sepTp = true → IntTimesInDataDomain τ)
    (ht : sepTp = false → p.NoBoundExZTp = true) (ν : V → Int) (i : Fin τ.len) :
    i ∈ (liaSQL sepTp p ν).rows (intTables τ) ↔ p.sat τ i ν := by
  unfold liaSQL
  rw [intQuery_correct]
  cases sepTp
  · exact rqcCollapseLiaPhilly_sound p (ht rfl) hl τ i ν
  · exact rqcCollapseLiaPhillyWith_sound_timesInAdom τ (hd rfl) p hl i ν

/-- Checked, data-independent entry points for the default (no separated tp)
mode. A rejected fragment returns none, never a negative verdict. -/
abbrev Program (σ : Vocabulary) (D : Type) := (n : Nat) → SQL σ D n (Fin n)

def compileReal (p : CoreFormula σ V) (ν : V → ℝ) : Option (Program σ ℝ) :=
  if isLinearTargetFormula LraTargeting.none p = true ∧ noBoundRealLraTp p = true then
    some (fun _ => lraSQL false p ν)
  else if p.NoBoundRealTp = true then some (fun _ => nraSQL false p ν)
  else none

def compileInt (p : IntFormula σ V) (ν : V → Int) : Option (Program σ Int) :=
  if p.LinearInExZ = true ∧ p.NoBoundExZTp = true then some (fun _ => liaSQL false p ν)
  else none

theorem compileReal_correct {p : CoreFormula σ V} {ν : V → ℝ} {q : Program σ ℝ}
    (ok : compileReal p ν = some q) (τ : IndexedTrace σ) (i : Fin τ.len) :
    i ∈ (q τ.len).rows (realTables τ) ↔ p.sat τ i ν := by
  unfold compileReal at ok
  split at ok
  · rename_i h
    cases ok
    exact lraSQL_correct false τ p h.1 (by simp) (fun _ => h.2) ν i
  · split at ok
    · rename_i h
      cases ok
      exact nraSQL_correct false τ p (by simp) (fun _ => h) ν i
    · contradiction

theorem compileInt_correct {p : IntFormula σ V} {ν : V → Int} {q : Program σ Int}
    (ok : compileInt p ν = some q) (τ : IntIndexedTrace σ) (i : Fin τ.len) :
    i ∈ (q τ.len).rows (intTables τ) ↔ p.sat τ i ν := by
  unfold compileInt at ok
  split at ok
  · rename_i h
    cases ok
    exact liaSQL_correct false τ p h.1 (by simp) (fun _ => h.2) ν i
  · contradiction

section Online

variable [DecidableEq V] {τ τ' : IndexedTrace σ} {p : CoreFormula σ V}
  {ν : V → ℝ} {q : Program σ ℝ}

theorem past_stable (ok : compileReal p ν = some q) (ext : τ.PrefixExtension τ')
    (i : Fin τ.len) (past : p.PastOnly = true) (wf : p.AllWellFormed) (hg : EventGuardedAdom p) :
    i ∈ (q τ.len).rows (realTables τ) ↔
      Fin.castLE ext.len_le i ∈ (q τ'.len).rows (realTables τ') :=
  (compileReal_correct ok τ i).trans ((past_only_prefix_invariance ext i p ν past wf hg).trans
    (compileReal_correct ok τ' _).symm)

theorem watermark_stable (ok : compileReal p ν = some q) (ext : τ.PrefixExtension τ')
    (i : Fin τ.len) (wf : p.AllWellFormed) (hg : EventGuardedAdom p)
    {future : ℚ} (hf : (horizon p).2 = some future)
    (wm : ∀ j : Fin τ'.len, τ.len ≤ j.val → (τ'.ts j : ℝ) > (τ.ts i : ℝ) + (future : ℝ)) :
    i ∈ (q τ.len).rows (realTables τ) ↔
      Fin.castLE ext.len_le i ∈ (q τ'.len).rows (realTables τ') :=
  (compileReal_correct ok τ i).trans ((watermark_stability ext i p ν wf hg hf wm).trans
    (compileReal_correct ok τ' _).symm)

end Online

variable [DecidableEq V] {dm dp : ℚ}

theorem lraSQL_window (τ : IndexedTrace σ) (i : Fin τ.len) (p : CoreFormula σ V)
    (ν : V → ℝ) (wf : p.AllWellFormed) (hg : EventGuardedAdom p)
    (hh : horizon p = (some dm, some dp)) (hm : 0 ≤ dm) (hp : 0 ≤ dp)
    (hl : isLinearTargetFormula LraTargeting.none p = true)
    (ht : noBoundRealLraTp p = true) :
    sliceIndex τ i dm dp hm hp ∈ (lraSQL false p ν).rows
      (realTables (sliceTrace τ i dm dp hm hp)) ↔ p.sat τ i ν :=
  (lraSQL_correct false _ p hl (by simp) (fun _ => ht) ν _).trans
    (horizon_locality τ i p ν wf hg hh hm hp).symm

theorem nraSQL_window (τ : IndexedTrace σ) (i : Fin τ.len) (p : CoreFormula σ V)
    (ν : V → ℝ) (wf : p.AllWellFormed) (hg : EventGuardedAdom p)
    (hh : horizon p = (some dm, some dp)) (hm : 0 ≤ dm) (hp : 0 ≤ dp)
    (ht : p.NoBoundRealTp = true) :
    sliceIndex τ i dm dp hm hp ∈ (nraSQL false p ν).rows
      (realTables (sliceTrace τ i dm dp hm hp)) ↔ p.sat τ i ν :=
  (nraSQL_correct false _ p (by simp) (fun _ => ht) ν _).trans
    (horizon_locality τ i p ν wf hg hh hm hp).symm

theorem liaSQL_window (τ : IntIndexedTrace σ) (i : Fin τ.len) (p : IntFormula σ V)
    (ν : V → Int) (wf : p.AllWellFormed) (hg : IntFormula.EventGuardedAdom p)
    (hh : IntFormula.horizon p = (some dm, some dp)) (hm : 0 ≤ dm) (hp : 0 ≤ dp)
    (hl : p.LinearInExZ = true) (ht : p.NoBoundExZTp = true) :
    τ.windowIndex i dm dp hm hp ∈ (liaSQL false p ν).rows
      (intTables (τ.window i dm dp hm hp)) ↔ p.sat τ i ν :=
  (liaSQL_correct false _ p hl (by simp) (fun _ => ht) ν _).trans
    (IntFormula.int_horizon_locality τ i p ν wf hg hh hm hp).symm

end
end CRV.Relational
