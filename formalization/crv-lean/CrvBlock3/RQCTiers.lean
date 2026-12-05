module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SortedCells

@[expose] public section

namespace CRV

structure ConjBounds where
  guards : Bool := true
  lowers : List (LowerBound ℚ) := []
  uppers : List (UpperBound ℚ) := []
  excluded : List ℚ := []

def ConjBounds.combine (x y : ConjBounds) : ConjBounds :=
  { guards := x.guards && y.guards
    lowers := x.lowers ++ y.lowers
    uppers := x.uppers ++ y.uppers
    excluded := x.excluded ++ y.excluded }

def ConjBounds.holds (b : ConjBounds) (z : ℝ) : Prop :=
  b.guards = true ∧
    satisfiesConjR (b.lowers.map castLower) (b.uppers.map castUpper)
      (b.excluded.map (fun q : ℚ => (q : ℝ))) z

def boundOf (b : SignSplitBound) : ConjBounds :=
  match b with
  | .guard g => { guards := g }
  | .bound op q =>
      match op with
      | .eq => { lowers := [.finite q false], uppers := [.finite q false] }
      | .ne => { excluded := [q] }
      | .lt => { uppers := [.finite q true] }
      | .le => { uppers := [.finite q false] }
      | .gt => { lowers := [.finite q true] }
      | .ge => { lowers := [.finite q false] }

def atomBounds (a : LinearAtom1D ℚ) : ConjBounds :=
  boundOf (signSplitBoundQ a.A a.B a.op)

def flattenConj : BoolLRA ℚ V → Option ConjBounds
  | .atom a => some (atomBounds a)
  | .guard b => some { guards := b }
  | .conj p q => return (← flattenConj p).combine (← flattenConj q)
  | .neg _ | .disj _ _ => none

def tieredDecide1 (p : BoolLRA ℚ V) : Bool :=
  match flattenConj p with
  | some b => hellyDecideQ b.guards b.lowers b.uppers b.excluded
  | none => (samplePointsQ (BoolLRA.rootsOf p)).any (BoolLRA.evalBoolLRAQ · p)

theorem boundOf_holds_iff (b : SignSplitBound) (z : ℝ) :
    (boundOf b).holds z ↔ b.holds z := by
  cases b with
  | guard g => simp [boundOf, ConjBounds.holds, satisfiesConj, SignSplitBound.holds]
  | bound op q =>
      cases op <;>
        simp [boundOf, ConjBounds.holds, satisfiesConj, SignSplitBound.holds, castLower, castUpper,
          LowerBound.satisfies, UpperBound.satisfies, CmpOp.eval]
      exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

theorem ConjBounds.combine_holds (a b : ConjBounds) (z : ℝ) :
    (a.combine b).holds z ↔ a.holds z ∧ b.holds z := by
  simp only [ConjBounds.combine, ConjBounds.holds, Bool.and_eq_true, satisfiesConjR,
    satisfiesConj, List.map_append, List.forall_mem_append]
  simp only [List.mem_append, not_or]
  tauto

theorem flattenConj_holds (p : BoolLRA ℚ V) (z : ℝ) {b : ConjBounds}
    (h : flattenConj p = some b) : b.holds z ↔ p.evalR z := by
  induction p generalizing b with
  | atom a =>
      simp only [flattenConj, Option.some.injEq] at h
      subst b
      exact (boundOf_holds_iff _ _).trans (signSplitBoundQ_sound ..)
  | guard g =>
      simp only [flattenConj, Option.some.injEq] at h
      subst b
      simp [ConjBounds.holds, satisfiesConj, BoolLRA.evalR]
  | neg p ih => simp [flattenConj] at h
  | conj p q ihp ihq =>
      simp only [flattenConj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨bp, hp, bq, hq, rfl⟩ := h
      rw [ConjBounds.combine_holds, ihp hp, ihq hq]
      rfl
  | disj p q ihp ihq => simp [flattenConj] at h

theorem tieredDecide1_sound (p : BoolLRA ℚ V) :
    tieredDecide1 p = true ↔ ∃ z : ℝ, p.evalR z := by
  cases h : flattenConj p with
  | none =>
      simpa only [tieredDecide1, h] using
        (sorted_cell_rqc_complete_Q_to_R_of_roots p p.rootsOf (fun _ ha => ha)).symm
  | some b =>
      rw [tieredDecide1, h, hellyDecideQ_iff_exists_real]
      simp only [← flattenConj_holds p _ h, ConjBounds.holds, ← exists_and_left]

end CRV
