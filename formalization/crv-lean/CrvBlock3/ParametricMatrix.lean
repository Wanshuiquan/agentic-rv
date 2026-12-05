module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SortedCells
public import CrvBlock3.ParametricAtoms

@[expose] public section

namespace CRV

open RV

/-! A trace-independent Boolean matrix for one real binder.  The binder is
implicit in `ParametricAtom`; all remaining variables are parameters `V`. -/

inductive ParametricMatrix (V : Type) where
  | atom (a : ParametricAtom V)
  | neg (p : ParametricMatrix V)
  | conj (p q : ParametricMatrix V)
  | disj (p q : ParametricMatrix V)

namespace ParametricMatrix

def instantiate {V : Type} (νQ : V → ℚ) : ParametricMatrix V → BoolLRA ℚ V
  | .atom a => .atom (a.instantiate νQ)
  | .neg p => .neg (instantiate νQ p)
  | .conj p q => .conj (instantiate νQ p) (instantiate νQ q)
  | .disj p q => .disj (instantiate νQ p) (instantiate νQ q)

end ParametricMatrix

def compileParametricMatrix {V : Type} : CoreFormula σ (Option V) →
    Option (ParametricMatrix V)
  | .atom a => (compileParamAtom a).map ParametricMatrix.atom
  | .neg p => (compileParametricMatrix p).map ParametricMatrix.neg
  | .conj p q => do
      let p' ← compileParametricMatrix p
      let q' ← compileParametricMatrix q
      pure (.conj p' q')
  | .disj p q => do
      let p' ← compileParametricMatrix p
      let q' ← compileParametricMatrix q
      pure (.disj p' q')
  | _ => none

theorem compileParametricMatrix_sound (p : CoreFormula σ (Option V)) (q : ParametricMatrix V)
    (h : compileParametricMatrix p = some q) (τ : IndexedTrace σ)
    (i : Fin τ.len) (νQ : V → ℚ) (z : ℝ) :
    (ParametricMatrix.instantiate νQ q).evalR z ↔
      p.sat τ i (RV.extend (fun v => (νQ v : ℝ)) z) := by
  induction q generalizing p <;> cases p <;>
    simp only [compileParametricMatrix, Option.map_eq_some_iff, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, ParametricMatrix.atom.injEq,
      ParametricMatrix.neg.injEq, ParametricMatrix.conj.injEq, ParametricMatrix.disj.injEq,
      reduceCtorEq, and_false, exists_false] at h
  case atom.atom a' a =>
    obtain ⟨_, ha, rfl⟩ := h
    exact (ParametricAtom.instantiate_sound _ νQ z).trans (compileParamAtom_sound a _ z _ ha).symm
  case neg.neg q ih p =>
    obtain ⟨_, hp, rfl⟩ := h
    exact not_congr (ih p hp)
  case conj.conj p' q' ihp ihq p q =>
    obtain ⟨_, hp, _, hq, rfl, rfl⟩ := h
    exact and_congr (ihp p hp) (ihq q hq)
  case disj.disj p' q' ihp ihq p q =>
    obtain ⟨_, hp, _, hq, rfl, rfl⟩ := h
    exact or_congr (ihp p hp) (ihq q hq)

end CRV
