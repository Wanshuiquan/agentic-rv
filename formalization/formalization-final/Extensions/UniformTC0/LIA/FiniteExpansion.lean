module

public import Extensions.Route3.FiniteDomainCompiler
public import Extensions.UniformTC0.LIA.Embedded

@[expose] public section

/-!
# Finite expansion over the integer active domain

This module is the semantic bridge between `OnlyAdom` formulas and the
already-checked finite-domain circuit compiler.  The generated formula depends
only on the original syntax and on fixed reference/slot indices.  Event data,
decoded rational values, and slot-validity bits occur only in the interpretation
of the resulting atoms.

The slot enumeration may contain duplicates and inactive padding.  The sole
semantic hypothesis is that its active values cover the event sequence's active
domain exactly.  This is the form supplied by a padded occurrence encoding.
-/

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions

/-- Atomic obligations after variables have been replaced by fixed references.
No constructor contains an input-dependent value. -/
inductive IndexedAtom (σ : Vocabulary) (Ref : Type) (capacity : Nat) : Type 1 where
  | arith : Atom Ref → IndexedAtom σ Ref capacity
  | rel : (r : σ.Rel) → Ref → (Fin (σ.arity r) → Ref) →
      IndexedAtom σ Ref capacity
  | time : Ref → IndexedAtom σ Ref capacity
  | data : Ref → IndexedAtom σ Ref capacity
  | active : Fin capacity → IndexedAtom σ Ref capacity

namespace IndexedAtom

variable {σ : Vocabulary} {Ref : Type} {capacity : Nat}

/-- Input-dependent semantics of a fixed indexed atom. -/
def Holds (M : IntEventDatabase σ) (value : Ref → Int)
    (active : Fin capacity → Prop) : IndexedAtom σ Ref capacity → Prop
  | .arith a => Atom.eval value a
  | .rel r z xs => M.holds r (value z) (fun i => value (xs i))
  | .time x => value x ∈ M.times
  | .data x => value x ∈ M.dataDomain
  | .active i => active i

end IndexedAtom

namespace FiniteExpansion

open FiniteDomainFormula

variable {σ : Vocabulary} {Ref V : Type} {capacity : Nat}

/-- Extend a fixed reference environment at an `Option` binder. -/
def extendReference (ρ : V → Ref) (x : Ref) : Option V → Ref
  | none => x
  | some v => ρ v

@[simp] theorem extendReference_none (ρ : V → Ref) (x : Ref) :
    extendReference ρ x none = x := rfl

@[simp] theorem extendReference_some (ρ : V → Ref) (x : Ref) (v : V) :
    extendReference ρ x (some v) = ρ v := rfl

theorem value_extendReference (value : Ref → Int) (ρ : V → Ref) (x : Ref) :
    (fun v => value (extendReference ρ x v)) =
      extendInt (fun v => value (ρ v)) (value x) := by
  funext v
  cases v <;> rfl

/-- Binary conjunction represented using the finite-domain compiler's bounded
universal node. -/
def andF {Atom : Type u} (φ ψ : FiniteDomainFormula Atom) :
    FiniteDomainFormula Atom :=
  .all 2 ![φ, ψ]

@[simp] theorem holds_andF {Atom : Type u} (truth : Atom → Prop)
    (φ ψ : FiniteDomainFormula Atom) :
    FiniteDomainFormula.Holds truth (andF φ ψ) ↔
      FiniteDomainFormula.Holds truth φ ∧ FiniteDomainFormula.Holds truth ψ := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨hφ, hψ⟩ i
    fin_cases i
    · exact hφ
    · exact hψ

/-- Expand a formula over a fixed padded slot enumeration.  The definition is
total syntax recursion, so it never eliminates a proof into data.  The
unrestricted existential case is assigned `false`; the semantic theorem's
`OnlyAdom` premise proves that this branch is unreachable. -/
noncomputable def expand (slot : Fin capacity → Ref) :
    {V : Type} → EmbeddedFormula σ V → (V → Ref) →
      FiniteDomainFormula (IndexedAtom σ Ref capacity)
  | _, .atom a, ρ => .atom (.arith (Atom.rename ρ a))
  | _, .rel r z xs, ρ => .atom (.rel r (ρ z) (fun i => ρ (xs i)))
  | _, .time x, ρ => .atom (.time (ρ x))
  | _, .data x, ρ => .atom (.data (ρ x))
  | _, .neg φ, ρ => .neg (expand slot φ ρ)
  | _, .conj φ ψ, ρ => andF (expand slot φ ρ) (expand slot ψ ρ)
  | _, .ex _φ, _ρ => .const false
  | _, .exAdom φ, ρ =>
      .any capacity (fun i =>
        andF (.atom (.active i))
          (expand slot φ (extendReference ρ (slot i))))

/-- Syntax-only depth budget for the finite expansion.  An active-domain
quantifier adds one level for its disjunction and one for its validity guard. -/
def expansionDepth : {V : Type} → EmbeddedFormula σ V → Nat
  | _, .atom _ => 0
  | _, .rel _ _ _ => 0
  | _, .time _ => 0
  | _, .data _ => 0
  | _, .neg φ => 1 + expansionDepth φ
  | _, .conj φ ψ => 1 + max (expansionDepth φ) (expansionDepth ψ)
  | _, .ex φ => 0
  | _, .exAdom φ => 2 + expansionDepth φ

/-- Exact coverage condition needed for padded occurrence slots.  Duplicate
active values are explicitly permitted. -/
def CoversActiveDomain (M : IntEventDatabase σ) (value : Ref → Int)
    (slot : Fin capacity → Ref) (active : Fin capacity → Prop) : Prop :=
  ∀ x : Int, x ∈ M.activeDomain ↔
    ∃ i : Fin capacity, active i ∧ value (slot i) = x

theorem expand_correct
    (M : IntEventDatabase σ) (value : Ref → Int)
    (slot : Fin capacity → Ref) (active : Fin capacity → Prop)
    (hcover : CoversActiveDomain M value slot active)
    {V : Type} {φ : EmbeddedFormula σ V} (hφ : EmbeddedFormula.OnlyAdom φ) (ρ : V → Ref) :
    FiniteDomainFormula.Holds (IndexedAtom.Holds M value active)
        (expand slot φ ρ) ↔
      EmbeddedFormula.sat M (fun v => value (ρ v)) φ := by
  induction hφ with
  | atom a =>
      simpa [expand, FiniteDomainFormula.Holds, IndexedAtom.Holds,
        EmbeddedFormula.sat] using
        Atom.eval_rename ρ value a
  | rel r z xs => rfl
  | time x => rfl
  | data x => rfl
  | neg h ih =>
      simp only [expand, FiniteDomainFormula.Holds, EmbeddedFormula.sat, ih ρ]
  | conj h h' ih ih' =>
      simp only [expand, holds_andF, EmbeddedFormula.sat, ih ρ, ih' ρ]
  | exAdom h ih =>
      simp only [expand, FiniteDomainFormula.Holds, holds_andF,
        IndexedAtom.Holds, EmbeddedFormula.sat]
      constructor
      · rintro ⟨i, hi, hbody⟩
        refine ⟨value (slot i), (hcover (value (slot i))).2 ⟨i, hi, rfl⟩, ?_⟩
        have hrec := ih (extendReference ρ (slot i))
        have hbody' := hrec.mp hbody
        rw [value_extendReference] at hbody'
        exact hbody'
      · rintro ⟨x, hx, hbody⟩
        obtain ⟨i, hi, hvalue⟩ := (hcover x).1 hx
        refine ⟨i, hi, ?_⟩
        have hrec := ih (extendReference ρ (slot i))
        apply hrec.mpr
        rw [value_extendReference, hvalue]
        exact hbody

theorem logicalDepth_expand_le
    (slot : Fin capacity → Ref) {V : Type} {φ : EmbeddedFormula σ V}
    (hφ : EmbeddedFormula.OnlyAdom φ) (ρ : V → Ref) :
    FiniteDomainFormula.logicalDepth (expand slot φ ρ) ≤
      expansionDepth φ := by
  induction hφ with
  | atom a => rfl
  | rel r z xs => rfl
  | time x => rfl
  | data x => rfl
  | neg h ih =>
      exact Nat.add_le_add_left (ih ρ) 1
  | conj h h' ih ih' =>
      simp only [expand, andF, FiniteDomainFormula.logicalDepth, expansionDepth]
      refine Nat.add_le_add_left (Finset.sup_le ?_) 1
      intro i _
      fin_cases i
      · exact (ih ρ).trans (Nat.le_max_left _ _)
      · exact (ih' ρ).trans (Nat.le_max_right _ _)
  | @exAdom V' body h ih =>
      simp only [expand, FiniteDomainFormula.logicalDepth, expansionDepth]
      have hs :
          Finset.univ.sup (fun i : Fin capacity =>
            FiniteDomainFormula.logicalDepth
              (andF (FiniteDomainFormula.atom (IndexedAtom.active (σ := σ) i))
                (expand slot body (extendReference ρ (slot i))))) ≤
            1 + expansionDepth body := by
        refine Finset.sup_le ?_
        intro i _
        simp only [andF, FiniteDomainFormula.logicalDepth]
        refine Nat.add_le_add_left (Finset.sup_le ?_) 1
        intro j _
        fin_cases j
        · simp [FiniteDomainFormula.logicalDepth]
        · exact ih (extendReference ρ (slot i))
      omega

theorem arityBound_expand
    (slot : Fin capacity → Ref) {V : Type} {φ : EmbeddedFormula σ V}
    (hφ : EmbeddedFormula.OnlyAdom φ) (ρ : V → Ref) :
    FiniteDomainFormula.ArityBound (capacity + 2) (expand slot φ ρ) := by
  induction hφ with
  | atom a => trivial
  | rel r z xs => trivial
  | time x => trivial
  | data x => trivial
  | neg h ih => exact ih ρ
  | conj h h' ih ih' =>
      refine ⟨by omega, ?_⟩
      intro i
      fin_cases i
      · exact ih ρ
      · exact ih' ρ
  | exAdom h ih =>
      refine ⟨by omega, ?_⟩
      intro i
      refine ⟨by omega, ?_⟩
      intro j
      fin_cases j
      · trivial
      · exact ih (extendReference ρ (slot i))

/-- Fully explicit polynomial budget for the generated finite formula. -/
theorem sizeBudget_expand_le
    (slot : Fin capacity → Ref) {V : Type} {φ : EmbeddedFormula σ V}
    (hφ : EmbeddedFormula.OnlyAdom φ) (ρ : V → Ref) :
    FiniteDomainFormula.sizeBudget (expand slot φ ρ) ≤
      (capacity + 4) ^ (expansionDepth φ + 1) := by
  exact (FiniteDomainFormula.sizeBudget_le_pow_of_arityBound
    (capacity + 2) (expand slot φ ρ) (arityBound_expand slot hφ ρ)).trans
      (Nat.pow_le_pow_left (by omega)
        (FiniteDomainFormula.logicalDepth (expand slot φ ρ) + 1) |>.trans
        (pow_le_pow_right' (by omega)
          (Nat.add_le_add_right (logicalDepth_expand_le slot hφ ρ) 1)))

end FiniteExpansion
end RV.Extensions.UniformTC0.LIA
