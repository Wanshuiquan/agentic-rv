module

public import Extensions.UniformTC0.LIA.Embedded

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA.EmbeddedFormula

variable {σ : Vocabulary}

/-- Rename preserves the absence of unrestricted integer quantifiers. -/
theorem onlyAdom_rename {V : Type u} {W : Type v}
    {φ : EmbeddedFormula σ V} (h : φ.OnlyAdom) (f : V → W) :
    (φ.rename f).OnlyAdom := by
  induction h generalizing W with
  | atom a => exact .atom _
  | rel r z xs => exact .rel _ _ _
  | time x => exact .time _
  | data x => exact .data _
  | neg h ih => exact .neg (ih f)
  | conj h j ih ij => exact .conj (ih f) (ij f)
  | exAdom h ih => exact .exAdom (ih (Option.map f))

def disj {V : Type u} (φ ψ : EmbeddedFormula σ V) : EmbeddedFormula σ V :=
  .neg (.conj (.neg φ) (.neg ψ))

@[simp] theorem sat_disj {V : Type u} (M : IntEventDatabase σ) (ν : V → Int)
    (φ ψ : EmbeddedFormula σ V) :
    sat M ν (disj φ ψ) ↔ sat M ν φ ∨ sat M ν ψ := by
  simp only [disj, sat]
  tauto

theorem onlyAdom_disj {V : Type u} {φ ψ : EmbeddedFormula σ V}
    (hφ : φ.OnlyAdom) (hψ : ψ.OnlyAdom) : (disj φ ψ).OnlyAdom :=
  .neg (.conj (.neg hφ) (.neg hψ))

def anyList {V : Type u} : List (EmbeddedFormula σ V) → EmbeddedFormula σ V
  | [] => .atom (.lt (.const 0) (.const 0))
  | φ :: rest => disj φ (anyList rest)

@[simp] theorem sat_anyList {V : Type u} (M : IntEventDatabase σ) (ν : V → Int)
    (formulas : List (EmbeddedFormula σ V)) :
    sat M ν (anyList formulas) ↔ ∃ φ ∈ formulas, sat M ν φ := by
  induction formulas with
  | nil => simp [anyList, sat, Atom.eval, Affine.eval]
  | cons φ rest ih => simp [anyList, ih]

theorem onlyAdom_anyList {V : Type u} (formulas : List (EmbeddedFormula σ V))
    (h : ∀ φ ∈ formulas, φ.OnlyAdom) : (anyList formulas).OnlyAdom := by
  induction formulas with
  | nil => exact .atom _
  | cons φ rest ih =>
      exact onlyAdom_disj (h φ (by simp)) (ih (fun ψ hψ => h ψ (by simp [hψ])))

/-- Move the first parameter into the new quantifier's bound position. -/
def frontParameter {V : Type u} {k : Nat} :
    Fin (k+1) ⊕ V → Fin k ⊕ Option V
  | .inl i => Fin.cases (.inr none) (fun j => .inl j) i
  | .inr v => .inr (some v)

/-- Bind a fixed finite tuple of active-domain parameters. -/
def bindMany {V : Type u} : (k : Nat) →
    EmbeddedFormula σ (Fin k ⊕ V) → EmbeddedFormula σ V
  | 0, φ => φ.rename (Sum.elim Fin.elim0 id)
  | k+1, φ => .exAdom (bindMany k (φ.rename frontParameter))

theorem onlyAdom_bindMany {V : Type u} (k : Nat)
    (φ : EmbeddedFormula σ (Fin k ⊕ V)) (h : φ.OnlyAdom) :
    (bindMany k φ).OnlyAdom := by
  induction k generalizing V with
  | zero => exact onlyAdom_rename h _
  | succ k ih => exact .exAdom (ih _ (onlyAdom_rename h _))

private theorem frontParameter_env {V : Type u} {k : Nat}
    (values : Fin k → Int) (ν : V → Int) (a : Int) :
    (fun z => Sum.elim values (extendInt ν a) (frontParameter z)) =
      Sum.elim (Fin.cons a values) ν := by
  funext z
  cases z with
  | inl i => exact Fin.cases rfl (fun _ => rfl) i
  | inr v => rfl

/-- Finite tuple binding enumerates exactly the active-domain assignments. -/
theorem sat_bindMany {V : Type u} (k : Nat)
    (φ : EmbeddedFormula σ (Fin k ⊕ V)) (M : IntEventDatabase σ) (ν : V → Int) :
    sat M ν (bindMany k φ) ↔
      ∃ values : Fin k → Int, (∀ i, values i ∈ M.activeDomain) ∧
        sat M (Sum.elim values ν) φ := by
  induction k generalizing V with
  | zero =>
      simp only [bindMany, sat_rename]
      have he (values : Fin 0 → Int) :
          (fun z => ν (Sum.elim Fin.elim0 id z)) = Sum.elim values ν := by
        funext z
        cases z with
        | inl i => exact Fin.elim0 i
        | inr v => rfl
      constructor
      · intro h
        refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
        rwa [← he Fin.elim0]
      · rintro ⟨values, _, h⟩
        rwa [he values]
  | succ k ih =>
      simp only [bindMany, sat, ih, sat_rename, frontParameter_env]
      constructor
      · rintro ⟨a, ha, values, hvalues, hφ⟩
        refine ⟨Fin.cons a values, ?_, hφ⟩
        intro i
        exact Fin.cases ha hvalues i
      · rintro ⟨values, hvalues, hφ⟩
        refine ⟨values 0, hvalues 0, (fun i => values i.succ),
          (fun i => hvalues i.succ), ?_⟩
        have he : Fin.cons (values 0) (fun i => values i.succ) = values := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        simpa only [he] using hφ

end RV.Extensions.UniformTC0.LIA.EmbeddedFormula
