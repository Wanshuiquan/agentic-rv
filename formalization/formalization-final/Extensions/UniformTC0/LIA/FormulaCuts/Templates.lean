module

public import Extensions.UniformTC0.LIA.FormulaCuts.Witness

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

variable {σ : Vocabulary}

inductive CutKind where
  | floor
  | negFloor
  deriving DecidableEq

/-- Raw symbolic provenance for a numeric cut. Its parameters all range over
the active domain; `negFloor` represents `-(t / d)`. -/
structure CutTemplate (V : Type u) where
  arity : Nat
  denominator : Nat
  positive : 0 < denominator
  numerator : Affine (Fin arity ⊕ V)
  kind : CutKind

namespace CutTemplate

def eval (T : CutTemplate V) (as : Fin T.arity → Int) (ν : V → Int) : Int :=
  match T.kind with
  | .floor => T.numerator.eval (Sum.elim as ν) / (T.denominator : Int)
  | .negFloor => -(T.numerator.eval (Sum.elim as ν) / (T.denominator : Int))

def assignments (M : IntEventDatabase σ) (k : Nat) : Finset (Fin k → Int) :=
  Fintype.piFinset (fun _ : Fin k => M.activeDomain)

@[simp] theorem mem_assignments (M : IntEventDatabase σ) (as : Fin k → Int) :
    as ∈ assignments M k ↔ ∀ i, as i ∈ M.activeDomain := by
  simp [assignments]

def instances (T : CutTemplate V) (M : IntEventDatabase σ)
    (ν : V → Int) : Finset Int :=
  (assignments M T.arity).image (fun as => T.eval as ν)

def listInstances (ts : List (CutTemplate V)) (M : IntEventDatabase σ)
    (ν : V → Int) : Finset Int :=
  match ts with
  | [] => ∅
  | T :: ts => T.instances M ν ∪ listInstances ts M ν

theorem mem_listInstances_append {ts us : List (CutTemplate V)}
    {M : IntEventDatabase σ} {ν : V → Int} {z : Int} :
    z ∈ listInstances (ts ++ us) M ν ↔
      z ∈ listInstances ts M ν ∨ z ∈ listInstances us M ν := by
  induction ts with
  | nil => simp [listInstances]
  | cons T ts ih => simp [listInstances, ih, or_assoc]

end CutTemplate

namespace Affine

theorem rename_comp {A : Type u} {B : Type v} {C : Type w}
    (p : Affine A) (f : A → B) (g : B → C) :
    (p.rename f).rename g = p.rename (fun x => g (f x)) := by
  induction p <;> simp_all [Affine.rename]

theorem splitBound_rename_option_map {A : Type u} {B : Type v}
    (p : Affine (Option A)) (e : A → B) :
    (p.rename (Option.map e)).splitBound =
      (p.splitBound.1, p.splitBound.2.rename e) := by
  induction p with
  | const z => rfl
  | var x => cases x <;> rfl
  | add p q ihp ihq => simp [Affine.rename, splitBound, ihp, ihq]
  | neg p ih => simp [Affine.rename, splitBound, ih]
  | smul c p ih => simp [Affine.rename, splitBound, ih]

theorem boundLeCuts_rename_option_map {A : Type u} {B : Type v}
    (p : Affine (Option A)) (e : A → B) (νA : A → Int) (νB : B → Int)
    (hν : ∀ a, νB (e a) = νA a) :
    (p.rename (Option.map e)).boundLeCuts νB = p.boundLeCuts νA := by
  simp [boundLeCuts, splitBound_rename_option_map, Affine.eval_rename, hν]

/-- The floor/ceiling template corresponding exactly to `boundLeCuts`. -/
def leTemplatesAt {V : Type u} (k : Nat)
    (p : Affine (Option (Fin k ⊕ V))) : List (CutTemplate V) :=
  let s := p.splitBound
  if hp : 0 < s.1 then
    [{ arity := k
       denominator := s.1.toNat
       positive := by omega
       numerator := s.2.neg
       kind := .floor }]
  else if hn : s.1 < 0 then
    [{ arity := k
       denominator := (-s.1).toNat
       positive := by omega
       numerator := s.2.neg
       kind := .negFloor }]
  else []

theorem boundLeCuts_subset_leTemplatesAt {V : Type u} (k : Nat)
    (p : Affine (Option (Fin k ⊕ V))) (M : IntEventDatabase σ)
    (ν : V → Int) (as : Fin k → Int)
    (has : ∀ i, as i ∈ M.activeDomain) :
    p.boundLeCuts (Sum.elim as ν) ⊆
      CutTemplate.listInstances (p.leTemplatesAt k) M ν := by
  intro z hz
  unfold boundLeCuts affineLeCuts at hz
  unfold leTemplatesAt
  dsimp only
  by_cases hp : 0 < p.splitBound.1
  · simp [hp] at hz
    subst z
    rw [dif_pos hp]
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨as, CutTemplate.mem_assignments M as |>.2 has, ?_⟩
    simp [CutTemplate.eval, floorCut, Affine.eval, Int.toNat_of_nonneg hp.le]
  · by_cases hn : p.splitBound.1 < 0
    · simp [hp, hn] at hz
      subst z
      rw [dif_neg hp, dif_pos hn]
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨as, CutTemplate.mem_assignments M as |>.2 has, ?_⟩
      have hnonneg : 0 ≤ -p.splitBound.1 := by omega
      simp [CutTemplate.eval, ceilCut, Affine.eval,
        Int.toNat_of_nonneg hnonneg]
    · simp [hp, hn] at hz

end Affine

namespace Atom

def templatesAt {V : Type u} (k : Nat) :
    Atom (Option (Fin k ⊕ V)) → List (CutTemplate V)
  | .eq p q => (p.sub q).leTemplatesAt k ++ (q.sub p).leTemplatesAt k
  | .le p q => (p.sub q).leTemplatesAt k
  | .lt p q => ((p.sub q).addOne).leTemplatesAt k
  | .congr _ => []

theorem focusCuts_subset_templatesAt {W : Type u} {V : Type v} (k : Nat)
    (a : Atom W) (ρ : W → Option (Fin k ⊕ V))
    (M : IntEventDatabase σ) (ν : V → Int) (as : Fin k → Int)
    (has : ∀ i, as i ∈ M.activeDomain) :
    a.focusCuts (Sum.elim as ν) ρ ⊆
      CutTemplate.listInstances ((a.rename ρ).templatesAt k) M ν := by
  cases a with
  | eq p q =>
      intro z hz
      simp only [Atom.rename, templatesAt, focusCuts] at hz ⊢
      rw [CutTemplate.mem_listInstances_append]
      rcases Finset.mem_union.mp hz with hz | hz
      · exact Or.inl (Affine.boundLeCuts_subset_leTemplatesAt k _ M ν as has hz)
      · exact Or.inr (Affine.boundLeCuts_subset_leTemplatesAt k _ M ν as has hz)
  | le p q =>
      exact Affine.boundLeCuts_subset_leTemplatesAt k _ M ν as has
  | lt p q =>
      exact Affine.boundLeCuts_subset_leTemplatesAt k _ M ν as has
  | congr c => simp [focusCuts, templatesAt, CutTemplate.listInstances]

theorem focusCuts_recode {W : Type u} {A : Type v} {B : Type w}
    (a : Atom W) (ρ : W → Option A) (e : A → B)
    (νA : A → Int) (νB : B → Int) (hν : ∀ x, νB (e x) = νA x) :
    a.focusCuts νB (fun x => Option.map e (ρ x)) = a.focusCuts νA ρ := by
  cases a with
  | eq p q =>
      have hp := Affine.boundLeCuts_rename_option_map
        ((p.rename ρ).sub (q.rename ρ)) e νA νB hν
      have hq := Affine.boundLeCuts_rename_option_map
        ((q.rename ρ).sub (p.rename ρ)) e νA νB hν
      simpa [focusCuts, Atom.rename, Affine.sub, Affine.rename,
        Affine.rename_comp] using congrArg₂ (· ∪ ·) hp hq
  | le p q =>
      simpa [focusCuts, Atom.rename, Affine.sub, Affine.rename,
        Affine.rename_comp] using
        (Affine.boundLeCuts_rename_option_map
          ((p.rename ρ).sub (q.rename ρ)) e νA νB hν)
  | lt p q =>
      simpa [focusCuts, Atom.rename, Affine.addOne, Affine.sub, Affine.rename,
        Affine.rename_comp] using
        (Affine.boundLeCuts_rename_option_map
          (((p.rename ρ).sub (q.rename ρ)).addOne) e νA νB hν)
  | congr c => rfl

end Atom

def weakenTemplateParam {k : Nat} {V : Type u} :
    Fin k ⊕ V → Fin (k + 1) ⊕ V
  | .inl i => .inl i.succ
  | .inr v => .inr v

def liftTemplateFocus {W : Type u} {V : Type v} {k : Nat}
    (ρ : W → Option (Fin k ⊕ V)) : Option W → Option (Fin (k + 1) ⊕ V)
  | none => some (.inl 0)
  | some w => Option.map weakenTemplateParam (ρ w)

def rootTemplateFocus {V : Type u} : Option V → Option (Fin 0 ⊕ V)
  | none => none
  | some v => some (.inr v)

def identityCutTemplate (V : Type u) (k : Nat) : CutTemplate V where
  arity := k + 1
  denominator := 1
  positive := by omega
  numerator := .var (.inl 0)
  kind := .floor

theorem activeDomain_subset_identityCutTemplate (V : Type u) (k : Nat)
    (M : IntEventDatabase σ) (ν : V → Int) :
    M.activeDomain ⊆ CutTemplate.listInstances
      [identityCutTemplate V k] M ν := by
  intro z hz
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  let as : Fin (k + 1) → Int := fun _ => z
  refine ⟨as, ?_, ?_⟩
  · exact (CutTemplate.mem_assignments M as).2 (fun _ => hz)
  · simp [identityCutTemplate, CutTemplate.eval, as, Affine.eval]

def encodeTemplateParam {k : Nat} {V : Type u} :
    Option (Fin k ⊕ V) → Fin (k + 1) ⊕ V
  | none => .inl 0
  | some x => weakenTemplateParam x

theorem liftTemplateFocus_eq {W : Type u} {V : Type v} {k : Nat}
    (ρ : W → Option (Fin k ⊕ V)) :
    liftTemplateFocus ρ =
      (fun x => Option.map encodeTemplateParam (liftFocus ρ x)) := by
  funext x
  cases x with
  | none => rfl
  | some x => cases h : ρ x <;> simp [liftTemplateFocus, liftFocus,
      encodeTemplateParam, weakenTemplateParam, h]

namespace EmbeddedFormula

theorem focusCuts_recode {W : Type u} {A : Type v} {B : Type w}
    {φ : EmbeddedFormula σ W} (M : IntEventDatabase σ)
    (ρ : W → Option A) (e : A → B)
    (νA : A → Int) (νB : B → Int) (hν : ∀ x, νB (e x) = νA x) :
    focusCuts M νB (fun x => Option.map e (ρ x)) φ =
      focusCuts M νA ρ φ := by
  induction φ generalizing A B with
  | atom a => exact Atom.focusCuts_recode a ρ e νA νB hν
  | rel | time | data | ex => rfl
  | neg φ ih => exact ih ρ e νA νB hν
  | conj φ ψ ihφ ihψ =>
      simp only [focusCuts]
      rw [ihφ ρ e νA νB hν, ihψ ρ e νA νB hν]
  | exAdom φ ih =>
      simp only [focusCuts]
      apply Finset.biUnion_congr rfl
      intro a ha
      have hlift :
          liftFocus (fun x => Option.map e (ρ x)) =
            (fun x => Option.map (Option.map e) (liftFocus ρ x)) := by
        funext x
        cases x with
        | none => rfl
        | some x => cases h : ρ x <;> simp [liftFocus, h]
      rw [hlift]
      apply ih (liftFocus ρ) (Option.map e)
        (extendInt νA a) (extendInt νB a)
      intro x
      cases x <;> simp [hν]

def templatesAux {W : Type u} {V : Type v} (k : Nat)
    (ρ : W → Option (Fin k ⊕ V)) :
    EmbeddedFormula σ W → List (CutTemplate V)
  | .atom a => (a.rename ρ).templatesAt k
  | .rel _ _ _ => [identityCutTemplate V k]
  | .time _ => [identityCutTemplate V k]
  | .data _ => [identityCutTemplate V k]
  | .neg φ => templatesAux k ρ φ
  | .conj φ ψ => templatesAux k ρ φ ++ templatesAux k ρ ψ
  | .ex _ => []
  | .exAdom φ => templatesAux (k + 1) (liftTemplateFocus ρ) φ

theorem focusCuts_subset_templatesAux {W : Type u} {V : Type v}
    {φ : EmbeddedFormula σ W} (hφ : φ.OnlyAdom) (k : Nat)
    (ρ : W → Option (Fin k ⊕ V)) (M : IntEventDatabase σ)
    (ν : V → Int) (as : Fin k → Int)
    (has : ∀ i, as i ∈ M.activeDomain) :
    focusCuts M (Sum.elim as ν) ρ φ ⊆
      CutTemplate.listInstances (templatesAux k ρ φ) M ν := by
  induction hφ generalizing k with
  | atom a => exact Atom.focusCuts_subset_templatesAt k a ρ M ν as has
  | rel | time | data =>
      exact activeDomain_subset_identityCutTemplate V k M ν
  | neg h ih => exact ih k ρ as has
  | conj hψ hχ ihψ ihχ =>
      intro z hz
      simp only [focusCuts, templatesAux] at hz ⊢
      rw [CutTemplate.mem_listInstances_append]
      rcases Finset.mem_union.mp hz with hz | hz
      · exact Or.inl (ihψ k ρ as has hz)
      · exact Or.inr (ihχ k ρ as has hz)
  | exAdom h ih =>
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨a, ha, hz⟩
      let bs : Fin (k + 1) → Int := Fin.cases a as
      have hbs : ∀ i, bs i ∈ M.activeDomain := by
        intro i
        refine Fin.cases ha (fun j => ?_) i
        exact has j
      have hν : ∀ r : Option (Fin k ⊕ V),
          Sum.elim bs ν (encodeTemplateParam r) =
            extendInt (Sum.elim as ν) a r := by
        intro r
        cases r with
        | none => rfl
        | some r =>
            cases r with
            | inl i => rfl
            | inr v => rfl
      apply ih (k + 1) (liftTemplateFocus ρ) bs hbs
      rw [liftTemplateFocus_eq]
      rw [focusCuts_recode (M := M) (ρ := liftFocus ρ)
        (e := encodeTemplateParam (k := k) (V := V))
        (νA := extendInt (Sum.elim as ν) a)
        (νB := Sum.elim bs ν) hν]
      exact hz

def templates {V : Type u} (φ : EmbeddedFormula σ (Option V)) :
    List (CutTemplate V) :=
  templatesAux 0 rootTemplateFocus φ

def templateCuts {V : Type u} (φ : EmbeddedFormula σ (Option V))
    (M : IntEventDatabase σ) (ν : V → Int) : Finset Int :=
  CutTemplate.listInstances φ.templates M ν

theorem formulaCuts_subset_templateCuts {V : Type u}
    {φ : EmbeddedFormula σ (Option V)} (hφ : φ.OnlyAdom)
    (M : IntEventDatabase σ) (ν : V → Int) :
    formulaCuts hφ M ν ⊆ templateCuts φ M ν := by
  let as : Fin 0 → Int := Fin.elim0
  have haux := focusCuts_subset_templatesAux hφ 0 rootTemplateFocus
    M ν as (fun i => Fin.elim0 i)
  have hrec := focusCuts_recode (φ := φ) M id (Sum.inr : V → Fin 0 ⊕ V)
    ν (Sum.elim as ν) (fun _ => rfl)
  have hroot : (fun x : Option V => Option.map Sum.inr (id x)) =
      rootTemplateFocus := by
    funext x
    cases x <;> rfl
  rw [hroot] at hrec
  intro z hz
  apply haux
  rw [hrec]
  exact hz

end EmbeddedFormula

end
end RV.Extensions.UniformTC0.LIA
