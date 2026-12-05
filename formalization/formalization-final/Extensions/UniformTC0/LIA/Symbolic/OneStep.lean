module

public import Extensions.UniformTC0.LIA.FormulaCuts.Templates
public import Extensions.UniformTC0.LIA.Symbolic.Templates

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

variable {σ : Vocabulary} {V : Type u}

namespace CutTemplate

def expand (T : CutTemplate V) (m : Nat) : List (ScaledTemplate σ V) :=
  match T.kind with
  | .floor => ScaledTemplate.floorNeighborhood T.arity T.denominator
      T.positive T.numerator m
  | .negFloor => ScaledTemplate.negFloorNeighborhood T.arity T.denominator
      T.positive T.numerator m

theorem mem_listInstances_iff (ts : List (CutTemplate V))
    (M : IntEventDatabase σ) (ν : V → Int) (z : Int) :
    z ∈ listInstances ts M ν ↔
      ∃ T ∈ ts, ∃ values : Fin T.arity → Int,
        (∀ i, values i ∈ M.activeDomain) ∧ T.eval values ν = z := by
  induction ts with
  | nil => simp [listInstances]
  | cons T ts ih =>
      simp only [listInstances, Finset.mem_union, ih]
      constructor
      · rintro (hz | hz)
        · rcases Finset.mem_image.mp hz with ⟨values, hvalues, rfl⟩
          exact ⟨T, by simp, values, (mem_assignments M values).mp hvalues, rfl⟩
        · rcases hz with ⟨U, hU, values, hvalues, heval⟩
          exact ⟨U, by simp [hU], values, hvalues, heval⟩
      · rintro ⟨U, hU, values, hvalues, heval⟩
        simp only [List.mem_cons] at hU
        rcases hU with rfl | hU
        · exact Or.inl (Finset.mem_image.mpr
            ⟨values, (mem_assignments M values).mpr hvalues, heval⟩)
        · exact Or.inr ⟨U, hU, values, hvalues, heval⟩

theorem expand_cover (T : CutTemplate V) (m : Nat)
    (M : IntEventDatabase σ) (ν : V → Int)
    (values : Fin T.arity → Int)
    (hvalues : ∀ i, values i ∈ M.activeDomain) {y : Int}
    (hy : y ∈ Finset.Icc (T.eval values ν - (m : Int))
      (T.eval values ν + (m : Int))) :
    ∃ S ∈ T.expand (m := m) (σ := σ),
      ∃ as : Fin S.arity → Int,
        (∀ i, as i ∈ M.activeDomain) ∧
        EmbeddedFormula.sat M (Sum.elim as ν) S.guard ∧
        (S.scale : Int) * y = S.numerator.eval (Sum.elim as ν) := by
  cases hk : T.kind with
  | floor =>
      rw [expand, hk]
      exact ScaledTemplate.floorNeighborhood_cover T.arity T.denominator
        T.positive T.numerator m M ν values hvalues
          (by simpa [eval, hk] using hy)
  | negFloor =>
      rw [expand, hk]
      exact ScaledTemplate.negFloorNeighborhood_cover T.arity T.denominator
        T.positive T.numerator m M ν values hvalues
          (by simpa [eval, hk] using hy)

end CutTemplate

namespace EmbeddedFormula

/-- The fully syntactic sample family: unconditional residue representatives,
followed by every residue/offset branch around every symbolic cut. -/
def symbolicTemplates (body : EmbeddedFormula σ (Option V)) :
    List (ScaledTemplate σ V) :=
  ScaledTemplate.residueRepresentatives body.period ++
    body.templates.flatMap (fun T => T.expand body.period)

def symbolicOutput (body : EmbeddedFormula σ (Option V)) :
    EmbeddedFormula σ V :=
  compileTemplates σ V body.symbolicTemplates body

theorem symbolicOutput_onlyAdom {body : EmbeddedFormula σ (Option V)}
    (hbody : body.OnlyAdom) : body.symbolicOutput.OnlyAdom :=
  compileTemplates_onlyAdom σ V body.symbolicTemplates hbody

theorem symbolicTemplates_cover (body : EmbeddedFormula σ (Option V))
    (hbody : body.OnlyAdom) :
    TemplatesCover σ V body.symbolicTemplates body := by
  intro M ν
  constructor
  · rintro ⟨T, _hT, values, _hvalues, _hguard, y, _hy, hsat⟩
    exact ⟨y, hsat⟩
  · rintro ⟨x, hx⟩
    rcases exists_cutSample (formulaCuts hbody M ν) body.period_int_pos with
      ⟨y, hy, hmod, horder⟩
    have hsat : EmbeddedFormula.sat M (extendInt ν y) body :=
      (sat_formulaCuts_invariant hbody M ν body.commonPeriod_period
        horder hmod.symm).mp hx
    rw [cutSamples, Finset.mem_union] at hy
    rcases hy with hy | hy
    · rcases ScaledTemplate.residueRepresentatives_cover
        (m := body.period) M ν hy with
        ⟨S, hS, values, hvalues, hguard, heq⟩
      exact ⟨S, List.mem_append.mpr (Or.inl hS), values,
        hvalues, hguard, y, heq, hsat⟩
    · rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨c, hc, hyc⟩
      have hcTemplate :=
        EmbeddedFormula.formulaCuts_subset_templateCuts hbody M ν hc
      rw [templateCuts, CutTemplate.mem_listInstances_iff] at hcTemplate
      rcases hcTemplate with ⟨T, hT, values, hvalues, heval⟩
      rw [← heval] at hyc
      rcases T.expand_cover body.period M ν values hvalues hyc with
        ⟨S, hS, as, has, hguard, heq⟩
      have hSmem : S ∈ body.symbolicTemplates := by
        apply List.mem_append.mpr
        exact Or.inr (List.mem_flatMap.mpr ⟨T, hT, hS⟩)
      exact ⟨S, hSmem, as, has, hguard, y, heq, hsat⟩

/-- Concrete one-step elimination by the finite affine cut/residue family. -/
def symbolicOneStep (body : EmbeddedFormula σ (Option V))
    (hbody : body.OnlyAdom) : OneStepResult body :=
  oneStepOfTemplates σ V body.symbolicTemplates hbody
    (body.symbolicTemplates_cover hbody)

end EmbeddedFormula

end
end RV.Extensions.UniformTC0.LIA
