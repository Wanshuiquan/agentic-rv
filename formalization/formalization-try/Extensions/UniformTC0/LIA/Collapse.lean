module

public import Extensions.UniformTC0.LIA.SamplingBoundary

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

/-- One-step symbolic elimination suffices for full restricted-quantifier
collapse. This compositional theorem does not assume a semantic sampling set
is already a symbolic elimination procedure. -/
theorem presburgerRQC_of_oneStep
    (eliminate : CutResidueEliminationObligation) : PresburgerRQCObligation := by
  intro σ V φ
  induction φ with
  | atom a =>
      exact ⟨⟨.atom a, .atom a, fun _ _ => Iff.rfl⟩⟩
  | rel r z xs =>
      exact ⟨⟨.rel r z xs, .rel r z xs, fun _ _ => Iff.rfl⟩⟩
  | time x =>
      exact ⟨⟨.time x, .time x, fun _ _ => Iff.rfl⟩⟩
  | data x =>
      exact ⟨⟨.data x, .data x, fun _ _ => Iff.rfl⟩⟩
  | neg φ ih =>
      obtain ⟨r⟩ := ih
      exact ⟨⟨.neg r.output, .neg r.onlyAdom,
        fun M ν => not_congr (r.correct M ν)⟩⟩
  | conj φ ψ ihφ ihψ =>
      obtain ⟨r⟩ := ihφ
      obtain ⟨s⟩ := ihψ
      exact ⟨⟨.conj r.output s.output, .conj r.onlyAdom s.onlyAdom,
        fun M ν => and_congr (r.correct M ν) (s.correct M ν)⟩⟩
  | ex φ ih =>
      obtain ⟨r⟩ := ih
      obtain ⟨s⟩ := eliminate r.output r.onlyAdom
      refine ⟨⟨s.output, s.onlyAdom, ?_⟩⟩
      intro M ν
      apply (s.correct M ν).trans
      change (∃ x : Int, EmbeddedFormula.sat M (extendInt ν x) r.output) ↔
        ∃ x : Int, EmbeddedFormula.sat M (extendInt ν x) φ
      exact exists_congr (fun x => r.correct M (extendInt ν x))
  | exAdom φ ih =>
      obtain ⟨r⟩ := ih
      refine ⟨⟨.exAdom r.output, .exAdom r.onlyAdom, ?_⟩⟩
      intro M ν
      change (∃ x : Int, x ∈ M.activeDomain ∧
        EmbeddedFormula.sat M (extendInt ν x) r.output) ↔
        ∃ x : Int, x ∈ M.activeDomain ∧
          EmbeddedFormula.sat M (extendInt ν x) φ
      exact exists_congr (fun x => and_congr Iff.rfl (r.correct M (extendInt ν x)))

end RV.Extensions.UniformTC0.LIA
