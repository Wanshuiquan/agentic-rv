module

public import Extensions.Targets

@[expose] public section

namespace RV.Extensions

/-- The extra real argument of FO satisfaction is semantically irrelevant.
FO time references are explicit variables in the flattened signature. -/
theorem fo_sat_time_irrelevant {σ : Vocabulary} {V : Type}
    (M : EventSequence σ) (φ : FOFormula σ V) (ν : V → ℝ) (s t : ℝ) :
    FOFormula.sat M s ν φ ↔ FOFormula.sat M t ν φ := by
  induction φ with
  | atom a => rfl
  | rel r z xs => rfl
  | time x => rfl
  | data x => rfl
  | neg φ ih => exact not_congr (ih ν)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ ν) (ihψ ν)
  | ex φ ih => exact exists_congr (fun a => ih (extend ν a))
  | exAdom φ ih =>
      exact exists_congr (fun a => and_congr Iff.rfl (ih (extend ν a)))

/-- The external interface implies the open collapse goal, but this bridge
alone does not construct an inhabitant of either one. -/
theorem foCollapse_of_external {σ : Vocabulary} (C : ExternalAdomCollapse σ) :
    FOCollapseStatement σ := by
  intro V ψ
  exact ⟨C.collapse ψ, C.onlyAdom ψ, fun M ν => (C.sat_collapse M 0 ν ψ).symm⟩

/-- Every full FO collapse proof immediately solves the semantic core target.
The only remaining premise is displayed explicitly. -/
theorem finalCore_of_foCollapse {σ : Vocabulary} (h : FOCollapseStatement σ) :
    FinalCoreStatement σ := by
  intro V φ
  obtain ⟨χ, hχ, hcorrect⟩ := h (Option V) (trans φ.val)
  refine ⟨χ, hχ, ?_⟩
  intro M ν t ht
  exact (trans_correct M φ.val ν t 0 ht).trans (hcorrect M (extend ν t))

/-- An input's selected query is always one of its encoded timestamps. -/
theorem RationalInput.queryTime_mem {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) : x.queryTime ∈ x.toEvent.times := by
  classical
  exact Finset.mem_image.mpr ⟨x.query, Finset.mem_univ _, rfl⟩

/-- Specialization of the existing checked structural translation to the
concrete rational inputs of the complexity target. No collapse is assumed. -/
theorem rationalInput_translation {σ : Vocabulary} {n : Nat}
    (x : RationalInput σ n) (φ : MFOLTL σ (Fin n)) :
    TemporalFormula.sat x.toEvent x.queryTime x.realValuation φ.val ↔
      FOFormula.sat x.toEvent 0 (extend x.realValuation x.queryTime) (trans φ.val) :=
  trans_correct x.toEvent φ.val x.realValuation x.queryTime 0 x.queryTime_mem

/-- Structural induction reduces full collapse to one real-existential
elimination. Its hypothesis is explicit and is not proved here. -/
theorem foCollapse_of_realExistsElimination {σ : Vocabulary}
    (h : RealExistsEliminationStatement σ) : FOCollapseStatement σ := by
  intro V ψ
  induction ψ with
  | atom a => exact ⟨.atom a, .atom a, fun _ _ => Iff.rfl⟩
  | rel r z xs => exact ⟨.rel r z xs, .rel r z xs, fun _ _ => Iff.rfl⟩
  | time x => exact ⟨.time x, .time x, fun _ _ => Iff.rfl⟩
  | data x => exact ⟨.data x, .data x, fun _ _ => Iff.rfl⟩
  | neg ψ ih =>
      obtain ⟨χ, hχ, heq⟩ := ih
      exact ⟨.neg χ, .neg hχ, fun M ν => not_congr (heq M ν)⟩
  | conj ψ ξ ihψ ihξ =>
      obtain ⟨χ, hχ, heqχ⟩ := ihψ
      obtain ⟨η, hη, heqη⟩ := ihξ
      exact ⟨.conj χ η, .conj hχ hη, fun M ν => and_congr (heqχ M ν) (heqη M ν)⟩
  | ex ψ ih =>
      obtain ⟨χ, hχ, heqχ⟩ := ih
      obtain ⟨η, hη, heqη⟩ := h _ χ hχ
      refine ⟨η, hη, fun M ν => ?_⟩
      exact (exists_congr (fun a => heqχ M (extend ν a))).trans (heqη M ν)
  | exAdom ψ ih =>
      obtain ⟨χ, hχ, heqχ⟩ := ih
      exact ⟨.exAdom χ, .exAdom hχ, fun M ν =>
        exists_congr (fun a => and_congr Iff.rfl (heqχ M (extend ν a)))⟩

/-- Exact identification of the semantic elimination obligation. -/
theorem foCollapse_iff_realExistsElimination {σ : Vocabulary} :
    FOCollapseStatement σ ↔ RealExistsEliminationStatement σ := by
  constructor
  · intro h V ψ _
    exact h V (.ex ψ)
  · exact foCollapse_of_realExistsElimination

/-- A core witness gives identical binary languages, including malformed
input rejection. -/
theorem evaluationLanguage_eq_of_core_witness {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : MFOLTL σ (Fin n))
    (ψ : FOFormula σ (Option (Fin n)))
    (h : ∀ (M : EventSequence σ) (ν : Fin n → ℝ) (t : ℝ), t ∈ M.times →
      (TemporalFormula.sat M t ν φ.val ↔ FOFormula.sat M 0 (extend ν t) ψ)) :
    EvaluationLanguage order φ = FOEvaluationLanguage order ψ := by
  funext bits
  apply propext
  unfold EvaluationLanguage FOEvaluationLanguage
  exact exists_congr (fun x => and_congr Iff.rfl
    (h x.toEvent x.realValuation x.queryTime x.queryTime_mem))

/-- Conditional composition of two missing foundations. Neither premise is
supplied here or hidden in the semantics of a circuit gate. -/
theorem dataTC0_of_core_and_adomFO {σ : Vocabulary}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (hcore : FinalCoreStatement σ) (hcircuit : AdomFODataTC0Statement σ order) :
    DataTC0Statement σ order := by
  intro n φ
  obtain ⟨ψ, hψ, heq⟩ := hcore (Fin n) φ
  rw [evaluationLanguage_eq_of_core_witness order φ ψ heq]
  exact hcircuit n ψ hψ

/-- Full target conditional on exactly the two outstanding foundations.
This theorem documents the composition; it is not a proof of `FinalGoal`
without arguments. -/
theorem finalGoal_of_foundations {σ : Vocabulary}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (helim : RealExistsEliminationStatement σ)
    (hbits : AdomFODataTC0Statement σ order) : FinalGoal σ order := by
  have hcore := finalCore_of_foCollapse (foCollapse_of_realExistsElimination helim)
  exact ⟨hcore, dataTC0_of_core_and_adomFO order hcore hbits⟩

end RV.Extensions
