module

public import Extensions.RQC.Arithmetic.EliminationReduction
public import Extensions.RQC.Substitution

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

abbrev SignedAtom (V : Type) := ArithAtom V × Bool

def literalSat {V : Type} (ν : V → ℝ) (a : SignedAtom V) : Prop :=
  if a.2 then a.1.eval ν else ¬ a.1.eval ν

def clauseSat {V : Type} (ν : V → ℝ) (c : List (SignedAtom V)) : Prop :=
  ∀ a ∈ c, literalSat ν a

def dnfSat {V : Type} (ν : V → ℝ) (d : List (List (SignedAtom V))) : Prop :=
  ∃ c ∈ d, clauseSat ν c

def dnfProduct {V : Type} (d e : List (List (SignedAtom V))) : List (List (SignedAtom V)) :=
  d.flatMap (fun c => e.map (fun b => c ++ b))

theorem clauseSat_append {V : Type} (ν : V → ℝ) (c d : List (SignedAtom V)) :
    clauseSat ν (c ++ d) ↔ clauseSat ν c ∧ clauseSat ν d := by
  simp only [clauseSat, List.mem_append]
  aesop

theorem dnfSat_append {V : Type} (ν : V → ℝ) (d e : List (List (SignedAtom V))) :
    dnfSat ν (d ++ e) ↔ dnfSat ν d ∨ dnfSat ν e := by
  simp only [dnfSat, List.mem_append]
  aesop

theorem dnfSat_product {V : Type} (ν : V → ℝ) (d e : List (List (SignedAtom V))) :
    dnfSat ν (dnfProduct d e) ↔ dnfSat ν d ∧ dnfSat ν e := by
  simp only [dnfSat, dnfProduct, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, hc⟩
    obtain ⟨hca, hcb⟩ := (clauseSat_append ν a b).mp hc
    exact ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩
  · rintro ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩
    exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, (clauseSat_append ν a b).mpr ⟨hca, hcb⟩⟩

/-- Boolean normalization, valid on `QuantifierFreeArithmetic` formulas.
The other constructors are unused by the correctness theorem. -/
def signDNF {σ : Vocabulary} {V : Type} (positive : Bool) :
    FOFormula σ V → List (List (SignedAtom V))
  | .atom a => [[(a, positive)]]
  | .neg φ => signDNF (!positive) φ
  | .conj φ ψ => if positive then dnfProduct (signDNF true φ) (signDNF true ψ)
      else signDNF false φ ++ signDNF false ψ
  | _ => []

theorem signDNF_correct {σ : Vocabulary} {V : Type} (M : EventSequence σ)
    {φ : FOFormula σ V} (hφ : QuantifierFreeArithmetic φ) (ν : V → ℝ) :
    ∀ b, dnfSat ν (signDNF b φ) ↔
      if b then FOFormula.sat M 0 ν φ else ¬ FOFormula.sat M 0 ν φ := by
  classical
  induction hφ with
  | atom a => intro b; cases b <;> simp [signDNF, dnfSat, clauseSat, literalSat, FOFormula.sat]
  | neg h ih => intro b; cases b <;> simp [signDNF, ih, FOFormula.sat]
  | conj h k ih ik =>
      intro b
      cases b <;> simp [signDNF, dnfSat_append, dnfSat_product, ih, ik, FOFormula.sat]
      tauto

def literalFormula {σ : Vocabulary} {V : Type} (a : SignedAtom V) : FOFormula σ V :=
  if a.2 then .atom a.1 else .neg (.atom a.1)

def clauseFormula {σ : Vocabulary} {V : Type} : List (SignedAtom V) → FOFormula σ V
  | [] => FOFormula.truth
  | a :: c => .conj (literalFormula a) (clauseFormula c)

theorem qf_clauseFormula {σ : Vocabulary} {V : Type} (c : List (SignedAtom V)) :
    QuantifierFreeArithmetic (clauseFormula (σ := σ) c) := by
  induction c with
  | nil => exact .atom _
  | cons a c ih =>
      apply QuantifierFreeArithmetic.conj _ ih
      simp only [literalFormula]
      split
      · exact .atom _
      · exact .neg (.atom _)

theorem sat_clauseFormula {σ : Vocabulary} {V : Type} (M : EventSequence σ)
    (ν : V → ℝ) (c : List (SignedAtom V)) :
    FOFormula.sat M 0 ν (clauseFormula c) ↔ clauseSat ν c := by
  induction c with
  | nil => simp [clauseFormula, FOFormula.truth, FOFormula.sat, ArithAtom.eval, Poly.eval, clauseSat]
  | cons a c ih =>
      simp only [clauseFormula, FOFormula.sat, ih, clauseSat, List.mem_cons,
        forall_eq_or_imp]
      cases a with
      | mk a b => cases b <;> rfl

/-- A precise clause-level target, sufficient for all Boolean polynomial inputs. -/
def ClauseQEStatement (σ : Vocabulary) : Prop :=
  ∀ (V : Type) (c : List (SignedAtom (Option V))),
    ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        (∃ x, clauseSat (extend ν x) c) ↔ FOFormula.sat M 0 ν χ

theorem dnf_eliminate {σ : Vocabulary} (hQE : ClauseQEStatement σ)
    {V : Type} (d : List (List (SignedAtom (Option V)))) :
    ∃ χ : FOFormula σ V, QuantifierFreeArithmetic χ ∧
      ∀ (M : EventSequence σ) (ν : V → ℝ),
        (∃ x, dnfSat (extend ν x) d) ↔ FOFormula.sat M 0 ν χ := by
  classical
  induction d with
  | nil =>
      refine ⟨FOFormula.falsity, .atom _, ?_⟩
      intro M ν
      simp [dnfSat, FOFormula.falsity, FOFormula.sat,
        ArithAtom.eval, Poly.eval]
  | cons c d ih =>
      obtain ⟨χ, hχ, eχ⟩ := hQE V c
      obtain ⟨θ, hθ, eθ⟩ := ih
      refine ⟨χ.or θ, hχ.or hθ, ?_⟩
      intro M ν
      have hsplit : (∃ x, dnfSat (extend ν x) (c :: d)) ↔
          (∃ x, clauseSat (extend ν x) c) ∨ (∃ x, dnfSat (extend ν x) d) := by
        simp only [dnfSat, List.mem_cons]
        aesop
      rw [hsplit, eχ, eθ]
      simp only [FOFormula.or, FOFormula.sat]
      tauto

theorem oneVariableQE_of_clauseQE {σ : Vocabulary} (hQE : ClauseQEStatement σ) :
    OneVariableQEStatement σ := by
  intro V φ hφ
  obtain ⟨χ, hχ, he⟩ := dnf_eliminate hQE (signDNF true φ)
  refine ⟨χ, hχ, ?_⟩
  intro M ν
  rw [← he]
  change (∃ x, FOFormula.sat M 0 (extend ν x) φ) ↔ _
  apply exists_congr
  intro x
  simpa using (signDNF_correct M hφ (extend ν x) true).symm

theorem clauseQE_of_oneVariableQE {σ : Vocabulary} (hQE : OneVariableQEStatement σ) :
    ClauseQEStatement σ := by
  intro V c
  obtain ⟨χ, hχ, he⟩ := hQE V (clauseFormula c) (qf_clauseFormula c)
  refine ⟨χ, hχ, ?_⟩
  intro M ν
  rw [← he]
  change _ ↔ ∃ x, FOFormula.sat M 0 (extend ν x) (clauseFormula c)
  apply exists_congr
  intro x
  exact (sat_clauseFormula M (extend ν x) c).symm

theorem pureRealQE_iff_clauseQE {σ : Vocabulary} :
    PureRealQEStatement σ ↔ ClauseQEStatement σ :=
  pureRealQE_iff_oneVariableQE.trans
    ⟨clauseQE_of_oneVariableQE, oneVariableQE_of_clauseQE⟩

end RV.Extensions.RQC.Arithmetic
