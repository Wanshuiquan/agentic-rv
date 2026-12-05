module

public import Extensions.UniformTC0.LIA.FormulaCuts.Cardinality

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

variable {σ : Vocabulary}

namespace Atom

/-- A positive period divisible by the modulus of this atom. -/
def period {V : Type u} : Atom V → Nat
  | .congr c => c.modulus
  | _ => 1

theorem period_pos {V : Type u} (a : Atom V) : 0 < a.period := by
  cases a with
  | congr c => exact c.positive
  | _ => simp [period]

theorem commonPeriod_period {V : Type u} (a : Atom V) :
    a.CommonPeriod (a.period : Int) := by
  cases a <;> simp [period, CommonPeriod]

end Atom

namespace EmbeddedFormula

/-- The product of all positive atom periods. It is syntax-dependent and
therefore fixed independently of the database and valuation. -/
def period : EmbeddedFormula σ W → Nat
  | .atom a => a.period
  | .rel _ _ _ | .time _ | .data _ => 1
  | .neg φ => φ.period
  | .conj φ ψ => φ.period * ψ.period
  | .ex φ | .exAdom φ => φ.period

theorem period_pos (φ : EmbeddedFormula σ W) : 0 < φ.period := by
  induction φ with
  | atom a => exact a.period_pos
  | rel | time | data => simp [period]
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ => simpa [period] using Nat.mul_pos ihφ ihψ
  | ex φ ih | exAdom φ ih => exact ih

theorem commonPeriod_of_dvd (φ : EmbeddedFormula σ W) {m n : Int}
    (hm : φ.CommonPeriod m) (hmn : m ∣ n) : φ.CommonPeriod n := by
  induction φ with
  | atom a =>
      cases a <;> simp_all [CommonPeriod, Atom.CommonPeriod]
      exact dvd_trans hm hmn
  | rel | time | data => trivial
  | neg φ ih => exact ih hm
  | conj φ ψ ihφ ihψ => exact ⟨ihφ hm.1, ihψ hm.2⟩
  | ex φ ih | exAdom φ ih => exact ih hm

theorem commonPeriod_period (φ : EmbeddedFormula σ W) :
    φ.CommonPeriod (φ.period : Int) := by
  induction φ with
  | atom a => exact a.commonPeriod_period
  | rel | time | data => simp [CommonPeriod]
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ =>
      constructor
      · apply commonPeriod_of_dvd φ ihφ
        refine ⟨(ψ.period : Int), ?_⟩
        simp [period]
      · apply commonPeriod_of_dvd ψ ihψ
        refine ⟨(φ.period : Int), ?_⟩
        simp [period, mul_comm]
  | ex φ ih | exAdom φ ih => exact ih

theorem period_int_pos (φ : EmbeddedFormula σ W) :
    0 < (φ.period : Int) := by
  exact_mod_cast φ.period_pos

/-- The explicit cut-and-residue samples form a genuine `CandidateSet`, with
fixed polynomial constants and no semantic truth oracle in their definition. -/
theorem nonempty_candidateSet_of_onlyAdom {V : Type u}
    (φ : EmbeddedFormula σ (Option V)) (hφ : φ.OnlyAdom) :
    Nonempty (CandidateSet φ) := by
  rcases exists_formulaCuts_poly hφ with ⟨c, k, hcuts⟩
  let m : Int := (φ.period : Int)
  have hm : 0 < m := φ.period_int_pos
  refine ⟨{
    candidates := fun M ν => cutSamples (formulaCuts hφ M ν) m
    constant := m.toNat + c * (2 * m.toNat + 1)
    exponent := k
    card_le := ?_
    covers := ?_ }⟩
  · intro M ν
    exact card_cutSamples_poly (formulaCuts hφ M ν) m hm
      M.activeDomain.card c k (hcuts M ν)
  · intro M ν x hx
    rcases exists_cutSample (formulaCuts hφ M ν) hm with
      ⟨y, hy, hmod, horder⟩
    refine ⟨y, hy, ?_⟩
    exact (sat_formulaCuts_invariant hφ M ν φ.commonPeriod_period
      horder hmod.symm).mp hx

/-- Existential truth of a restricted body can be checked over the explicit
finite, polynomially bounded candidate set constructed above. -/
theorem exists_candidateSet_of_onlyAdom {V : Type u}
    (φ : EmbeddedFormula σ (Option V)) (hφ : φ.OnlyAdom) :
    ∃ S : CandidateSet φ, ∀ (M : IntEventDatabase σ) (ν : V → Int),
      (∃ x : Int, sat M (extendInt ν x) φ) ↔
        ∃ x ∈ S.candidates M ν, sat M (extendInt ν x) φ := by
  rcases nonempty_candidateSet_of_onlyAdom φ hφ with ⟨S⟩
  exact ⟨S, fun M ν => S.exists_iff φ M ν⟩

end EmbeddedFormula

end
end RV.Extensions.UniformTC0.LIA
