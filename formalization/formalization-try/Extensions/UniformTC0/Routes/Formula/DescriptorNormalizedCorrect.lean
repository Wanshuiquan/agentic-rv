module

public import Extensions.UniformTC0.Routes.Formula.DescriptorNormalizedTable
public import Extensions.UniformTC0.Routes.Formula.DescriptorKindCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open RV.Extensions Machines Model Totalization
noncomputable section
variable {S : Type} {m N : Nat}

@[simp] theorem kindMatches_input (K : GateKind N) (p : Nat) :
    kindMatches .input K p = true ↔ ∃ hi : p < N, K = .input ⟨p,hi⟩ := by
  cases K with
  | input i =>
    simp only [kindMatches, decide_eq_true_eq, GateKind.input.injEq, Fin.ext_iff]
    constructor
    · intro h; exact ⟨h ▸ i.isLt, h.symm⟩
    · rintro ⟨_,h⟩; exact h.symm
  | const b => simp [kindMatches]
  | neg => simp [kindMatches]
  | threshold t => simp [kindMatches]

@[simp] theorem kindMatches_const (K : GateKind N) (p : Nat) (b : Bool) :
    kindMatches (.constant b) K p = true ↔ K = .const b := by
  cases K <;> simp [kindMatches]

@[simp] theorem kindMatches_neg (K : GateKind N) (p : Nat) :
    kindMatches .negation K p = true ↔ K = .neg := by
  cases K <;> simp [kindMatches]

@[simp] theorem kindMatches_threshold (K : GateKind N) (p : Nat) :
    kindMatches .threshold K p = true ↔ K = .threshold p := by
  cases K <;> simp [kindMatches, eq_comm]

/-- Range-checked descriptor queries are exactly a circuit's whole direct
connection table once its local structure has been identified. -/
theorem descriptorAnswers_correct (D : Descriptor S m) (root : Nat → S)
    (depth k : Nat) (C : IndexedCircuit N)
    (hcount : C.gateCount = block D depth (root k))
    (hout : C.output.val = outputAddress D depth (root k))
    (hkind : ∀ (g : Fin C.gateCount) (test : KindTest) (p : Nat),
      kindValue D test depth ⟨root k,g.val,p⟩ = kindMatches test (C.kind g) p)
    (hedge : ∀ p c : Fin C.gateCount,
      edgeValue D depth ⟨root k,p.val,c.val⟩ = C.edge p c)
    (q : LocalQuery) :
    (descriptorAnswers D root depth).atLevel k q = answerAt C q := by
  rw [block_eq_budget] at hcount
  cases q with
  | gateExists length gate => simp [NormalizedQueryTable.Answers.atLevel,
      descriptorAnswers, gateRange, answerAt, hcount]
  | isOutput length gate =>
    apply Bool.eq_iff_iff.mpr
    simp [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
      answerAt, ← hcount, Fin.ext_iff, hout]
  | isInput length gate p =>
    apply Bool.eq_iff_iff.mpr
    by_cases hg : gate < C.gateCount
    · simpa [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
        answerAt, ← hcount, hg, initialQuery, hkind ⟨gate,hg⟩ .input p] using
        (kindMatches_input (C.kind ⟨gate,hg⟩) p)
    · simp [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
        answerAt, ← hcount, hg]
  | isConst length gate b =>
    apply Bool.eq_iff_iff.mpr
    by_cases hg : gate < C.gateCount
    · cases b <;>
        simpa [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
          answerAt, ← hcount, hg, initialQuery, hkind ⟨gate,hg⟩] using
          (kindMatches_const (C.kind ⟨gate,hg⟩) 0 _)
    · cases b <;> simp [NormalizedQueryTable.Answers.atLevel, descriptorAnswers,
        gateRange, answerAt, ← hcount, hg]
  | isNeg length gate =>
    apply Bool.eq_iff_iff.mpr
    by_cases hg : gate < C.gateCount
    · simpa [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
        answerAt, ← hcount, hg, initialQuery, hkind ⟨gate,hg⟩ .negation 0] using
        (kindMatches_neg (C.kind ⟨gate,hg⟩) 0)
    · simp [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
        answerAt, ← hcount, hg]
  | isThreshold length gate p =>
    apply Bool.eq_iff_iff.mpr
    by_cases hg : gate < C.gateCount
    · simpa [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
        answerAt, ← hcount, hg, initialQuery, hkind ⟨gate,hg⟩ .threshold p] using
        (kindMatches_threshold (C.kind ⟨gate,hg⟩) p)
    · simp [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
        answerAt, ← hcount, hg]
  | edge length p c =>
    apply Bool.eq_iff_iff.mpr
    by_cases hp : p < C.gateCount <;> by_cases hc : c < C.gateCount
    · simp [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
        parameterRange, answerAt, ← hcount, hp, hc, initialQuery, hedge ⟨p,hp⟩ ⟨c,hc⟩]
    all_goals simp [NormalizedQueryTable.Answers.atLevel, descriptorAnswers, gateRange,
      parameterRange, answerAt, ← hcount, hp, hc]

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
