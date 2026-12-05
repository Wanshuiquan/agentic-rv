module

public import Extensions.UniformTC0.Routes.Leaves.InputBit
public import Extensions.UniformTC0.Routes.Machines.PresburgerFinite
public import Extensions.UniformTC0.Routes.Totalization.Base

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.DatabaseQueryTable
open Model Machines
open Machines.PresburgerPredicates
open RV.Extensions.UniformTC0.Routes.Totalization
noncomputable section

def family (port length : Nat) : IndexedCircuit length :=
  if h : port < length then InputBit.circuit length ⟨port, h⟩
  else constantCircuit length false

@[simp] theorem family_valid (port length : Nat) (h : port < length) :
    family port length = InputBit.circuit length ⟨port, h⟩ := by
  simp [family, h]

@[simp] theorem family_invalid (port length : Nat) (h : ¬port < length) :
    family port length = constantCircuit length false := by
  simp [family, h]

def zeroGate : Predicate := .eq 0 1 0 0
def portValid (port : Nat) : Predicate := .lt (-1) 0 0 (-Int.ofNat port)
def portInvalid (port : Nat) : Predicate := .lt 1 0 0 (Int.ofNat (port + 1))
def parameterIs (port : Nat) : Predicate := .eq 0 0 1 (Int.ofNat port)
def never : Predicate := .eq 0 0 0 1

def table (port : Nat) : PresburgerPredicates.Table where
  gateExists := zeroGate
  isOutput := zeroGate
  isInput := .conj zeroGate (.conj (portValid port) (parameterIs port))
  isConstFalse := .conj zeroGate (portInvalid port)
  isConstTrue := never
  isNeg := never
  isThreshold := never
  edge := never

private theorem zeroGate_eval (q : Nat × Nat × Nat) :
    zeroGate.eval q = decide (q.2.1 = 0) := by
  simp [zeroGate, Predicate.eval, AffineQueries.form]

private theorem portValid_eval (port : Nat) (q : Nat × Nat × Nat) :
    (portValid port).eval q = decide (port < q.1) := by
  simp [portValid, Predicate.eval, AffineQueries.form]

private theorem portInvalid_eval (port : Nat) (q : Nat × Nat × Nat) :
    (portInvalid port).eval q = decide (¬port < q.1) := by
  simp [portInvalid, Predicate.eval, AffineQueries.form]

private theorem parameterIs_eval (port : Nat) (q : Nat × Nat × Nat) :
    (parameterIs port).eval q = decide (q.2.2 = port) := by
  simp [parameterIs, Predicate.eval, AffineQueries.form]

private theorem never_eval (q : Nat × Nat × Nat) : never.eval q = false := by
  simp [never, Predicate.eval, AffineQueries.form]

theorem table_correct (port : Nat) (q : LocalQuery) :
    (table port).answers.answer q = localAnswer (family port) q := by
  cases q with
  | gateExists length gate =>
      by_cases h : port < length
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, zeroGate_eval, localAnswer, InputBit.circuit]
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, zeroGate_eval, localAnswer, constantCircuit]
  | isOutput length gate =>
      by_cases h : port < length
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, zeroGate_eval, localAnswer, InputBit.circuit, Fin.ext_iff]
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, zeroGate_eval, localAnswer, constantCircuit, Fin.ext_iff]
  | isInput length gate input =>
      by_cases h : port < length
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        change (zeroGate.eval (length, gate, input) &&
          ((portValid port).eval (length, gate, input) &&
            (parameterIs port).eval (length, gate, input))) =
          decide (∃ hg : gate < 1, ∃ hi : input < length,
            (GateKind.input ⟨port, h⟩) = GateKind.input ⟨input, hi⟩)
        rw [zeroGate_eval, portValid_eval, parameterIs_eval]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hg, _, hi⟩
          subst gate
          subst input
          exact ⟨by omega, h, rfl⟩
        · rintro ⟨hg, hi, heq⟩
          have hv : port = input := by
            simpa using congrArg
              (fun z : GateKind length => match z with | .input i => i.val | _ => 0) heq
          exact ⟨by omega, h, hv.symm⟩
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, Predicate.eval, zeroGate, portValid, parameterIs,
          AffineQueries.form, localAnswer, constantCircuit, h] <;> omega
  | isConst length gate value =>
      cases value <;> by_cases h : port < length
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, Predicate.eval, zeroGate, portInvalid, never,
          AffineQueries.form, localAnswer, InputBit.circuit, h] <;> omega
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, Predicate.eval, zeroGate, portInvalid, never,
          AffineQueries.form, localAnswer, constantCircuit, h] <;> omega
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, Predicate.eval, zeroGate, portInvalid, never,
          AffineQueries.form, localAnswer, InputBit.circuit, h] <;> omega
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, Predicate.eval, zeroGate, portInvalid, never,
          AffineQueries.form, localAnswer, constantCircuit, h] <;> omega
  | isNeg length gate =>
      by_cases h : port < length
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, never_eval, localAnswer, InputBit.circuit]
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, never_eval, localAnswer, constantCircuit]
  | isThreshold length gate cutoff =>
      by_cases h : port < length
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, never_eval, localAnswer, InputBit.circuit]
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, never_eval, localAnswer, constantCircuit]
  | edge length parent child =>
      by_cases h : port < length
      · simp only [localAnswer]
        rw [show family port length = InputBit.circuit length ⟨port, h⟩ from family_valid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, never_eval, localAnswer, InputBit.circuit]
      · simp only [localAnswer]
        rw [family_invalid port length h]
        simp [table, PresburgerPredicates.Table.answers, LocalCases.Answers.answer,
          Predicate.evalPair, never_eval, localAnswer, constantCircuit]

noncomputable def witness (port : Nat) :
    BoolLinearWitness LocalQuery.encode (localAnswer (family port)) :=
  (table port).witness.congr (table_correct port)

theorem family_uniform (port : Nat) :
    IsBinaryDirectConnectionUniform (family port) :=
  (witness port).computableInLinearQueryTime

end
end RV.Extensions.UniformTC0.Routes.Leaves.DatabaseQueryTable
