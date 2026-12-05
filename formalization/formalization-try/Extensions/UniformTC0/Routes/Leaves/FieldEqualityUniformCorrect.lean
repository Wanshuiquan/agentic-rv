module

public import Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform

open Model Machines.PresburgerPredicates Machines
open Totalization
open Formula Formula.GateBlock


@[simp] theorem div_nine_lt (x w : Nat) : x / 9 < w ↔ x < 9 * w := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 9)]
  simp [Nat.mul_comm]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem table_valid (w : Nat) (q : LocalQuery) (hlen : queryLength q = w+w) :
    table.answers.answer q = answerAt (directCircuit w) q := by
  classical
  cases q
  case isConst n g value =>
    simp only [queryLength] at hlen
    subst n
    rw [show table.answers.answer (.isConst (w+w) g value) = false by
      cases value <;> simp [table, Table.answers, LocalCases.Answers.answer,
        Predicate.evalPair, Predicate.eval, AffineQueries.form, evenLength,
        zeroGate] <;> omega]
    symm
    apply Bool.eq_false_iff.mpr
    intro htrue
    simp only [answerAt, decide_eq_true_eq] at htrue
    rcases htrue with ⟨hg, hkind⟩
    simp only [directCircuit] at hkind
    split at hkind
    · split at hkind <;> simp_all <;> omega
    · cases value <;> simp at hkind
  all_goals simp only [queryLength] at hlen
  all_goals subst_vars
  all_goals have hhalf : (w+w)/2 = w := by omega
  all_goals
    apply Bool.eq_iff_iff.mpr
    dsimp only [answerAt]
    simp [table, Table.answers, LocalCases.Answers.answer, Predicate.evalPair,
      Predicate.eval, AffineQueries.form, evenLength, zeroGate, validGate,
      blockGate, rootGate, residue, childResidue, anyResidue, FieldEquality.circuit,
      FieldEquality.bitBlock, FieldEquality.bitCircuit, FieldEquality.oneBitBase,
      mapInputs, Arithmetic.UnsignedComparison.kind, Fin.ext_iff, hhalf,
      div_nine_lt, directCircuit, directCircuit_edge_iff, show (w+w)%2=0 by omega]
  all_goals try omega
  all_goals try (split <;> (try simp_all) <;> try omega)
  all_goals try (split <;> (try simp_all) <;> try omega)
  all_goals try simp only [directCircuit_edge_iff, decide_eq_true_eq]
  all_goals try simp [connected]
  case edge =>
    constructor
    · intro h
      rcases h with ⟨_, h | h | h | h | h | h⟩ | h <;> omega
    · rintro ⟨_, _, h⟩
      rcases h with ⟨_, h | h | h | h | h | h⟩ | h <;> omega
  all_goals omega

end RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform
