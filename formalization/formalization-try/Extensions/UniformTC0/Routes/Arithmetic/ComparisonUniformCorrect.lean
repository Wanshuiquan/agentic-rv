module

public import Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
open Model Machines.PresburgerPredicates Machines
open Totalization

noncomputable local instance (w p c : Nat) : Decidable (UnsignedComparison.connected w p c) :=
  Classical.propDecidable _

theorem connected_ranges {w p c : Nat} (h : UnsignedComparison.connected w p c) :
    p < 8*w+1 ∧ c < 8*w+1 := by
  rcases h with h | h | h | h | h | h | h
  · rcases h with ⟨h1,h2,h3⟩; omega
  · rcases h with ⟨h1,h2,h3⟩; omega
  · rcases h with ⟨h1,h2,h3 | h3⟩ <;> omega
  · rcases h with ⟨h1,h2,h3 | h3⟩ <;> omega
  · rcases h with ⟨h1,h2,h3 | h3⟩ <;> omega
  · rcases h with ⟨h1,h2,h3 | h3 | h3⟩
    · omega
    · omega
    · rcases h3 with ⟨h31,h32,h33⟩; omega
  · rcases h with ⟨h1,h2,h3⟩; omega

theorem edge_exists_iff (w p c : Nat) :
    (∃ (hp : p < 8*w+1) (hc : c < 8*w+1),
        decide (UnsignedComparison.connected w p c) = true) ↔
      UnsignedComparison.connected w p c := by
  constructor
  · rintro ⟨_,_,h⟩; exact of_decide_eq_true h
  · intro h
    exact ⟨(connected_ranges h).1,(connected_ranges h).2,decide_eq_true h⟩

def connectedAdd (w p c : Nat) : Prop :=
  (2*w ≤ p ∧ p < 3*w ∧ c+2*w=p) ∨
  (3*w ≤ p ∧ p < 4*w ∧ c+2*w=p) ∨
  (4*w ≤ p ∧ p < 5*w ∧ (c+2*w=p ∨ c+w=p)) ∨
  (5*w ≤ p ∧ p < 6*w ∧ (c+5*w=p ∨ c+4*w=p)) ∨
  (6*w ≤ p ∧ p < 7*w ∧ (c+2*w=p ∨ c+w=p)) ∨
  (7*w ≤ p ∧ p < 8*w ∧
    (c+5*w=p ∨ c+6*w=p ∨ (6*w ≤ c ∧ c < 7*w ∧ p < c+w))) ∨
  (p=8*w ∧ 7*w ≤ c ∧ c<8*w)

theorem connected_iff_add (w p c : Nat) :
    UnsignedComparison.connected w p c ↔ connectedAdd w p c := by
  unfold UnsignedComparison.connected connectedAdd
  repeat' apply or_congr
  all_goals omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
 theorem table_valid (w : Nat) (q : LocalQuery) (hlen : queryLength q = w+w) :
    table.answers.answer q = answerAt (UnsignedComparison.circuit w) q := by
  classical
  cases q
  case isConst n g value =>
    simp only [queryLength] at hlen
    subst n
    cases value <;>
      dsimp [table,Table.answers,LocalCases.Answers.answer,answerAt,
        UnsignedComparison.circuit,UnsignedComparison.kind,UnsignedComparison.gateCount]
    all_goals split_ifs <;>
      simp [Predicate.evalPair,Predicate.eval,AffineQueries.form,evenLength,zeroGate,E,L]
    all_goals omega
  all_goals simp only [queryLength] at hlen
  all_goals subst_vars
  all_goals
    apply Bool.eq_iff_iff.mpr
    dsimp only [answerAt, UnsignedComparison.circuit, UnsignedComparison.gateCount,
      UnsignedComparison.kind, UnsignedComparison.outputIndex]
    simp [table, Table.answers, LocalCases.Answers.answer, Predicate.evalPair,
      Predicate.eval, AffineQueries.form, evenLength, zeroGate, E, L, Fin.ext_iff]
  all_goals try omega
  all_goals try (split_ifs <;> simp_all <;> omega)
  rename_i p c
  have hr : (c ≤ 8*w ∧ p ≤ 8*w ∧ UnsignedComparison.connected w p c) ↔
      UnsignedComparison.connected w p c := by
    constructor
    · exact fun h => h.2.2
    · intro h
      have hb := connected_ranges h
      exact ⟨by omega,by omega,h⟩
  rw [hr,connected_iff_add]
  have hm : (w+w)%2=0 := by omega
  simp only [hm, true_and]
  unfold connectedAdd
  conv_rhs => rw [← or_assoc]
  repeat' apply or_congr
  all_goals omega

end RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
