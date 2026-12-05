module
public import Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniformCorrect
@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform
open Model Totalization Formula Formula.GateBlock
open Machines.PresburgerPredicates

set_option pp.universes false in
set_option pp.all false in
theorem directCircuit_eq (w : Nat) : directCircuit w = FieldEquality.circuit w := by
  classical
  unfold directCircuit
  rw [Model.IndexedCircuit.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · apply heq_of_eq
    funext g
    rcases parallel_gate_cases w (by omega : 0 < 9) g with ⟨i, r, rfl⟩ | rfl
    · rw [parallelThreshold_kind_embed]
      have hi := i.isLt
      have hlt : (Formula.GateBlock.embed w i r).val < w * 9 := by
        simp only [Formula.GateBlock.embed_val]
        have hr := r.isLt
        nlinarith
      rw [dif_pos hlt]
      have hmod : (Formula.GateBlock.embed w i r).val % 9 = r.val := by
        have h := congrArg Fin.val
          (localIndex_embed w (by omega : 0 < 9) i r)
        exact h
      rw [hmod]
      have hdiv : (Formula.GateBlock.embed w i r).val / 9 = i.val := by
        have h := congrArg Fin.val
          (blockIndex_embed w (by omega : 0 < 9) i r)
        exact h
      fin_cases r <;> norm_num at hdiv ⊢ <;>
        simp [FieldEquality.bitBlock, FieldEquality.bitCircuit,
          FieldEquality.oneBitBase, mapInputs, Arithmetic.UnsignedComparison.kind,
          FieldEquality.bitPorts, Formula.GateBlock.embed, Nat.add_mod,
          Nat.mul_comm, Nat.mul_add_div (by omega : 0 < 9),
          Nat.div_eq_of_lt, Fin.ext_iff, hdiv] <;> omega
    · rw [parallelThreshold_kind_root]
      simp [Formula.GateBlock.root]
  · apply heq_of_eq
    funext p c
    change decide (connected w p.val c.val) =
      (parallelThreshold w (by omega) (FieldEquality.bitBlock w) w).edge p c
    rcases parallel_gate_cases w (by omega : 0 < 9) p with ⟨i, q, rfl⟩ | rfl
    · rcases parallel_gate_cases w (by omega : 0 < 9) c with ⟨j, r, rfl⟩ | rfl
      · by_cases hij : i = j
        · subst j
          rw [parallelThreshold_edge_embed_same]
          fin_cases q <;> fin_cases r <;>
            simp [connected, FieldEquality.bitBlock, FieldEquality.bitCircuit,
              FieldEquality.oneBitBase, mapInputs,
              Arithmetic.UnsignedComparison.connected,
              Formula.GateBlock.embed] <;> omega
        · rw [parallelThreshold_edge_embed_cross _ _ _ _ _ _ _ _ hij]
          simp [connected, Formula.GateBlock.embed]
          omega
      · rw [parallelThreshold_edge_embed_root]
        simp [connected, Formula.GateBlock.embed, Formula.GateBlock.root]
        omega
    · apply Bool.eq_iff_iff.mpr
      rw [parallelThreshold_edge_root]
      rcases parallel_gate_cases w (by omega : 0 < 9) c with ⟨j, r, rfl⟩ | rfl
      · fin_cases r <;>
          simp [connected, FieldEquality.bitBlock, FieldEquality.bitCircuit,
            FieldEquality.oneBitBase, Formula.GateBlock.embed,
            Formula.GateBlock.root, Arithmetic.UnsignedComparison.equalIndex] <;> omega
      · constructor
        · intro h
          simp [connected, Formula.GateBlock.root] at h
        · rintro ⟨x, h⟩
          have hx := x.isLt
          have hv := congrArg Fin.val h
          simp [Formula.GateBlock.root, Formula.GateBlock.embed,
            Arithmetic.UnsignedComparison.equalIndex] at hv
          omega
  · apply heq_of_eq
    rfl

end RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform

open Model Machines Totalization
open Machines.PresburgerPredicates

/-- Actual input length of two adjacent equal-width fields. -/
def inputWidth (w : Nat) : Nat := w + w

/-- Recover the common field width from the actual input length. -/
def recoverWidth (n : Nat) : Nat := n / 2

@[simp] theorem recoverWidth_inputWidth (w : Nat) :
    recoverWidth (inputWidth w) = w := by
  simp [recoverWidth, inputWidth]
  omega

/-- The total all-length family: even lengths use the explicit equality DAG;
odd lengths use the real one-gate rejecting circuit. -/
noncomputable def family (n : Nat) : IndexedCircuit n :=
  selectFamily inputWidth recoverWidth directCircuit n

@[simp] theorem directCircuit_wellFormed (w : Nat) :
    (directCircuit w).WellFormed := by
  rw [directCircuit_eq]
  exact FieldEquality.circuit_wellFormed w

theorem directCircuit_depthAtMost (w : Nat) :
    (directCircuit w).DepthAtMost 6 := by
  rw [directCircuit_eq]
  exact FieldEquality.circuit_depthAtMost w

@[simp] theorem directCircuit_accepts_iff (w : Nat)
    (input : Fin (w + w) → Bool) :
    (directCircuit w).Accepts input ↔
      ∀ i : Fin w,
        input ⟨i.val, by omega⟩ = input ⟨w + i.val, by omega⟩ := by
  rw [directCircuit_eq]
  exact FieldEquality.accepts_iff w input

@[simp] theorem family_wellFormed (n : Nat) : (family n).WellFormed :=
  selectFamily_wellFormed inputWidth recoverWidth directCircuit
    directCircuit_wellFormed n

theorem family_depthAtMost (n : Nat) : (family n).DepthAtMost 6 :=
  selectFamily_depth inputWidth recoverWidth directCircuit 6
    directCircuit_depthAtMost n

theorem family_gateCount_le (n : Nat) :
    (family n).gateCount ≤ 9 * (n + 1) := by
  simpa [family, pow_one] using
    (selectFamily_size inputWidth recoverWidth directCircuit 9 1 (by omega)
      (fun w => by
        simp [directCircuit, inputWidth]
        omega) n)

/-- Total language of two adjacent equal-width Boolean fields.  Odd-length
words are outside the language. -/
def language (bits : List Bool) : Prop :=
  ∃ (w : Nat) (h : w + w = bits.length),
    ∀ i : Fin w,
      bits.get ⟨i.val, by omega⟩ = bits.get ⟨w + i.val, by omega⟩

theorem family_accepts (n : Nat) (input : Fin n → Bool) :
    (family n).Accepts input ↔ language (List.ofFn input) := by
  by_cases hvalid : ∃ w, w + w = n
  · obtain ⟨w, rfl⟩ := hvalid
    rw [show family (w + w) = directCircuit w by
      exact selectFamily_valid inputWidth recoverWidth recoverWidth_inputWidth
        directCircuit w]
    rw [directCircuit_accepts_iff]
    constructor
    · intro h
      exact ⟨w, by simp, by simpa using h⟩
    · rintro ⟨w', hlen, h⟩
      have hw : w' = w := by
        simp only [List.length_ofFn] at hlen
        omega
      subst w'
      simpa using h
  · constructor
    · intro h
      have hfalse : family n = constantCircuit n false :=
        selectFamily_invalid inputWidth recoverWidth directCircuit n (by
          simpa [inputWidth] using hvalid)
      rw [hfalse] at h
      simp at h
    · rintro ⟨w, hlen, _⟩
      exact False.elim (hvalid ⟨w, by simpa using hlen⟩)

/-- The explicit arithmetic table answers the actual rejecting circuit on
malformed odd lengths. -/
theorem table_invalid (q : LocalQuery) (hodd : queryLength q % 2 ≠ 0) :
    table.answers.answer q = constantLocalAnswer false q := by
  cases q
  case isConst n g v =>
    cases v <;>
      simp_all [queryLength, table, Table.answers, LocalCases.Answers.answer,
        constantLocalAnswer, Predicate.evalPair, Predicate.eval,
        AffineQueries.form, evenLength, zeroGate, validGate, blockGate,
        rootGate, residue, childResidue, anyResidue, E, L]
  all_goals simp_all [queryLength, table, Table.answers,
    LocalCases.Answers.answer, constantLocalAnswer, Predicate.evalPair,
    Predicate.eval, AffineQueries.form, evenLength, zeroGate, validGate,
    blockGate, rootGate, residue, childResidue, anyResidue, E, L]
  all_goals omega

/-- Every one of the seven local-query tags is answered correctly at every
input length. -/
theorem table_correct (q : LocalQuery) :
    table.answers.answer q = localAnswer family q := by
  change table.answers.answer q =
    localAnswer (selectFamily inputWidth recoverWidth directCircuit) q
  rw [localAnswer_selectFamily inputWidth recoverWidth directCircuit]
  split
  · rename_i h
    exact table_valid (recoverWidth (queryLength q)) q h.symm
  · rename_i h
    apply table_invalid
    unfold inputWidth recoverWidth at h
    omega

/-- One actual finite-control serialized machine answers the complete local
table of the all-length equality family. -/
noncomputable def fieldEqualityWitness :
    BoolLinearWitness LocalQuery.encode (localAnswer family) :=
  localMachine.congr table_correct

theorem family_uniform : IsBinaryDirectConnectionUniform family :=
  fieldEqualityWitness.computableInLinearQueryTime

/-- Adjacent equal-width field equality is binary direct-connection uniform
TC0, including total rejection of malformed odd lengths. -/
theorem language_inBinaryUniformTC0 :
    InBinaryDirectConnectionUniformTC0 language := by
  refine ⟨family, family_uniform, 6, 1, 9, by omega,
    family_wellFormed, family_depthAtMost, ?_, family_accepts⟩
  intro n
  simpa using family_gateCount_le n

end RV.Extensions.UniformTC0.Routes.Leaves.FieldEqualityUniform
