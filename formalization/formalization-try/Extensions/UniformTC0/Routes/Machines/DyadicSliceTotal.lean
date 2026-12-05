module

public import Extensions.UniformTC0.Routes.Machines.DyadicSlice
public import Extensions.UniformTC0.Routes.Machines.TripleScannerLaws
public import Extensions.UniformTC0.Routes.Machines.LocalCasesWitness

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSlice
open TripleScanner

private theorem bad_scan (n x y : List Bool) :
    lowAutomaton.accept (result lowAutomaton Mode.bad n x y) = false := by
  rw [result_absorbing lowAutomaton Mode.bad (by intros; rfl)]
  rfl

private theorem after_nonempty_reject (b : Bool) (n x y : List Bool) :
    lowAutomaton.accept (result lowAutomaton Mode.after (b :: n) x y) = false := by
  rw [result.eq_def]
  simp only [List.cons_ne_nil, false_and, ↓reduceDIte, List.head?_cons, List.tail_cons]
  change lowAutomaton.accept (result lowAutomaton Mode.bad n x.tail y.tail) = false
  exact bad_scan _ _ _

/-- Acceptance enforces a genuine one-hot power-of-two first field; malformed
width values are rejected by the same machine, not by a promise. -/
theorem low_accepts_shape (n x y : List Bool)
    (h : lowAutomaton.accept (result lowAutomaton Mode.before n x y) = true) :
    ∃ k, n = List.replicate k false ++ [true] := by
  induction n generalizing x y with
  | nil =>
      by_cases he : x = [] ∧ y = []
      · rcases he with ⟨rfl, rfl⟩
        simp [result_empty, lowAutomaton] at h
      · rw [result.eq_def] at h
        simp only [List.nil_eq, true_and, he, ↓reduceDIte,
          List.head?_nil, List.tail_nil] at h
        change lowAutomaton.accept (result lowAutomaton Mode.bad [] x.tail y.tail) = true at h
        rw [bad_scan] at h
        contradiction
  | cons b n ih =>
      rw [result.eq_def] at h
      simp only [List.cons_ne_nil, false_and, ↓reduceDIte,
        List.head?_cons, List.tail_cons] at h
      cases b with
      | false =>
          change lowAutomaton.accept (result lowAutomaton
            (if bit x.head? = bit y.head? then Mode.before else Mode.bad)
            n x.tail y.tail) = true at h
          split at h
          · obtain ⟨k, hk⟩ := ih _ _ h
            refine ⟨k+1, ?_⟩
            simp [List.replicate_succ, hk]
          · rw [bad_scan] at h
            contradiction
      | true =>
          change lowAutomaton.accept (result lowAutomaton
            (if bit y.head? then Mode.bad else Mode.after) n x.tail y.tail) = true at h
          split at h
          · rw [bad_scan] at h
            contradiction
          · cases n with
            | nil => exact ⟨0, rfl⟩
            | cons a ns => rw [after_nonempty_reject] at h; contradiction

/-- Total numeric specification: the first field is a power of two and the
third field is the remainder of the second modulo that power. -/
theorem low_total_correct (n x y : Nat) :
    lowAutomaton.accept (result lowAutomaton lowAutomaton.initial
      (Computability.encodeNat n) (Computability.encodeNat x)
      (Computability.encodeNat y)) = true ↔
      ∃ k : Nat, n = 2 ^ k ∧ y = x % (2 ^ k) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := low_accepts_shape _ _ _ h
    have hn : n = 2 ^ k := by
      rw [← Model.Timed.encodeNat_pow_two] at hk
      simpa only [Computability.decode_encodeNat] using
        congrArg Computability.decodeNat hk
    refine ⟨k, hn, ?_⟩
    subst n
    exact (low_numeric_correct k x y).mp h
  · rintro ⟨k, rfl, hy⟩
    exact (low_numeric_correct k x y).mpr hy

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def lowTotalWitness : BoolLinearWitness NumericQueries.encoding
    (fun q => decide (∃ k : Nat, q.1 = 2 ^ k ∧ q.2.2 = q.2.1 % (2 ^ k))) := by
  classical
  apply lowWitness.congr
  intro q
  exact Bool.eq_iff_iff.mpr (by simpa using low_total_correct q.1 q.2.1 q.2.2)

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSlice
