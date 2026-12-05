module

public import Extensions.UniformTC0.Routes.Machines.PresburgerFinite
public import Mathlib.Data.Nat.ModEq

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.PowerWeightPredicates
open Machines.PresburgerPredicates

/-- Finite syntactic query test for a fixed eventually periodic weight table.
Only the third numeric query field varies; every clause is fixed at compile time. -/
def formula (modulus start period cutoff : Nat) (hp : 0 < period) : Predicate :=
  .disj
    (Predicate.anyFin start (fun j => Predicate.when (decide (cutoff < 2 ^ j.val % modulus))
      (.eq 0 0 1 (j.val : Int))))
    (.conj (.neg (.lt 0 0 1 (start : Int)))
      (Predicate.anyFin period (fun r =>
        Predicate.when (decide (cutoff < 2 ^ (start + r.val) % modulus))
          (.rem period 0 0 1 (start + r.val) hp))))

theorem formula_eval (modulus start period cutoff : Nat) (hp : 0 < period)
    (q : Nat × Nat × Nat) :
    (formula modulus start period cutoff hp).eval q = true ↔
      (∃ j : Fin start, cutoff < 2 ^ j.val % modulus ∧ q.2.2 = j.val) ∨
      (start ≤ q.2.2 ∧ ∃ r : Fin period,
        cutoff < 2 ^ (start + r.val) % modulus ∧
        q.2.2 % period = (start + r.val) % period) := by
  simp [formula, Predicate.eval, Machines.AffineQueries.form]

/-- A supplied numerical cycle proof is used only to verify this explicit
finite formula; the runtime program comes from Predicate.tripleWitness. -/
theorem formula_correct (modulus start period cutoff : Nat) (hp : 0 < period)
    (hperiod : ∀ j : Nat,
      2 ^ (start + j) % modulus = 2 ^ (start + j % period) % modulus)
    (q : Nat × Nat × Nat) :
    (formula modulus start period cutoff hp).eval q = true ↔
      cutoff < 2 ^ q.2.2 % modulus := by
  rw [formula_eval]
  constructor
  · rintro (⟨j, hj, heq⟩ | ⟨hle, r, hr, heq⟩)
    · simpa only [heq] using hj
    · have hi : start + (q.2.2 - start) = q.2.2 := by omega
      have hc : Nat.ModEq period (start + (q.2.2 - start)) (start + r.val) := by
        simpa only [Nat.ModEq, hi] using heq
      have ht : (q.2.2 - start) % period = r.val := by
        have h := Nat.ModEq.add_left_cancel' start hc
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using h
      have hv := hperiod (q.2.2 - start)
      rw [hi, ht] at hv
      simpa only [hv] using hr
  · intro h
    by_cases hlt : q.2.2 < start
    · exact Or.inl ⟨⟨q.2.2, hlt⟩, h, rfl⟩
    · have hi : start + (q.2.2 - start) = q.2.2 := by omega
      let r : Fin period := ⟨(q.2.2 - start) % period, Nat.mod_lt _ hp⟩
      refine Or.inr ⟨by omega, r, ?_, ?_⟩
      · have hv := hperiod (q.2.2 - start)
        rw [hi] at hv
        exact hv ▸ h
      · change q.2.2 % period = (start + (q.2.2 - start) % period) % period
        nth_rw 1 [← hi]
        simp only [Nat.add_mod, Nat.mod_mod]

end RV.Extensions.UniformTC0.Routes.Arithmetic.PowerWeightPredicates
