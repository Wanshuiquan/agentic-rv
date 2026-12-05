module

public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.StreamReduction

@[expose] public section

/-!
# Parity constraints on natural-field witnesses

Every field of the unchanged `encodeNat` format has odd length.  Consequently,
the parity of a concatenation is the parity of its number of fields.  Applied
to the fixed-length formula stream, every successful natural-field witness has
even cardinality.  This is the exact count fact needed before attempting to
group natural fields into numerator/denominator pairs of the typed grammar.
-/

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Lower

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

theorem encodeNat_length_mod_two (n : Nat) :
    (encodeNat n).length % 2 = 1 := by
  simp [encodeNat]
  omega

theorem flatMap_encodeNat_length_mod_two (xs : List Nat) :
    (xs.flatMap encodeNat).length % 2 = xs.length % 2 := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [Nat.add_mod, encodeNat_length_mod_two, ih]
      omega

theorem formulaBits_witness_even {Atom : Type u}
    (valuation : Atom → Bool) (phi : BoolFormula Atom) (xs : List Nat)
    (hfields : BoolFormula.formulaBits valuation phi = xs.flatMap encodeNat) :
    xs.length % 2 = 0 := by
  have hlen := congrArg List.length hfields
  rw [BoolFormula.formulaBits_length] at hlen
  have hpar := flatMap_encodeNat_length_mod_two xs
  rw [← hlen] at hpar
  omega

theorem formulaBits_accepting_witness_even {Atom : Type u}
    (valuation : Atom → Bool) (phi : BoolFormula Atom)
    (htrue : BoolFormula.eval valuation phi = true) :
    ∃ xs : List Nat,
      BoolFormula.formulaBits valuation phi = xs.flatMap encodeNat ∧
        xs.length % 2 = 0 := by
  obtain ⟨xs, hxs⟩ :=
    (BoolFormula.formulaBits_fields_iff valuation phi).2 htrue
  exact ⟨xs, hxs, formulaBits_witness_even valuation phi xs hxs⟩

/-- An even list has a unique left-to-right grouping into consecutive pairs
up to the chosen pair list.  This is a structural count bridge only; it does
not claim that pair boundaries occur at fixed raw bit positions. -/
theorem exists_pairing_of_even_length_aux {alpha : Type u} :
    ∀ xs : List alpha, xs.length % 2 = 0 →
      ∃ pairs : List (alpha × alpha),
        pairs.flatMap (fun pair => [pair.1, pair.2]) = xs
  | [], _ => ⟨[], rfl⟩
  | [_], h => by simp at h
  | a :: b :: rest, h => by
      have hrest : rest.length % 2 = 0 := by
        simp only [List.length_cons] at h
        omega
      obtain ⟨pairs, hpairs⟩ := exists_pairing_of_even_length_aux rest hrest
      exact ⟨(a, b) :: pairs, by simp [List.flatMap_cons, hpairs]⟩

theorem exists_pairing_of_even_length {alpha : Type u} (xs : List alpha)
    (h : xs.length % 2 = 0) :
    ∃ pairs : List (alpha × alpha),
      pairs.flatMap (fun pair => [pair.1, pair.2]) = xs :=
  exists_pairing_of_even_length_aux xs h

end RV.Extensions.TC0Investigation.TypedResearch20261126.Lower
