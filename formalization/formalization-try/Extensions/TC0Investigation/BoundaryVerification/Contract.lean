module

public import Extensions.TC0Investigation.DirectParsing.LocalEdgeCircuit

@[expose] public section

/-!
# Contract for natural-field stream boundaries

This file separates the exact semantics of iterated `encodeNat` boundaries
from the still-open circuit construction.  The circuit-family contract below
uses the original input bits and places its constants outside both the input
length and endpoint quantifiers.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification

open RV.Extensions
open RV.Extensions.TC0Investigation.DirectParsing

/-- Position `q` is reached from the beginning by consuming some number of
canonical `encodeNat` fields. -/
def NatStreamBoundary (bits : List Bool) (q : Nat) : Prop :=
  ∃ steps, NatFieldWalk bits steps 0 q

/-- The number of fields in a successful boundary witness is automatically
bounded by the original input length. -/
theorem natStreamBoundary_iff_boundedSteps {bits : List Bool} {q : Nat} :
    NatStreamBoundary bits q ↔
      ∃ steps, steps ≤ bits.length ∧ NatFieldWalk bits steps 0 q := by
  constructor
  · rintro ⟨steps, hwalk⟩
    exact ⟨steps, NatFieldWalk.steps_le_length hwalk, hwalk⟩
  · rintro ⟨steps, _, hwalk⟩
    exact ⟨steps, hwalk⟩

/-- A walk from an arbitrary in-bounds position is exactly a list of canonical
natural fields occurring as a prefix of the remaining input. -/
theorem natFieldWalk_iff_drop_flatMap
    {bits : List Bool} {steps p q : Nat} (hp : p ≤ bits.length) :
    NatFieldWalk bits steps p q ↔
      ∃ xs : List Nat, ∃ suffix : List Bool,
        xs.length = steps ∧
        bits.drop p = xs.flatMap encodeNat ++ suffix ∧
        q = p + (xs.flatMap encodeNat).length := by
  induction steps generalizing p q with
  | zero =>
      constructor
      · intro h
        have hq : q = p := by simpa [NatFieldWalk] using h
        exact ⟨[], bits.drop p, rfl, by simp, by simp [hq]⟩
      · rintro ⟨xs, suffix, hlen, _, hq⟩
        cases xs with
        | nil => simpa [NatFieldWalk] using hq
        | cons x xs => simp at hlen
  | succ steps ih =>
      constructor
      · rintro ⟨r, ⟨n, hn⟩, hrq⟩
        have hrle : r ≤ bits.length := NatFieldAt.end_le_length hn
        rcases hn with ⟨_, tail, hfield, hr⟩
        rcases (ih hrle).mp hrq with ⟨xs, suffix, hxslen, hrest, hq⟩
        have htail : tail = bits.drop r := by
          calc
            tail = (encodeNat n ++ tail).drop (encodeNat n).length := by simp
            _ = (bits.drop p).drop (encodeNat n).length := by rw [hfield]
            _ = bits.drop r := by simp [List.drop_drop, hr, Nat.add_comm]
        refine ⟨n :: xs, suffix, by simp [hxslen], ?_, ?_⟩
        · simp only [List.flatMap_cons, hfield]
          rw [htail, hrest, List.append_assoc]
        · simp only [List.flatMap_cons, List.length_append]
          rw [hq, hr]
          omega
      · rintro ⟨xs, suffix, hlen, hdrop, hq⟩
        cases xs with
        | nil => simp at hlen
        | cons n xs =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            simp only [List.flatMap_cons] at hdrop hq
            let r := p + (encodeNat n).length
            have hedge : NatFieldEdge bits p r := by
              refine ⟨n, hp, xs.flatMap encodeNat ++ suffix, ?_, rfl⟩
              simpa [List.append_assoc] using hdrop
            have hrle : r ≤ bits.length := NatFieldEdge.le_length hedge
            have hrestDrop :
                bits.drop r = xs.flatMap encodeNat ++ suffix := by
              calc
                bits.drop r = (bits.drop p).drop (encodeNat n).length := by
                  simp [r, List.drop_drop, Nat.add_comm]
                _ = (encodeNat n ++ xs.flatMap encodeNat ++ suffix).drop
                    (encodeNat n).length := by rw [hdrop]
                _ = xs.flatMap encodeNat ++ suffix := by simp [List.append_assoc]
            have hrestEnd : q = r + (xs.flatMap encodeNat).length := by
              dsimp [r]
              simp only [List.length_append] at hq
              omega
            have hwalk : NatFieldWalk bits steps r q :=
              (ih hrle).mpr ⟨xs, suffix, hlen, hrestDrop, hrestEnd⟩
            exact ⟨r, hedge, hwalk⟩

/-- Exact semantic characterization of a boundary in the unchanged original
bit stream: the consumed prefix is a concatenation of canonical `encodeNat`
records, and `q` is precisely its bit length. -/
theorem natStreamBoundary_iff_prefix {bits : List Bool} {q : Nat} :
    NatStreamBoundary bits q ↔
      ∃ xs : List Nat, ∃ suffix : List Bool,
        bits = xs.flatMap encodeNat ++ suffix ∧
        q = (xs.flatMap encodeNat).length := by
  rw [NatStreamBoundary]
  constructor
  · rintro ⟨steps, hwalk⟩
    rcases (natFieldWalk_iff_drop_flatMap (bits := bits) (steps := steps)
      (p := 0) (q := q) (by omega)).mp hwalk with
      ⟨xs, suffix, _, hbits, hq⟩
    exact ⟨xs, suffix, by simpa using hbits, by simpa using hq⟩
  · rintro ⟨xs, suffix, hbits, hq⟩
    refine ⟨xs.length, ?_⟩
    apply (natFieldWalk_iff_drop_flatMap (bits := bits) (steps := xs.length)
      (p := 0) (q := q) (by omega)).mpr
    exact ⟨xs, suffix, rfl, by simpa using hbits, by simpa using hq⟩

/-- The still-open circuit obligation for all candidate endpoints.  One
triple `d,k,c` works for every input length `N` and every `q ≤ N`; each circuit
reads only the `N` original input wires. -/
def BoundaryCircuitFamilyStatement : Prop :=
  ∃ d k c : Nat, 0 < c ∧
    ∀ (N q : Nat), q ≤ N → ∃ C : ThresholdCircuit N,
      C.depth ≤ d ∧
      C.size ≤ c * (N + 1) ^ k ∧
      ∀ x : Fin N → Bool,
        C.eval x = true ↔ NatStreamBoundary (List.ofFn x) q

/-- Full-stream membership is the special endpoint `q = N`, so the open
boundary-family statement would imply its nonuniform TC0 recognition. -/
theorem fullStream_inNonuniformTC0_of_boundaryFamily
    (h : BoundaryCircuitFamilyStatement) :
    InNonuniformTC0 (fun bits => NatStreamBoundary bits bits.length) := by
  rcases h with ⟨d, k, c, hc, hfamily⟩
  refine ⟨d, k, c, hc, ?_⟩
  intro N
  rcases hfamily N N (by rfl) with ⟨C, hdepth, hsize, hcorrect⟩
  refine ⟨C, hdepth, hsize, ?_⟩
  intro x
  simpa using hcorrect x

end RV.Extensions.TC0Investigation.BoundaryVerification
