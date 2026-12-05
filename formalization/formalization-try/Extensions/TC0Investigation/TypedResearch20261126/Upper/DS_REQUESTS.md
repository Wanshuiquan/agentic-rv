# DeepSeek Flash requests: exact typed rational bridge

These requests are self-contained proof-search tasks.  They target Lean 4.36
with Mathlib.  Do not use `sorry`, `admit`, new axioms, or altered definitions.

## Request 1: local pointwise shape to the actual `encodeNat` prefix

Assume the following existing definitions and theorems (namespace openings may
be adjusted):

```lean
def decodeBits : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.bit b (decodeBits bs)

def encodeNat (n : Nat) : List Bool :=
  List.replicate n.bits.length true ++ false :: n.bits

def bitAt {N : Nat} (x : Fin N → Bool) (i : Nat) : Bool :=
  if hi : i < N then x ⟨i, hi⟩ else false

def CanonicalPayload (bits : List Bool) : Prop :=
  bits = [] ∨ ∃ pre : List Bool, bits = pre ++ [true]

def CanonicalNatShape {N : Nat} (x : Fin N → Bool) (p k : Nat) : Prop :=
  p + (2 * k + 1) ≤ N ∧
    (∀ j : Fin k, bitAt x (p + j) = true) ∧
    bitAt x (p + k) = false ∧
    (k = 0 ∨ bitAt x (p + 2 * k) = true)

theorem bits_decodeBits_of_canonical {bits : List Bool}
    (h : CanonicalPayload bits) : (decodeBits bits).bits = bits

theorem canonicalPayload_bits (n : Nat) : CanonicalPayload n.bits
```

Prove a robust bridge, preferably the following exact theorem:

```lean
theorem canonicalNatShape_iff_exists_encodeNat_segment
    {N p k : Nat} (x : Fin N → Bool) :
    CanonicalNatShape x p k ↔
      ∃ n : Nat, n.bits.length = k ∧
        (List.ofFn x).drop p = encodeNat n ++
          (List.ofFn x).drop (p + 2 * k + 1)
```

If that exact statement is false because of a list-library detail, return the
nearest true statement that is strong enough to prove it immediately, plus a
counterexample/explanation for the original.  Useful local lemmas about
`List.ofFn`, `drop`, `take`, and `get` are welcome.  The proof must preserve the
out-of-bounds rejection in `CanonicalNatShape`.

## Request 2: the one-rational semantic bridge

Assume Request 1, plus:

```lean
structure BinaryRat where
  numerator : Int
  denominator : Nat
  positive : 0 < denominator

def signedMagnitude (sign : Bool) (magnitude : Nat) : Int :=
  if sign then -(magnitude : Int) else (magnitude : Int)

def BinaryRat.encode (q : BinaryRat) : List Bool :=
  [decide (q.numerator < 0)] ++ encodeNat q.numerator.natAbs ++
    encodeNat q.denominator

def CanonicalBinaryRatCandidate {N : Nat} (x : Fin N → Bool)
    (p q k l : Nat) : Prop :=
  0 < l ∧
    q = p + 2 * k + 2 * l + 3 ∧
    (k = 0 → bitAt x p = false) ∧
    CanonicalNatShape x (p + 1) k ∧
    CanonicalNatShape x (p + 2 * k + 2) l

def CanonicalBinaryRatEdge {N : Nat} (x : Fin N → Bool)
    (p q : Nat) : Prop :=
  ∃ k : Fin (N + 1), ∃ l : Fin (N + 1),
    CanonicalBinaryRatCandidate x p q k l

@[simp] theorem signedMagnitude_encode (n : Int) :
    signedMagnitude (decide (n < 0)) n.natAbs = n
```

Prove:

```lean
theorem canonicalBinaryRatEdge_iff
    {N p q : Nat} (x : Fin N → Bool) :
    CanonicalBinaryRatEdge x p q ↔
      ∃ r : BinaryRat,
        (List.ofFn x).drop p = r.encode ++ (List.ofFn x).drop q
```

Audit the statement carefully.  If an explicit hypothesis `p ≤ N`, `q ≤ N`,
or `q = p + r.encode.length` is required, state and prove the corrected exact
version.  Both directions must reject negative zero and denominator zero.  The
result must concern the unchanged `BinaryRat.encode` above.

