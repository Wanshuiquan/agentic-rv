module

public import Extensions.Route2.Encoding

@[expose] public section

/-!
# Local facts for direct parsing

A checked natural-number field beginning at `p` has a unique value and a
unique end position.  These facts isolate the part of direct parsing that is
local to one self-delimiting field.  They do not claim that the transitive
closure obtained by repeatedly following field ends has constant-depth
circuits. DeepSeek Flash supplied the proof structure for
`NatFieldAt.deterministic`; it was checked and integrated locally.
-/

namespace RV.Extensions.TC0Investigation.DirectParsing

open RV.Extensions

/-- `bits` contains the canonical encoding of `n` at position `p`, ending at
`q`.  The suffix is retained in the definition so prefix-code injectivity can
be used directly. -/
def NatFieldAt (bits : List Bool) (p n q : Nat) : Prop :=
  p ≤ bits.length ∧ ∃ tail : List Bool,
    bits.drop p = encodeNat n ++ tail ∧ q = p + (encodeNat n).length

namespace NatFieldAt

/-- A visibly present canonical field is recognized at the length of any
preceding prefix. -/
theorem append (pre : List Bool) (n : Nat) (tail : List Bool) :
    NatFieldAt (pre ++ encodeNat n ++ tail) pre.length n
      (pre.length + (encodeNat n).length) := by
  refine ⟨by simp, tail, ?_, rfl⟩
  simp

/-- Canonical natural fields have a unique decoded value and end position.
The proof uses the already checked prefix-code injectivity theorem. -/
theorem deterministic
    {bits : List Bool} {p m n q r : Nat}
    (hm : NatFieldAt bits p m q) (hn : NatFieldAt bits p n r) :
    m = n ∧ q = r := by
  rcases hm with ⟨_, tm, hbm, hqm⟩
  rcases hn with ⟨_, tn, hbn, hrn⟩
  have hcmp : encodeNat m ++ tm = encodeNat n ++ tn := by
    calc
      encodeNat m ++ tm = bits.drop p := hbm.symm
      _ = encodeNat n ++ tn := hbn
  obtain ⟨hmn, _⟩ := encodeNat_append_injective hcmp
  constructor
  · exact hmn
  · calc
      q = p + (encodeNat m).length := hqm
      _ = p + (encodeNat n).length := by rw [hmn]
      _ = r := hrn.symm

/-- The end of a field that occurs in the input cannot exceed input length. -/
theorem end_le_length
    {bits : List Bool} {p n q : Nat} (h : NatFieldAt bits p n q) :
    q ≤ bits.length := by
  rcases h with ⟨hp, tail, hdrop, rfl⟩
  have hlen := congrArg List.length hdrop
  simp only [List.length_drop, List.length_append] at hlen
  omega

end NatFieldAt

/-- Forget the decoded value and retain the local successor edge between field
boundaries. -/
def NatFieldEdge (bits : List Bool) (p q : Nat) : Prop :=
  ∃ n, NatFieldAt bits p n q

namespace NatFieldEdge

/-- The graph of canonical local field successors is functional. -/
theorem rightUnique (bits : List Bool) :
    Relator.RightUnique (NatFieldEdge bits) := by
  intro p q r hq hr
  rcases hq with ⟨m, hm⟩
  rcases hr with ⟨n, hn⟩
  exact (NatFieldAt.deterministic hm hn).2

/-- Every local successor moves strictly to the right. -/
theorem lt {bits : List Bool} {p q : Nat} (h : NatFieldEdge bits p q) : p < q := by
  rcases h with ⟨n, hn⟩
  rcases hn with ⟨_, _, _, rfl⟩
  have := encodeNat_length_pos n
  omega

/-- Every local successor stays within the input. -/
theorem le_length {bits : List Bool} {p q : Nat} (h : NatFieldEdge bits p q) :
    q ≤ bits.length := by
  rcases h with ⟨n, hn⟩
  exact hn.end_le_length

end NatFieldEdge

/-- Exactly `steps` successive canonical natural fields. This definition makes
explicit the iteration that a full parser must perform across a variable-size
list of fields. -/
def NatFieldWalk (bits : List Bool) : Nat → Nat → Nat → Prop
  | 0, p, q => q = p
  | steps + 1, p, q => ∃ r, NatFieldEdge bits p r ∧ NatFieldWalk bits steps r q

namespace NatFieldWalk

/-- With a fixed number of steps, the functional local edge has a unique end. -/
theorem deterministic {bits : List Bool} {steps p q r : Nat}
    (hq : NatFieldWalk bits steps p q) (hr : NatFieldWalk bits steps p r) :
    q = r := by
  induction steps generalizing p q r with
  | zero => simpa [NatFieldWalk] using hq.trans hr.symm
  | succ steps ih =>
      rcases hq with ⟨q₁, hpq, hqq⟩
      rcases hr with ⟨r₁, hpr, hrr⟩
      have hmid : q₁ = r₁ := NatFieldEdge.rightUnique bits hpq hpr
      subst r₁
      exact ih hqq hrr

/-- Each step consumes at least one input bit. -/
theorem steps_le_distance {bits : List Bool} {steps p q : Nat}
    (h : NatFieldWalk bits steps p q) : p + steps ≤ q := by
  induction steps generalizing p q with
  | zero =>
      simp [NatFieldWalk] at h
      omega
  | succ steps ih =>
      rcases h with ⟨r, hpr, hrq⟩
      have hlt := NatFieldEdge.lt hpr
      have hrest := ih hrq
      omega

/-- A walk beginning in bounds remains in bounds. -/
theorem end_le_length {bits : List Bool} {steps p q : Nat}
    (hp : p ≤ bits.length) (h : NatFieldWalk bits steps p q) :
    q ≤ bits.length := by
  induction steps generalizing p q with
  | zero =>
      simp [NatFieldWalk] at h
      subst q
      exact hp
  | succ steps ih =>
      rcases h with ⟨r, hpr, hrq⟩
      exact ih (NatFieldEdge.le_length hpr) hrq

/-- Consequently, no successful walk from the beginning uses more steps than
there are input bits. This is a size bound, not a constant-depth construction
of the iterated endpoint. -/
theorem steps_le_length {bits : List Bool} {steps q : Nat}
    (h : NatFieldWalk bits steps 0 q) : steps ≤ bits.length := by
  have hsteps := steps_le_distance h
  have hend := end_le_length (bits := bits) (by omega) h
  omega

end NatFieldWalk

end RV.Extensions.TC0Investigation.DirectParsing
