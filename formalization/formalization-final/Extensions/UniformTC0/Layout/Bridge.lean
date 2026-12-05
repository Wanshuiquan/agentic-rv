module

public import Extensions.UniformTC0.Layout.Basic
public import Extensions.UniformTC0.NRA.Image

@[expose] public section

namespace RV.Extensions.UniformTC0.Layout

open Structured

variable {σ : Vocabulary} {n k : Nat}

def zCapacity : Fin (capacity k) := ⟨0, capacity_pos k⟩
def zRelation : Fin (relationSlots σ) := ⟨0, relationSlots_pos σ⟩
def zArgument : Fin (argumentSlots σ) := ⟨0, argumentSlots_pos σ⟩
def zVariable : Fin (variableSlots n) := ⟨0, variableSlots_pos n⟩

/-- The fixed relation table is the only schema-specific lookup.  Its numeric
coordinate lies in a fixed power-of-two field. -/
def relationIndex (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (r : σ.Rel) :
    Fin (relationSlots σ) :=
  ⟨(order.symm r).val, (order.symm r).isLt.trans (Nat.lt_two_pow_self)⟩

theorem arity_le_total (r : σ.Rel) :
    σ.arity r ≤ ∑ s : σ.Rel, σ.arity s := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

def argumentIndex {r : σ.Rel} (i : Fin (σ.arity r)) : Fin (argumentSlots σ) :=
  ⟨i.val, by
    have hi : i.val < argumentExponent σ := by
      have := arity_le_total (σ := σ) r
      simp only [argumentExponent]
      omega
    exact hi.trans Nat.lt_two_pow_self⟩

def variableIndex (v : Fin n) : Fin (variableSlots n) :=
  ⟨v.val, v.isLt.trans Nat.lt_two_pow_self⟩

def baseAddress : Address σ n k :=
  ⟨⟨0, by omega⟩, zCapacity, zRelation, zCapacity, zArgument,
    ⟨0, by omega⟩, zCapacity, zVariable⟩

def ratAddress (base : Address σ n k) : RatWire (capacity k) → Address σ n k
  | .inl _ => { base with ratPart := ⟨0, by omega⟩, bit := zCapacity }
  | .inr (.inl i) => { base with ratPart := ⟨1, by omega⟩, bit := i }
  | .inr (.inr i) => { base with ratPart := ⟨2, by omega⟩, bit := i }

def cellAddress (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    RatCell σ n (capacity k) → RatWire (capacity k) → Address σ n k
  | .inl i, b => ratAddress
      { (baseAddress (σ := σ) (n := n) (k := k)) with
        tag := ⟨1, by omega⟩, time := i } b
  | .inr (.inl ⟨r, i, j, a⟩), b => ratAddress
      { (baseAddress (σ := σ) (n := n) (k := k)) with
        tag := ⟨3, by omega⟩, time := i, relation := relationIndex order r,
        row := j, argument := argumentIndex a } b
  | .inr (.inr v), b => ratAddress
      { (baseAddress (σ := σ) (n := n) (k := k)) with
        tag := ⟨5, by omega⟩, freeVar := variableIndex v } b

/-- Every old tagged wire has a concrete tuple coordinate. -/
def wireAddress (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Wire σ n (capacity k) → Address σ n k
  | .inl i =>
      { (baseAddress (σ := σ) (n := n) (k := k)) with
        tag := ⟨0, by omega⟩, time := i }
  | .inr (.inl (c, b)) => cellAddress order c b
  | .inr (.inr (.inl ⟨r, i, j⟩)) =>
      { (baseAddress (σ := σ) (n := n) (k := k)) with
        tag := ⟨2, by omega⟩, time := i, relation := relationIndex order r, row := j }
  | .inr (.inr (.inr i)) =>
      { (baseAddress (σ := σ) (n := n) (k := k)) with
        tag := ⟨4, by omega⟩, time := i }

/-- Project rectangular tuple bits to the old semantic wire interface.  This
projection performs only the explicit rank arithmetic above. -/
noncomputable def project (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    Fin (Fintype.card (Wire σ n (capacity k))) → Bool :=
  fun i => bits (rank (wireAddress order
    ((Fintype.equivFin (Wire σ n (capacity k))).symm i)))

/-- A tuple vector represents `x` exactly when all semantic fields project to
the pre-existing fixed-input wire vector.  Padding coordinates are irrelevant
to unrestricted-real semantics and may be separately required to be zero by a
syntax validator. -/
def Represents (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) (bits : Fin (width σ n k) → Bool) : Prop :=
  project order bits = x.wireBits

noncomputable def decode? (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) : Option (FixedInput σ n (capacity k)) := by
  classical
  exact if hc : ∀ c, NRA.CellCanonical (project order bits) c then
    if hq : NRA.UniqueQuery (project order bits) then
      some (NRA.decode (project order bits) hc hq)
    else none
  else none
/-- Semantic decoding is total as an option, and on any represented valid
input it recovers that exact input. -/
theorem decode_eq_of_represents (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) (bits : Fin (width σ n k) → Bool)
    (hx : x.Valid) (hrep : Represents order x bits) :
    decode? order bits = some x := by
  classical
  have hw := NRA.wellFormed_wireBits x hx
  unfold Represents at hrep
  simp only [decode?, hrep, dif_pos hw.cellCanonical, dif_pos hw.uniqueQuery,
    Option.some.injEq]
  exact NRA.decode_wireBits_eq x hx
theorem decode_valid_of_represents (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k)) (bits : Fin (width σ n k) → Bool)
    (hx : x.Valid) (hrep : Represents order x bits) :
    ∃ y, decode? order bits = some y ∧ y.Valid := by
  exact ⟨x, decode_eq_of_represents order x bits hx hrep, hx⟩

end RV.Extensions.UniformTC0.Layout
