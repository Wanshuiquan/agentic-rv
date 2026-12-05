module

public import Extensions.TC0Investigation.Validity
public import Extensions.Route2.Encoding
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.BinaryRatParser

@[expose] public section

/-!
# A one-timestamp unary-relation slice of the exact input grammar

The hardness construction can place its computed rational stream in relation
rows rather than timestamps.  This removes the timestamp-injectivity obstacle:
the sole timestamp is fixed at zero, while row values may repeat freely.
-/

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Lower

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

abbrev unarySchema : Vocabulary where
  Rel := Fin 1
  finite := inferInstance
  arity := fun _ => 1

theorem unarySchema_card : Fintype.card unarySchema.Rel = 1 := by
  rfl

def unaryOrder : Fin (Fintype.card unarySchema.Rel) ≃ unarySchema.Rel :=
  Equiv.refl _

def zeroRat : BinaryRat := ⟨0, 1, by decide⟩

def unaryRowsInput (rows : List BinaryRat) : RationalInput unarySchema 0 where
  length := 1
  nonempty := by decide
  time := fun _ => zeroRat
  time_injective := fun _ _ _ => Subsingleton.elim _ _
  snapshot := fun _ _ => rows.map (fun q _ => q)
  query := ⟨0, by decide⟩
  valuation := fun i => Fin.elim0 i

theorem unaryRowsInput_snapshot (rows : List BinaryRat) :
    (unaryRowsInput rows).snapshot (unaryRowsInput rows).query (0 : Fin 1) =
      rows.map (fun q _ => q) := rfl

theorem ofFn_fin_one {alpha : Type} (f : Fin 1 -> alpha) :
    List.ofFn f = [f 0] := by
  rw [List.ofFn_succ]
  simp

theorem unaryRowsInput_encode (rows : List BinaryRat) :
    (unaryRowsInput rows).encode unaryOrder =
      encodeNat 1 ++ zeroRat.encode ++ encodeNat rows.length ++
        (rows.map BinaryRat.encode).flatten ++ encodeNat 0 := by
  unfold RationalInput.encode
  dsimp [unaryRowsInput, unaryOrder, unarySchema]
  simp [Function.comp_def]

theorem unaryRows_bits_valid (rows : List BinaryRat) :
    ValidInputLanguage 0 unaryOrder
      (encodeNat 1 ++ zeroRat.encode ++ encodeNat rows.length ++
        (rows.map BinaryRat.encode).flatten ++ encodeNat 0) := by
  refine ⟨unaryRowsInput rows, ?_⟩
  exact unaryRowsInput_encode rows

/-- Exact row-payload shape used by the typed compiler. -/
def UnaryPayloadShape (rowCount : Nat) (payload : List Bool) : Prop :=
  ∃ rows : List BinaryRat, rows.length = rowCount ∧
    payload = (rows.map BinaryRat.encode).flatten

theorem unaryPayloadShape_valid {rowCount : Nat} {payload : List Bool}
    (h : UnaryPayloadShape rowCount payload) :
    ValidInputLanguage 0 unaryOrder
      (encodeNat 1 ++ zeroRat.encode ++ encodeNat rowCount ++
        payload ++ encodeNat 0) := by
  obtain ⟨rows, hcount, hpayload⟩ := h
  subst rowCount
  subst payload
  exact unaryRows_bits_valid rows

theorem valid_unaryPayloadShape {rowCount : Nat} {payload : List Bool}
    (h : ValidInputLanguage 0 unaryOrder
      (encodeNat 1 ++ zeroRat.encode ++ encodeNat rowCount ++
        payload ++ encodeNat 0)) :
    UnaryPayloadShape rowCount payload := by
  rcases h with ⟨⟨length, nonempty, time, timeInjective, snapshot, query,
    valuation⟩, hx⟩
  unfold RationalInput.encode at hx
  simp only [List.append_assoc] at hx
  obtain ⟨hlen, hx⟩ := encodeNat_append_injective hx
  subst length
  dsimp [unaryOrder, unarySchema] at hx
  simp at hx
  obtain ⟨htime, hx⟩ := binaryRat_encode_append_injective hx
  obtain ⟨hcount, hx⟩ := encodeNat_append_injective hx
  let tuples := snapshot 0 ((Equiv.refl (Fin (Fintype.card (Fin 1)))) 0)
  let rows : List BinaryRat := tuples.map (fun a => a 0)
  refine ⟨rows, ?_, ?_⟩
  · dsimp only [rows]
    rw [List.length_map]
    exact hcount
  · have hpayload :
        (List.map (fun a => (a 0).encode) tuples).flatten = payload := by
      exact List.append_left_injective (encodeNat 0) hx
    dsimp [rows]
    simpa [Function.comp_def] using hpayload.symm

end RV.Extensions.TC0Investigation.TypedResearch20261126.Lower
