module

public import Extensions.TC0Investigation.TypedResearch20261126.Lower.UnaryWrapper
public import Extensions.TC0Investigation.TypedResearch20261126.Gates.Projection
public import Extensions.TC0Investigation.TypedResearch20261126.Shared.RunBridge
public import Extensions.TC0Investigation.TypedResearch20261126.Shared.ScannerCodec

@[expose] public section

/-!
# Exact original-input wrapper for the typed formula stream

This module fixes every outer grammar choice.  There is one timestamp, one
unary relation, no free valuation, and `2 * size + 1` relation rows.  The only
valuation-dependent bits are inside the compiled row payload.
-/

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Lower

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
open RV.Extensions.TC0Investigation.TypedResearch20261126.Gates

variable {Atom : Type u}

def formulaRowCount (phi : BoolFormula Atom) : Nat := 2 * phi.size + 1

def formulaInit : List Bool :=
  (false :: List.replicate 8 true) ++ [false]

def formulaTail : List Bool :=
  List.replicate 40 true ++ [true, false, true]

/-- Start in an eight-bit numerator payload, run the normalized compiler at
width 32, then use the fixed true/false discriminator tail. -/
def formulaPayload (valuation : Atom → Bool) (phi : BoolFormula Atom) :
    List Bool :=
  formulaInit ++ weightBits (Gates.compile valuation phi 32) ++ formulaTail

/-- A concrete bit string in the unchanged `RationalInput.encode` format. -/
def formulaInputBits (valuation : Atom → Bool) (phi : BoolFormula Atom) :
    List Bool :=
  encodeNat 1 ++ zeroRat.encode ++ encodeNat (formulaRowCount phi) ++
    formulaPayload valuation phi ++ encodeNat 0

/-- The outer original-input problem is now exactly the inner typed-payload
shape problem; no promise, timestamp side condition, or count convention is
left implicit. -/
theorem formulaInputBits_valid_iff_shape
    (valuation : Atom → Bool) (phi : BoolFormula Atom) :
    ValidInputLanguage 0 unaryOrder (formulaInputBits valuation phi) ↔
      UnaryPayloadShape (formulaRowCount phi) (formulaPayload valuation phi) := by
  constructor
  · intro h
    exact valid_unaryPayloadShape (by simpa [formulaInputBits] using h)
  · intro h
    exact unaryPayloadShape_valid (by
      simpa [formulaInputBits] using h)

theorem scan_formulaPayload (valuation : Atom → Bool)
    (phi : BoolFormula Atom) :
    Shared.scan (formulaPayload valuation phi) (some (.sign, 0)) =
      if phi.eval valuation then
        some (.sign, formulaRowCount phi)
      else some (.payload true 32, 2 * phi.size) := by
  rw [formulaPayload, Shared.scan_append, Shared.scan_append]
  rw [formulaInit, Shared.scan_initialize]
  have hstart :
      Shared.toScan (false, 17, 0) = some (.payload false 8, 0) := by
    simpa using Shared.toScan_payload false 8 0
  rw [← hstart]
  rw [Shared.scan_weightBits (Gates.compile valuation phi 32) (false, 17, 0)
    (by norm_num) (by norm_num)
    (Gates.typedSafeFold_compile valuation phi 32 17 (by norm_num)
      (by norm_num) (by norm_num) 0)]
  rw [Gates.typedFold_compile valuation phi 32 17 (by norm_num)
    (by norm_num) 0]
  cases hvalue : phi.eval valuation
  · simp only [Bool.false_eq_true, ite_false]
    have hfalse : Shared.toScan (false, 17, 2 * phi.size) =
        some (.payload false 8, 2 * phi.size) := by
      simpa using Shared.toScan_payload false 8 (2 * phi.size)
    simp only [Int.add_zero, Nat.zero_add]
    rw [hfalse]
    simpa [formulaTail] using
      Shared.scan_finaltail_numPayload8 (2 * phi.size)
  · simp only [ite_true]
    have htrue : Shared.toScan (false, 81, 2 * phi.size) =
        some (.payload false 40, 2 * phi.size) := by
      simpa using Shared.toScan_payload false 40 (2 * phi.size)
    rw [show (17 : Int) + 2 * 32 = 81 by norm_num]
    simp only [Nat.zero_add]
    rw [htrue, formulaRowCount]
    simpa [formulaTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Shared.scan_finaltail_numPayload40 (2 * phi.size)

/-- The compiled payload is a list of exactly the declared number of original
typed rational rows precisely when the Boolean formula evaluates to true. -/
theorem formulaPayloadShape_iff (valuation : Atom → Bool)
    (phi : BoolFormula Atom) :
    UnaryPayloadShape (formulaRowCount phi) (formulaPayload valuation phi) ↔
      phi.eval valuation = true := by
  change
    (∃ rows : List BinaryRat,
      rows.length = formulaRowCount phi ∧
      formulaPayload valuation phi = rows.flatMap BinaryRat.encode) ↔ _
  rw [← Shared.scan_iff_exists_rows]
  rw [scan_formulaPayload]
  cases phi.eval valuation <;>
    simp [formulaRowCount]

/-- Exact endpoint in the unchanged original rational-input language. -/
theorem formulaInputBits_valid_iff (valuation : Atom → Bool)
    (phi : BoolFormula Atom) :
    ValidInputLanguage 0 unaryOrder (formulaInputBits valuation phi) ↔
      phi.eval valuation = true := by
  rw [formulaInputBits_valid_iff_shape, formulaPayloadShape_iff]

/-- The full original-input word as a fixed list of constants and one-atom
selectors. Count prefixes, timestamp, sign, initialization, discriminator,
and query are all constants. -/
def formulaInputProjection (phi : BoolFormula Atom) : List (SymbolicBit Atom) :=
  (encodeNat 1 ++ zeroRat.encode ++ encodeNat (formulaRowCount phi) ++
      formulaInit).map
        SymbolicBit.constBool ++
    Gates.bitProjection phi 32 ++
    (formulaTail ++ encodeNat 0).map
      SymbolicBit.constBool

theorem eval_formulaInputProjection (valuation : Atom → Bool)
    (phi : BoolFormula Atom) :
    (formulaInputProjection phi).map (SymbolicBit.eval valuation) =
      formulaInputBits valuation phi := by
  simp only [formulaInputProjection, List.map_append, map_eval_const]
  rw [Gates.eval_bitProjection valuation phi 32 (by norm_num) (by norm_num)]
  simp [formulaInputBits, formulaPayload, formulaInit, formulaTail, List.append_assoc]

end RV.Extensions.TC0Investigation.TypedResearch20261126.Lower
