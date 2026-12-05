module

public import Extensions.UniformTC0.Routes.Totalization.Base
public import Extensions.UniformTC0.Model.Timed.DyadicWidth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Totalization
open Model

/-- Select a real length-indexed DAG using an explicit candidate width index.
No choice of an existential width witness is used. -/
def selectFamily (width recover : Nat → Nat)
    (circuits : (k : Nat) → IndexedCircuit (width k)) (N : Nat) : IndexedCircuit N :=
  if h : width (recover N) = N then castInput h (circuits (recover N))
  else constantCircuit N false

@[simp] theorem selectFamily_valid (width recover : Nat → Nat)
    (hinv : Function.LeftInverse recover width)
    (circuits : (k : Nat) → IndexedCircuit (width k)) (k : Nat) :
    selectFamily width recover circuits (width k) = circuits k := by
  unfold selectFamily
  rw [hinv k]
  simp

theorem selectFamily_invalid (width recover : Nat → Nat)
    (circuits : (k : Nat) → IndexedCircuit (width k)) (N : Nat)
    (h : ¬ ∃ k, width k = N) :
    selectFamily width recover circuits N = constantCircuit N false := by
  have hn : width (recover N) ≠ N := fun he => h ⟨recover N, he⟩
  simp [selectFamily, hn]

theorem selectFamily_wellFormed (width recover : Nat → Nat)
    (circuits : (k : Nat) → IndexedCircuit (width k))
    (hw : ∀ k, (circuits k).WellFormed) (N : Nat) :
    (selectFamily width recover circuits N).WellFormed := by
  unfold selectFamily
  split <;> simp_all

theorem selectFamily_depth (width recover : Nat → Nat)
    (circuits : (k : Nat) → IndexedCircuit (width k)) (d : Nat)
    (hd : ∀ k, (circuits k).DepthAtMost d) (N : Nat) :
    (selectFamily width recover circuits N).DepthAtMost d := by
  unfold selectFamily
  split <;> simp_all

theorem selectFamily_size (width recover : Nat → Nat)
    (circuits : (k : Nat) → IndexedCircuit (width k)) (c e : Nat)
    (hc : 0 < c) (hs : ∀ k, (circuits k).gateCount ≤ c * (width k + 1) ^ e)
    (N : Nat) :
    (selectFamily width recover circuits N).gateCount ≤ c * (N + 1) ^ e := by
  unfold selectFamily
  split
  · rename_i h
    simpa [h] using hs (recover N)
  · change 1 ≤ c * (N + 1) ^ e
    have hp : 1 ≤ (N + 1) ^ e := Nat.one_le_pow e (N + 1) (by omega)
    nlinarith

/-- Acceptance at every length, including explicit rejection off the width
sequence. The input is transported only along a proved equality of lengths. -/
theorem selectFamily_accepts (width recover : Nat → Nat)
    (circuits : (k : Nat) → IndexedCircuit (width k))
    (N : Nat) (input : Fin N → Bool) :
    (selectFamily width recover circuits N).Accepts input ↔
      ∃ h : width (recover N) = N,
        (circuits (recover N)).Accepts (fun i => input (Fin.cast h i)) := by
  unfold selectFamily
  split <;> simp_all

/-- Direct-connection queries carry the ACTUAL input length. -/
def queryLength : LocalQuery → Nat
  | .gateExists N _ | .isOutput N _ | .isInput N _ _ | .isConst N _ _
  | .isNeg N _ | .isThreshold N _ _ | .edge N _ _ => N

/-- Local gate table of one circuit; the query's length field is supplied by
its caller, while input indices are checked against the circuit's input type. -/
def answerAt {N : Nat} (C : IndexedCircuit N) : LocalQuery → Bool
  | .gateExists _ gate => decide (gate < C.gateCount)
  | .isOutput _ gate => decide (∃ h : gate < C.gateCount, (⟨gate,h⟩ : Fin C.gateCount) = C.output)
  | .isInput _ gate input => decide (∃ hg : gate < C.gateCount, ∃ hi : input < N,
      C.kind ⟨gate,hg⟩ = .input ⟨input,hi⟩)
  | .isConst _ gate value => decide (∃ h : gate < C.gateCount, C.kind ⟨gate,h⟩ = .const value)
  | .isNeg _ gate => decide (∃ h : gate < C.gateCount, C.kind ⟨gate,h⟩ = .neg)
  | .isThreshold _ gate cutoff => decide (∃ h : gate < C.gateCount,
      C.kind ⟨gate,h⟩ = .threshold cutoff)
  | .edge _ parent child => decide (∃ hp : parent < C.gateCount, ∃ hc : child < C.gateCount,
      C.edge ⟨parent,hp⟩ ⟨child,hc⟩ = true)

theorem localAnswer_eq_answerAt (family : (N : Nat) → IndexedCircuit N) (q : LocalQuery) :
    localAnswer family q = answerAt (family (queryLength q)) q := by cases q <;> rfl

@[simp] theorem answerAt_castInput {m n : Nat} (h : m = n) (C : IndexedCircuit m)
    (q : LocalQuery) : answerAt (castInput h C) q = answerAt C q := by cases h; rfl

@[simp] theorem answerAt_constant (N : Nat) (value : Bool) (q : LocalQuery) :
    answerAt (constantCircuit N value) q = constantLocalAnswer value q := by
  cases q <;> simp [answerAt, constantLocalAnswer, constantCircuit, Fin.ext_iff]

/-- All seven cases of the selected family's local table reduce to one
explicit width test and the selected block's actual table. This is a semantic
identity; a timed implementation of the branch selection is still required. -/
theorem localAnswer_selectFamily (width recover : Nat → Nat)
    (circuits : (k : Nat) → IndexedCircuit (width k)) (q : LocalQuery) :
    localAnswer (selectFamily width recover circuits) q =
      if width (recover (queryLength q)) = queryLength q then
        answerAt (circuits (recover (queryLength q))) q
      else constantLocalAnswer false q := by
  rw [localAnswer_eq_answerAt]
  unfold selectFamily
  split <;> simp_all

/-- Explicit normalized-layout index recovery, independent of formula/data. -/
def normalizedLevel (σ : Vocabulary) (n N : Nat) : Nat :=
  (N.log2 - Model.Timed.widthOffset σ n) / 3

@[simp] theorem normalizedLevel_width (σ : Vocabulary) (n k : Nat) :
    normalizedLevel σ n (Layout.width σ n k) = k := by
  rw [Model.Timed.width_eq_pow]
  simp [normalizedLevel, Nat.log2_two_pow]

/-- Deciding whether the recovered width matches the input is exact. -/
theorem normalizedWidth_check (σ : Vocabulary) (n N : Nat) :
    Layout.width σ n (normalizedLevel σ n N) = N ↔ ∃ k, Layout.width σ n k = N := by
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨k,rfl⟩
    simp

end RV.Extensions.UniformTC0.Routes.Totalization
