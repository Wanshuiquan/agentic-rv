module

public import Extensions.UniformTC0.Routes.Totalization.WidthFamily
public import Extensions.UniformTC0.NormalizedTargets

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Totalization
open Model

/-- Total language presented on an injectively indexed sequence of widths. -/
def widthLanguage (width : Nat → Nat)
    (P : (k : Nat) → (Fin (width k) → Bool) → Prop) (word : List Bool) : Prop :=
  ∃ k, ∃ input : Fin (width k) → Bool, List.ofFn input = word ∧ P k input

@[simp] theorem ofFn_cast {m n : Nat} (h : m = n) (input : Fin n → Bool) :
    List.ofFn (fun i => input (Fin.cast h i)) = List.ofFn input := by cases h; rfl

/-- Totalizing preserves precisely the supplied per-width language, with no
promise about malformed strings or off-width inputs left at the endpoint. -/
theorem selectFamily_correct (width recover : Nat → Nat)
    (hinv : Function.LeftInverse recover width)
    (circuits : (k : Nat) → IndexedCircuit (width k))
    (P : (k : Nat) → (Fin (width k) → Bool) → Prop)
    (hcorrect : ∀ k input, (circuits k).Accepts input ↔ P k input)
    (N : Nat) (input : Fin N → Bool) :
    (selectFamily width recover circuits N).Accepts input ↔
      widthLanguage width P (List.ofFn input) := by
  constructor
  · intro h
    obtain ⟨he,hEval⟩ := (selectFamily_accepts width recover circuits N input).mp h
    exact ⟨recover N, (fun i => input (Fin.cast he i)), ofFn_cast he input,
      (hcorrect _ _).mp hEval⟩
  · rintro ⟨k,source,he,hP⟩
    have hlen : width k = N := by simpa using congrArg List.length he
    subst N
    have hu : source = input := List.ofFn_injective he
    subst source
    rw [selectFamily_valid width recover hinv]
    exact (hcorrect k input).mpr hP

/-- Structural complexity transfers through explicit width selection. -/
theorem indexedTC0_of_widthFamily (width recover : Nat → Nat)
    (hinv : Function.LeftInverse recover width)
    (circuits : (k : Nat) → IndexedCircuit (width k))
    (P : (k : Nat) → (Fin (width k) → Bool) → Prop)
    (d e c : Nat) (hc : 0 < c)
    (hw : ∀ k, (circuits k).WellFormed)
    (hd : ∀ k, (circuits k).DepthAtMost d)
    (hs : ∀ k, (circuits k).gateCount ≤ c * (width k + 1) ^ e)
    (hcorrect : ∀ k input, (circuits k).Accepts input ↔ P k input) :
    InIndexedNonuniformTC0 (widthLanguage width P) := by
  exact ⟨selectFamily width recover circuits, d, e, c, hc,
    selectFamily_wellFormed width recover circuits hw,
    selectFamily_depth width recover circuits d hd,
    selectFamily_size width recover circuits c e hc hs,
    selectFamily_correct width recover hinv circuits P hcorrect⟩

/-- Uniform totalization requires a timed machine for the COMPLETE selected
local table. This hypothesis is deliberately explicit: width recognition alone
is insufficient, and this theorem does not manufacture a generator oracle. -/
theorem binaryUniformTC0_of_widthFamily (width recover : Nat → Nat)
    (hinv : Function.LeftInverse recover width)
    (circuits : (k : Nat) → IndexedCircuit (width k))
    (P : (k : Nat) → (Fin (width k) → Bool) → Prop)
    (d e c : Nat) (hc : 0 < c)
    (hw : ∀ k, (circuits k).WellFormed)
    (hd : ∀ k, (circuits k).DepthAtMost d)
    (hs : ∀ k, (circuits k).gateCount ≤ c * (width k + 1) ^ e)
    (hcorrect : ∀ k input, (circuits k).Accepts input ↔ P k input)
    (hlocal : ComputableInLinearQueryTime LocalQuery.encode (fun q =>
      if width (recover (queryLength q)) = queryLength q then
        answerAt (circuits (recover (queryLength q))) q
      else constantLocalAnswer false q)) :
    InBinaryDirectConnectionUniformTC0 (widthLanguage width P) := by
  have huniform : IsBinaryDirectConnectionUniform (selectFamily width recover circuits) := by
    unfold IsBinaryDirectConnectionUniform
    have heq : localAnswer (selectFamily width recover circuits) = (fun q =>
        if width (recover (queryLength q)) = queryLength q then
          answerAt (circuits (recover (queryLength q))) q
        else constantLocalAnswer false q) := funext (localAnswer_selectFamily width recover circuits)
    rw [heq]
    exact hlocal
  exact ⟨selectFamily width recover circuits, huniform, d, e, c, hc,
    selectFamily_wellFormed width recover circuits hw,
    selectFamily_depth width recover circuits d hd,
    selectFamily_size width recover circuits c e hc hs,
    selectFamily_correct width recover hinv circuits P hcorrect⟩

/-- The generic totalization language is exactly the original normalized NRA
language, including canonical padding and the unchanged real semantics. -/
theorem widthLanguage_normalizedNRA {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : MFOLTL σ (Fin n)) :
    widthLanguage (Layout.width σ n) (Layout.NormalizedAccepts order φ) =
      Layout.NormalizedNRALanguage order φ := by
  funext word
  apply propext
  constructor
  · rintro ⟨k,input,he,hpad,x,hx,hrep,hsat⟩
    exact ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
  · rintro ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
    exact ⟨k,input,he,hpad,x,hx,hrep,hsat⟩

theorem widthLanguage_normalizedFO {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : FOFormula σ (Fin n)) :
    widthLanguage (Layout.width σ n) (NRA.NormalizedFOAccepts order φ) =
      NRA.NormalizedFORealLanguage order φ := by
  funext word
  apply propext
  constructor
  · rintro ⟨k,input,he,hpad,x,hx,hrep,hsat⟩
    exact ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
  · rintro ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
    exact ⟨k,input,he,hpad,x,hx,hrep,hsat⟩

theorem widthLanguage_normalizedLIA {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (φ : LIA.EmbeddedFormula σ (Fin n)) :
    widthLanguage (Layout.width σ n) (LIA.NormalizedIntegerAccepts order φ) =
      LIA.NormalizedIntegerLanguage order φ := by
  funext word
  apply propext
  constructor
  · rintro ⟨k,input,he,hpad,x,hx,hrep,hsat⟩
    exact ⟨k,input,x,he,hpad,hx,hrep,hsat⟩
  · rintro ⟨k,input,x,he,hpad,hx,hrep,hsat⟩
    exact ⟨k,input,he,hpad,x,hx,hrep,hsat⟩

end RV.Extensions.UniformTC0.Routes.Totalization
