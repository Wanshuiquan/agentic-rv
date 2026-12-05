module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.CompiledRuntime

@[expose] public section

namespace CRV

open RV

def rationalTrace {σ : Vocabulary} (τ : IndexedTrace σ) : Prop :=
  ∀ (i : Fin τ.len) (r : σ.Rel) (a : Fin (σ.arity r) → ℝ),
    a ∈ τ.snapshot i r → ∀ k, ∃ q : ℚ, (q : ℝ) = a k

noncomputable def rationalCoord {σ : Vocabulary} (τ : IndexedTrace σ)
    (h : rationalTrace τ) (i : Fin τ.len) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) (ha : a ∈ τ.snapshot i r)
    (k : Fin (σ.arity r)) : ℚ :=
  Classical.choose (h i r a ha k)

theorem rationalCoord_spec {σ : Vocabulary} (τ : IndexedTrace σ)
    (h : rationalTrace τ) (i : Fin τ.len) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℝ) (ha : a ∈ τ.snapshot i r)
    (k : Fin (σ.arity r)) :
    ((rationalCoord τ h i r a ha k : ℚ) : ℝ) = a k :=
  Classical.choose_spec (h i r a ha k)

private theorem indexedTrace_ext {σ : Vocabulary} (a b : IndexedTrace σ)
    (hlen : a.len = b.len) (hbase : a.baseIdx = b.baseIdx)
    (hts : HEq a.ts b.ts) (hs : HEq a.snapshot b.snapshot) : a = b := by
  cases a
  cases b
  simp_all

noncomputable def RationalIndexedTrace.ofIndexedTrace
    {σ : Vocabulary} (τ : IndexedTrace σ) (h : rationalTrace τ) :
    RationalIndexedTrace σ where
  len := τ.len
  nonempty := τ.nonempty
  baseIdx := τ.baseIdx
  ts := τ.ts
  mono := τ.mono
  snapshot := fun i r =>
    τ.snapshot i r |>.attach.toList.map (fun x k => rationalCoord τ h i r x.1 x.2 k)
  relations := Finset.univ.toList
  relations_complete := by simp

theorem toIndexedTrace_ofIndexedTrace {σ : Vocabulary} (τ : IndexedTrace σ)
    (h : rationalTrace τ) :
    (RationalIndexedTrace.ofIndexedTrace τ h).toIndexedTrace = τ := by
  classical
  apply indexedTrace_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq
    simp only [RationalIndexedTrace.toIndexedTrace,
      RationalIndexedTrace.ofIndexedTrace]
    funext i r
    apply Finset.ext
    intro a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_toList,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨⟨b, hb⟩, rfl⟩, heq⟩
      have hba : b = a := by
        funext k
        exact (rationalCoord_spec τ h i r b hb k).symm.trans (congrFun heq k)
      exact hba ▸ hb
    · intro ha
      refine ⟨_, ⟨⟨a, ha⟩, rfl⟩, ?_⟩
      exact funext (rationalCoord_spec τ h i r a ha)

end CRV
