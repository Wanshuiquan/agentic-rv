module

public import Extensions.UniformTC0.Routes.Totalization.Base
public import Extensions.UniformTC0.Routes.FiniteSums

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Totalization
open Model Model.IndexedCircuit

variable {n : Nat}

/-- Add isolated false gates after the original circuit, preserving all old
numeric addresses and its output. This lets unequal leaf DAGs share a block size. -/
abbrev pad (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m) : IndexedCircuit n where
  gateCount := m
  kind q := if h : q.val < C.gateCount then C.kind ⟨q.val,h⟩ else .const false
  edge p q := if hp : p.val < C.gateCount then
    if hq : q.val < C.gateCount then C.edge ⟨p.val,hp⟩ ⟨q.val,hq⟩ else false
    else false
  output := ⟨C.output.val, lt_of_lt_of_le C.output.isLt hm⟩
  edge_lt := by
    intro p q he
    split at he
    · split at he
      · exact C.edge_lt he
      · simp at he
    · simp at he

def padGate (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (q : Fin C.gateCount) : Fin m := ⟨q.val, lt_of_lt_of_le q.isLt hm⟩

theorem padGate_injective (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m) :
    Function.Injective (padGate C m hm) := by
  intro p q h
  apply Fin.ext
  exact congrArg (fun x : Fin m => x.val) h

@[simp] theorem pad_kind (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (q : Fin C.gateCount) : (pad C m hm).kind (padGate C m hm q) = C.kind q := by
  simp [pad,padGate]

@[simp] theorem pad_edge (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (p q : Fin C.gateCount) :
    (pad C m hm).edge (padGate C m hm p) (padGate C m hm q) = C.edge p q := by
  simp [pad,padGate]

theorem pad_edge_bounds (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (p q : Fin m) (he : (pad C m hm).edge p q = true) :
    p.val < C.gateCount ∧ q.val < C.gateCount := by
  simp only [pad] at he
  split at he
  · split at he
    · exact ⟨by assumption, by assumption⟩
    · simp at he
  · simp at he

theorem pad_trueFanIn (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (v : Fin m → Bool) (p : Fin C.gateCount) :
    (pad C m hm).trueFanIn v (padGate C m hm p) =
      C.trueFanIn (fun q => v (padGate C m hm q)) p := by
  unfold trueFanIn
  apply Routes.sum_embedding_support (padGate C m hm) (padGate_injective C m hm)
  · intro j
    rw [pad_edge]
  · intro i hout
    have hi : ¬i.val < C.gateCount := by
      intro hi
      exact hout ⟨i.val,hi⟩ rfl
    simp [pad,hi]

theorem pad_evaluation (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (input : Fin n → Bool) (q : Fin C.gateCount) :
    (pad C m hm).evaluation input (padGate C m hm q) = C.evaluation input q := by
  have hv : C.IsEvaluation input
      (fun p => (pad C m hm).evaluation input (padGate C m hm p)) := by
    intro p
    have h := (pad C m hm).evaluation_isEvaluation input (padGate C m hm p)
    unfold GateEquation at h ⊢
    rw [pad_kind, pad_trueFanIn] at h
    exact h
  exact congrFun (C.eq_of_isEvaluation hv (C.evaluation_isEvaluation input)) q

@[simp] theorem pad_accepts (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (input : Fin n → Bool) : (pad C m hm).Accepts input ↔ C.Accepts input := by
  rw [accepts_iff_evaluation_output, accepts_iff_evaluation_output]
  change (pad C m hm).evaluation input (padGate C m hm C.output) = true ↔ _
  rw [pad_evaluation]

theorem pad_wellFormed (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (hw : C.WellFormed) : (pad C m hm).WellFormed := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p index hk q
    by_cases hp : p.val < C.gateCount
    · have hk' : C.kind ⟨p.val,hp⟩ = .input index := by simpa [pad,hp] using hk
      by_cases hq : q.val < C.gateCount
      · simpa [pad,hp,hq] using hw.1 ⟨p.val,hp⟩ index hk' ⟨q.val,hq⟩
      · simp [pad,hp,hq]
    · simp [pad,hp] at hk
  · intro p value hk q
    by_cases hp : p.val < C.gateCount
    · have hk' : C.kind ⟨p.val,hp⟩ = .const value := by simpa [pad,hp] using hk
      by_cases hq : q.val < C.gateCount
      · simpa [pad,hp,hq] using hw.2.1 ⟨p.val,hp⟩ value hk' ⟨q.val,hq⟩
      · simp [pad,hp,hq]
    · simp [pad,hp]
  · intro p hk
    by_cases hp : p.val < C.gateCount
    · have hk' : C.kind ⟨p.val,hp⟩ = .neg := by simpa [pad,hp] using hk
      obtain ⟨q,he,hu⟩ := hw.2.2.1 ⟨p.val,hp⟩ hk'
      refine ⟨padGate C m hm q,?_,?_⟩
      · simpa [pad,padGate,hp] using he
      · intro r hr
        have hb := pad_edge_bounds C m hm p r hr
        have he' : C.edge ⟨p.val,hp⟩ ⟨r.val,hb.2⟩ = true := by
          simpa [pad,hp,hb.2] using hr
        have heq := hu ⟨r.val,hb.2⟩ he'
        apply Fin.ext
        have hval := congrArg (fun x : Fin C.gateCount => x.val) heq
        exact hval
    · simp [pad,hp] at hk
  · intro p cutoff hk
    by_cases hp : p.val < C.gateCount
    · have hk' : C.kind ⟨p.val,hp⟩ = .threshold cutoff := by simpa [pad,hp] using hk
      have hc := hw.2.2.2 ⟨p.val,hp⟩ cutoff hk'
      change cutoff ≤ m + 1
      omega
    · simp [pad,hp] at hk

theorem pad_path (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    {length : Nat} {p q : Fin (pad C m hm).gateCount} (path : (pad C m hm).EdgePath length p q)
    (hp : p.val < C.gateCount) (hq : q.val < C.gateCount) :
    C.EdgePath length ⟨p.val,hp⟩ ⟨q.val,hq⟩ := by
  induction path with
  | nil p => exact .nil _
  | @cons length parent middle child he path ih =>
    have hb := pad_edge_bounds C m hm parent middle he
    apply EdgePath.cons (middle := ⟨middle.val,hb.2⟩)
    · simpa [pad,hp,hb.2] using he
    · exact ih hb.2 hq

theorem path_val_le (C : IndexedCircuit n) {length : Nat}
    {p q : Fin C.gateCount} (h : C.EdgePath length p q) : q.val ≤ p.val := by
  induction h with
  | nil => omega
  | cons he _ ih => have := C.edge_lt he; omega

@[simp] theorem pad_depth (C : IndexedCircuit n) (m : Nat) (hm : C.gateCount ≤ m)
    (d : Nat) (hd : C.DepthAtMost d) : (pad C m hm).DepthAtMost d := by
  intro p q path
  have hp : p.val < C.gateCount := by
    cases path with
    | cons he tail => exact (pad_edge_bounds C m hm _ _ he).1
  have hq : q.val < C.gateCount := lt_of_le_of_lt (path_val_le _ path) hp
  exact hd _ _ (pad_path C m hm path hp hq)

end RV.Extensions.UniformTC0.Routes.Totalization
