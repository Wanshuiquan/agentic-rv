module

public import Extensions.UniformTC0.Budget

@[expose] public section

/-!
Generic totalization of a valid-input circuit family.  The validity circuit
is an explicit hypothesis here, to be discharged by a concrete construction.
These lemmas assert NONUNIFORM bounds only; they do not certify uniformity.
-/

namespace RV.Extensions.UniformTC0

open ThresholdCircuit

/-- Correctness on all raw vectors of a specified family of widths. -/
def WidthFamilyTC0 (width : Nat → Nat)
    (P : (N : Nat) → (Fin (width N) → Bool) → Prop) : Prop :=
  ∃ d k c : Nat, 0 < c ∧ ∀ N, ∃ C : ThresholdCircuit (width N),
    C.depth ≤ d ∧ C.size ≤ c * (width N + 1)^k ∧
      ∀ bits, C.eval bits = true ↔ P N bits

/-- The total language represented by typed objects, including all validity
conditions.  Strings outside the image are rejected. -/
def EncodedLanguage {width : Nat → Nat} {X : Nat → Type}
    (encode : (N : Nat) → X N → (Fin (width N) → Bool))
    (valid : (N : Nat) → X N → Prop)
    (accepts : (N : Nat) → X N → Prop) (bits : List Bool) : Prop :=
  ∃ N x, valid N x ∧ List.ofFn (encode N x) = bits ∧ accepts N x


/-- A compiler with a typed-input correctness promise. -/
def PromiseFamilyTC0 {width : Nat → Nat} {X : Nat → Type}
    (encode : (N : Nat) → X N → (Fin (width N) → Bool))
    (valid : (N : Nat) → X N → Prop)
    (accepts : (N : Nat) → X N → Prop) : Prop :=
  ∃ d k c : Nat, 0 < c ∧ ∀ N, ∃ C : ThresholdCircuit (width N),
    C.depth ≤ d ∧ C.size ≤ c * (width N + 1)^k ∧
      ∀ x, valid N x → (C.eval (encode N x) = true ↔ accepts N x)

/-- One AND gate removes the promise when an actual validity circuit is
available. The validator recognizes exactly the valid encoding image. -/
theorem totalize_widthFamily {width : Nat → Nat} {X : Nat → Type}
    (encode : (N : Nat) → X N → (Fin (width N) → Bool))
    (valid : (N : Nat) → X N → Prop)
    (accepts : (N : Nat) → X N → Prop)
    (hvalid : WidthFamilyTC0 width (fun N bits =>
      ∃ x, valid N x ∧ encode N x = bits))
    (heval : PromiseFamilyTC0 encode valid accepts) :
    WidthFamilyTC0 width (fun N bits =>
      ∃ x, valid N x ∧ encode N x = bits ∧ accepts N x) := by
  obtain ⟨dv,kv,cv,hcv,hV⟩ := hvalid
  obtain ⟨de,ke,ce,hce,hE⟩ := heval
  refine ⟨1 + max dv de, kv+ke, 1+cv+ce, by omega, ?_⟩
  intro N
  obtain ⟨V,hdv,hsv,hv⟩ := hV N
  obtain ⟨E,hde,hse,he⟩ := hE N
  refine ⟨and2 V E, ?_, ?_, ?_⟩
  · exact (depth_and2_le V E).trans
      (Nat.add_le_add_left (max_le_max hdv hde) 1)
  · rw [size_and2]
    exact combined_size_bound (width N) kv ke cv ce V.size E.size hsv hse
  · intro bits
    rw [eval_and2, hv]
    constructor
    · rintro ⟨⟨x,hx,hbits⟩,hEbits⟩
      refine ⟨x,hx,hbits,?_⟩
      apply (he x hx).mp
      simpa [hbits] using hEbits
    · rintro ⟨x,hx,hbits,haccept⟩
      refine ⟨⟨x,hx,hbits⟩,?_⟩
      simpa [hbits] using (he x hx).mpr haccept

/-- Lift a total circuit at each represented width to a total language on
ALL bit lengths.  Strictly increasing layouts supply the injection premise.
The choice of a capacity is nonuniform in this lemma. -/
theorem inNonuniformTC0_of_widthFamily
    {width : Nat → Nat} (hinj : Function.Injective width)
    {P : (N : Nat) → (Fin (width N) → Bool) → Prop}
    (hP : WidthFamilyTC0 width P) :
    InNonuniformTC0 (fun bits =>
      ∃ (N : Nat) (x : Fin (width N) → Bool), List.ofFn x = bits ∧ P N x) := by
  classical
  obtain ⟨d,k,c,hc,hfamily⟩ := hP
  refine ⟨d,k,c,hc,?_⟩
  intro L
  by_cases hwidth : ∃ N, width N = L
  · obtain ⟨N,hN⟩ := hwidth
    subst L
    obtain ⟨C,hd,hs,hcorrect⟩ := hfamily N
    refine ⟨C,hd,hs,?_⟩
    intro bits
    rw [hcorrect]
    constructor
    · intro h
      exact ⟨N,bits,rfl,h⟩
    · rintro ⟨M,x,hx,h⟩
      have hlen : width M = width N := by
        simpa using congrArg List.length hx
      have hMN := hinj hlen
      subst M
      have hxb : x = bits := List.ofFn_injective hx
      simpa [hxb] using h
  · refine ⟨.const false,?_,?_,?_⟩
    · simp [ThresholdCircuit.depth]
    · change 1 ≤ c * (L+1)^k
      exact le_trans (by simp) (Nat.mul_le_mul (show 1 ≤ c by omega)
        (Nat.one_le_pow' k L))
    · intro bits
      simp only [ThresholdCircuit.eval, Bool.false_eq_true, false_iff]
      rintro ⟨N,x,hx,_⟩
      apply hwidth
      exact ⟨N, by simpa using congrArg List.length hx⟩


/-- Total-language consequence of an image validator and a promise compiler.
This is a reusable conditional theorem, not the finished uniform target. -/
theorem totalize {width : Nat → Nat} {X : Nat → Type}
    (hinj : Function.Injective width)
    (encode : (N : Nat) → X N → (Fin (width N) → Bool))
    (valid : (N : Nat) → X N → Prop)
    (accepts : (N : Nat) → X N → Prop)
    (hvalid : WidthFamilyTC0 width (fun N bits =>
      ∃ x, valid N x ∧ encode N x = bits))
    (heval : PromiseFamilyTC0 encode valid accepts) :
    InNonuniformTC0 (EncodedLanguage encode valid accepts) := by
  have h := inNonuniformTC0_of_widthFamily hinj
    (totalize_widthFamily encode valid accepts hvalid heval)
  have heq : (fun bits => ∃ (N : Nat) (b : Fin (width N) → Bool),
      List.ofFn b = bits ∧ ∃ x, valid N x ∧ encode N x = b ∧ accepts N x) =
      EncodedLanguage encode valid accepts := by
    funext bits
    apply propext
    constructor
    · rintro ⟨N,b,hb,x,hx,hxb,ha⟩
      exact ⟨N,x,hx,by simpa [hxb] using hb,ha⟩
    · rintro ⟨N,x,hx,hbits,ha⟩
      exact ⟨N,encode N x,hbits,x,hx,rfl,ha⟩
  rw [heq] at h
  exact h

end RV.Extensions.UniformTC0
