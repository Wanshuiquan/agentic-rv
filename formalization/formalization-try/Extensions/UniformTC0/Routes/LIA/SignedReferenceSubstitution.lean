module

public import Extensions.UniformTC0.Routes.LIA.SignedReferenceDescriptor
public import Extensions.UniformTC0.Routes.Formula.DescriptorDynamicSubstitution
public import Extensions.UniformTC0.Routes.Machines.NumericPredecessor
public import Extensions.UniformTC0.Routes.LIA.ExplicitSlotSemantics

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceSubstitution

open RV.Extensions Structured Machines
open Formula Formula.DescriptorQueryMachine Formula.RefEnvironmentMachine
open Formula.OccurrenceReferenceMachine
open SignedReferenceDescriptor SignedReferenceContext
open Arithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

abbrev OuterState := SignedReferenceDescriptor.State σ n

def rawIndex (pad modulus residue : Nat) (hm : 0 < modulus)
    (q : OuterState (σ := σ) (n := n)) : Nat :=
  (SignedReferenceDescriptor.descriptor order 0 0 pad modulus residue hm).inputIndex q

def magnitudeIndex (pad modulus residue : Nat) (hm : 0 < modulus)
    (q : OuterState (σ := σ) (n := n)) : Fin (Layout.capacity q.right.level) :=
  if h : rawIndex order pad modulus residue hm q - 1 < Layout.capacity q.right.level then
    ⟨rawIndex order pad modulus residue hm q - 1,h⟩
  else ⟨0,Layout.capacity_pos q.right.level⟩

/-- The signed source numbers its inputs by sign first and then magnitude bits. -/
def selectedBit (pad modulus residue : Nat) (hm : 0 < modulus)
    (q : OuterState (σ := σ) (n := n)) : RatWire (Layout.capacity q.right.level) :=
  if rawIndex order pad modulus residue hm q = 0 then .inl ()
  else .inr (.inl (magnitudeIndex order pad modulus residue hm q))

def selectedRoot (pad modulus residue : Nat) (hm : 0 < modulus)
    (q : OuterState (σ := σ) (n := n)) : ValueRefDescriptorQuery.State :=
  ValueRefDescriptorQuery.ofNode
    (ValueRefDescriptor.root order q.right.reference
      (selectedBit order pad modulus residue hm q))

noncomputable def selectedRootWitness (a b pad modulus residue : Nat) (hm : 0 < modulus) :
    WordLinearWitness
      (nodeEncoding (SignedReferenceDescriptor.descriptor (σ := σ) (n := n)
        order a b pad modulus residue hm).fields)
      ValueRefDescriptorQuery.encoding (selectedRoot order pad modulus residue hm) := by
  let D := SignedReferenceDescriptor.descriptor (σ := σ) (n := n)
    order a b pad modulus residue hm
  let C := SignedReferenceContext.descriptor (σ := σ) (n := n) order a b
  let R := DescriptorBinary.rightWitness
    (SignedCongruenceDispatch.descriptor pad modulus residue hm) C
  let J := D.inputMachine
  let Z := NumericAdapter.equal J (DescriptorBinary.literal _ 0)
  let P := NumericAdapter.pred J
  let Cap := R.comp (SignedReferenceContext.fieldWitness order 0)
  let In := NumericAdapter.less P Cap
  let Idx := WordLinearWitness.ite In P (DescriptorBinary.literal _ 0)
  let Part := WordLinearWitness.ite Z (DescriptorBinary.literal _ 0)
    (DescriptorBinary.literal _ 1)
  let f : Fin 8 → OuterState (σ := σ) (n := n) → Nat := ![
    fun q => 2^q.right.level,
    fun q => referenceFields order q.right.reference 0,
    fun q => referenceFields order q.right.reference 1,
    fun q => referenceFields order q.right.reference 2,
    fun q => referenceFields order q.right.reference 3,
    fun q => referenceFields order q.right.reference 4,
    fun q => ValueRefDescriptorQuery.bitPart (selectedBit order pad modulus residue hm q),
    fun q => ValueRefDescriptorQuery.bitIndex (selectedBit order pad modulus residue hm q)]
  have F : ∀ i, WordLinearWitness (nodeEncoding D.fields) Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (R.comp (SignedReferenceContext.fieldWitness order 0)).outputCongr
        Computability.encodeNat (f 0) (by intro q; rfl)
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact (R.comp (SignedReferenceContext.fieldWitness order 1)).outputCongr
          Computability.encodeNat (f 1) (by intro q; rfl)
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact (R.comp (SignedReferenceContext.fieldWitness order 2)).outputCongr
            Computability.encodeNat (f 2) (by intro q; rfl)
        · refine Fin.cases ?_ (fun i => ?_) i
          · exact (R.comp (SignedReferenceContext.fieldWitness order 3)).outputCongr
              Computability.encodeNat (f 3) (by intro q; rfl)
          · refine Fin.cases ?_ (fun i => ?_) i
            · exact (R.comp (SignedReferenceContext.fieldWitness order 4)).outputCongr
                Computability.encodeNat (f 4) (by intro q; rfl)
            · refine Fin.cases ?_ (fun i => ?_) i
              · exact (R.comp (SignedReferenceContext.fieldWitness order 5)).outputCongr
                  Computability.encodeNat (f 5) (by intro q; rfl)
              · refine Fin.cases ?_ (fun i => ?_) i
                · exact Part.outputCongr Computability.encodeNat (f 6) (by
                    intro q
                    have hi : D.inputIndex q = rawIndex order pad modulus residue hm q := rfl
                    rw [hi]
                    by_cases h : rawIndex order pad modulus residue hm q = 0 <;>
                      simp [f,selectedBit,h,ValueRefDescriptorQuery.bitPart])
                · refine Fin.cases ?_ (fun j => Fin.elim0 j) i
                  exact Idx.outputCongr Computability.encodeNat (f 7) (by
                    intro q
                    have hi : D.inputIndex q = rawIndex order pad modulus residue hm q := rfl
                    rw [hi]
                    by_cases h0 : rawIndex order pad modulus residue hm q = 0
                    · simp [f,selectedBit,magnitudeIndex,h0,SignedReferenceContext.fields,
                        ValueRefDescriptorQuery.bitIndex]
                    · by_cases h : rawIndex order pad modulus residue hm q - 1 <
                        Layout.capacity q.right.level
                      · have hp : rawIndex order pad modulus residue hm q - 1 < 2^q.right.level := by
                          simpa [Layout.capacity] using h
                        simp [f,selectedBit,magnitudeIndex,h0,h,hp,SignedReferenceContext.fields,
                          ValueRefDescriptorQuery.bitIndex]
                      · have hp : ¬ rawIndex order pad modulus residue hm q - 1 < 2^q.right.level := by
                          simpa [Layout.capacity] using h
                        simp [f,selectedBit,magnitudeIndex,h0,h,hp,SignedReferenceContext.fields,
                          ValueRefDescriptorQuery.bitIndex])
  let Q := (WordLinearWitness.record 8 f F).outputCongr ValueRefRootMachine.encoding
    (fun q => ValueRefRootMachine.ofRef order q.right.reference
      (selectedBit order pad modulus residue hm q)) (by
      intro q
      rw [ValueRefRootMachine.encoding,RefEnvironmentMachine.bitQuery_fields]
      apply congrArg RecordProjection.encodeRecord
      funext i
      fin_cases i <;> rfl)
  exact (Q.comp (ValueRefRootMachine.witness σ n)).outputCongr
    ValueRefDescriptorQuery.encoding (selectedRoot order pad modulus residue hm) (by
      intro q
      rw [Function.comp_apply,ValueRefRootMachine.root_ofRef]
      rfl)


/-- Cast the retained dependent reference to the fixed level of a contract.
Unrelated junk states use a harmless query reference. -/
def castReference (k : Nat) (r : SignedReferenceContext.Context (σ := σ) (n := n)) :
    ValueRef σ n (Layout.capacity k) :=
  if h : r.level = k then h ▸ r.reference else .inr ()

def referenceAt (k : Nat) (q : OuterState (σ := σ) (n := n)) :
    ValueRef σ n (Layout.capacity k) := castReference k q.right

def signedWire {k : Nat} : Fin (Layout.capacity k+1) → RatWire (Layout.capacity k) :=
  Fin.cases (.inl ()) (fun i => .inr (.inl i))

def feed (k pad modulus residue : Nat) (hm : 0 < modulus)
    (q : OuterState (σ := σ) (n := n))
    (i : Fin (Layout.capacity k+1)) : ThresholdCircuit (Layout.width σ n k) :=
  ValueRefDescriptor.realize order
    (ValueRefDescriptor.root order (referenceAt k q) (signedWire i))

/-- The outer source contract strengthened by the level equality carried by
its retained context. -/
def retainedContract (a b pad modulus residue : Nat) (hm : 0 < modulus) (k : Nat) :
    SourceContract (SignedReferenceDescriptor.descriptor (σ := σ) (n := n)
      order a b pad modulus residue hm) (Layout.capacity k+1) where
  Related C q :=
    (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).Related C q ∧
      q.right.level = k
  tag h := (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).tag h.1
  arity h := (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).arity h.1
  cutoff h := (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).cutoff h.1
  input h := (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).input h.1
  constant h := (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).constant h.1
  child := by
    intro C q h i
    refine ⟨(SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).child h.1 i,?_⟩
    have hs : q.stage.val = 1 := h.1.1
    have hs0 : q.stage.val ≠ 0 := by omega
    change (DescriptorBinary.child
      (SignedCongruenceDispatch.descriptor pad modulus residue hm)
      (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) q i.val).right.level = k
    simp [DescriptorBinary.child,hs,hs0,h.2]
  exponent_child h i :=
    (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm k).exponent_child h.1 i

@[simp] theorem retained_related_root {V : Type} (a b pad modulus residue : Nat)
    (hm : 0 < modulus) (s : Env σ n V) (x : V) :
    (retainedContract order a b pad modulus residue hm s.level).Related
      (SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue)
      (SignedReferenceDescriptor.rootState (σ := σ) (n := n)
        a b pad modulus residue s x) :=
  ⟨SignedReferenceDescriptor.strict_related_root order a b pad modulus residue hm s x,rfl⟩

private theorem referenceAt_eq {k : Nat} (q : OuterState (σ := σ) (n := n))
    (h : q.right.level = k) : referenceAt k q = h ▸ q.right.reference := by
  simp [referenceAt,castReference,h]

/-- Under an actual input relation, the numeric input index selects exactly
that sign/magnitude wire from the retained reference. -/
theorem feed_input (a b pad modulus residue : Nat) (hm : 0 < modulus) (k : Nat)
    {i : Fin (Layout.capacity k+1)} {q : OuterState (σ := σ) (n := n)}
    (h : (retainedContract order a b pad modulus residue hm k).Related (.input i) q) :
    (ValueRefDescriptorQuery.contract σ n k a b order).Related
      (feed order k pad modulus residue hm q i) (selectedRoot order pad modulus residue hm q) := by
  rcases h with ⟨hs,hk⟩
  subst k
  have hi := (SignedReferenceDescriptor.strictContract order a b pad modulus residue hm q.right.level).input hs
  refine ⟨ValueRefDescriptor.root order (referenceAt q.right.level q) (signedWire i),rfl,?_⟩
  unfold selectedRoot
  congr 2
  · simp [referenceAt,castReference]
  · have hraw : rawIndex order pad modulus residue hm q = i.val := hi
    cases i using Fin.cases with
    | zero => simp [selectedBit,hraw,signedWire]
    | succ j =>
      simp only [selectedBit,hraw,signedWire,Fin.cases_succ]
      have hn : ¬(j.succ : Fin (Layout.capacity q.right.level+1)).val = 0 := by simp
      rw [if_neg hn]
      simp only [magnitudeIndex]
      have hj : j.val + 1 - 1 < Layout.capacity q.right.level := j.isLt
      rw [dif_pos (by simpa [hraw] using hj)]
      apply congrArg (fun z => Sum.inr (Sum.inl z))
      apply Fin.ext
      simpa [hraw]

noncomputable def descriptor (a b pad modulus residue : Nat) (hm : 0 < modulus) :=
  DescriptorSubstitution.descriptor
    (SignedReferenceDescriptor.descriptor (σ := σ) (n := n) order a b pad modulus residue hm)
    (ValueRefDescriptorQuery.descriptor σ n a b)
    (selectedRoot order pad modulus residue hm)
    (selectedRootWitness (σ := σ) (n := n) order a b pad modulus residue hm)

noncomputable def contract (a b pad modulus residue : Nat) (hm : 0 < modulus) (k : Nat) :
    SourceContract (descriptor (σ := σ) (n := n) order a b pad modulus residue hm)
      (Layout.width σ n k) :=
  DescriptorDynamicSubstitution.contract
    (SignedReferenceDescriptor.descriptor (σ := σ) (n := n) order a b pad modulus residue hm)
    (ValueRefDescriptorQuery.descriptor σ n a b)
    (selectedRoot order pad modulus residue hm)
    (selectedRootWitness (σ := σ) (n := n) order a b pad modulus residue hm)
    (retainedContract order a b pad modulus residue hm k)
    (ValueRefDescriptorQuery.contract σ n k a b order)
    (feed order k pad modulus residue hm)
    (by
      intro C q h i
      funext j
      unfold feed
      congr 2
      have hs : q.stage.val = 1 := h.1.1
      have hs0 : q.stage.val ≠ 0 := by omega
      have hr :
          ((SignedReferenceDescriptor.descriptor (σ := σ) (n := n)
            order a b pad modulus residue hm).child q i.val).right = q.right := by
        change (DescriptorBinary.child
          (SignedCongruenceDispatch.descriptor pad modulus residue hm)
          (SignedReferenceContext.descriptor (σ := σ) (n := n) order a b) q i.val).right = q.right
        simp [DescriptorBinary.child,hs,hs0]
      change castReference k
          ((SignedReferenceDescriptor.descriptor (σ := σ) (n := n)
            order a b pad modulus residue hm).child q i.val).right = castReference k q.right
      exact congrArg (castReference k) hr)
    (feed_input order a b pad modulus residue hm k)

noncomputable def rootState {V : Type} (a b pad modulus residue : Nat)
    (hm : 0 < modulus) (s : Env σ n V) (x : V) :
    DescriptorBinary.State (OuterState (σ := σ) (n := n)) ValueRefDescriptorQuery.State :=
  let q := SignedReferenceDescriptor.rootState (σ := σ) (n := n)
    a b pad modulus residue s x
  ⟨q,selectedRoot order pad modulus residue hm q,0⟩

noncomputable def rootWitness {V : Type} {v : Nat} (vars : Fin v ≃ V) (x : V)
    (a b pad modulus residue : Nat) (hm : 0 < modulus) :
    WordLinearWitness (RefEnvironmentMachine.encoding (n := n) order vars)
      (nodeEncoding (descriptor (σ := σ) (n := n) order a b pad modulus residue hm).fields)
      (rootState (σ := σ) (n := n) order a b pad modulus residue hm · x) :=
  DescriptorSubstitution.rootWitness
    (SignedReferenceDescriptor.descriptor (σ := σ) (n := n) order a b pad modulus residue hm)
    (ValueRefDescriptorQuery.descriptor σ n a b)
    (selectedRoot order pad modulus residue hm)
    (selectedRootWitness (σ := σ) (n := n) order a b pad modulus residue hm)
    (SignedReferenceDescriptor.rootWitness (σ := σ) (n := n) order vars x
      a b pad modulus residue hm)



noncomputable def source {V : Type} (pad modulus residue : Nat) (hm : 0 < modulus)
    (s : Env σ n V) (x : V) : ThresholdCircuit (Layout.width σ n s.level) :=
  ThresholdCircuit.subst
    (feed order s.level pad modulus residue hm
      (SignedReferenceDescriptor.rootState (σ := σ) (n := n)
        0 0 pad modulus residue s x))
    (SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue)

@[simp] theorem related_root {V : Type} (a b pad modulus residue : Nat)
    (hm : 0 < modulus) (s : Env σ n V) (x : V) :
    (contract order a b pad modulus residue hm s.level).Related
      (source order pad modulus residue hm s x)
      (rootState (σ := σ) (n := n) order a b pad modulus residue hm s x) := by
  left
  refine ⟨rfl,?_⟩
  refine ⟨SignedCongruenceDispatch.source (Layout.capacity s.level) pad modulus residue,?_,rfl⟩
  exact retained_related_root order a b pad modulus residue hm s x

private theorem signedBits_refInt {k : Nat}
    (x : FixedInput σ n (Layout.capacity k)) (hx : RV.Extensions.UniformTC0.LIA.IntegerInput.IntegerValid x)
    (r : ValueRef σ n (Layout.capacity k)) :
    RV.Extensions.UniformTC0.LIA.signedMagnitudeValue
      (fun i => Structured.rationalBit (x.refRat r) (signedWire (k := k) i)) =
      ExplicitSlotSemantics.refInt x r := by
  have hmag0 := Structured.binaryValue_rationalBit_num (x.refRat r) (x.refRat_fits hx.1 r)
  have hmag : RV.Extensions.UniformTC0.LIA.binaryValue
      (fun i : Fin (Layout.capacity k) => Structured.rationalBit (x.refRat r) (.inr (.inl i))) =
      (x.refRat r).numerator.natAbs := by
    simpa [RV.Extensions.UniformTC0.LIA.binaryValue,
      RV.Extensions.Structured.Arithmetic.binaryValue] using hmag0
  unfold RV.Extensions.UniformTC0.LIA.signedMagnitudeValue
  change (if Structured.rationalBit (x.refRat r) (.inl ()) then
      -(RV.Extensions.UniformTC0.LIA.binaryValue
        (fun i : Fin (Layout.capacity k) => Structured.rationalBit (x.refRat r) (.inr (.inl i))) : Int)
    else (RV.Extensions.UniformTC0.LIA.binaryValue
        (fun i : Fin (Layout.capacity k) => Structured.rationalBit (x.refRat r) (.inr (.inl i))) : Int)) = _
  rw [hmag]
  have href : ExplicitSlotSemantics.refInt x r = (x.refRat r).numerator := by
    cases r with
    | inl c => rfl
    | inr u => rfl
  rw [href]
  by_cases hs : (x.refRat r).numerator < 0
  · simp [Structured.rationalBit,hs]
    rw [abs_of_neg hs]
    simp
  · have hz : 0 ≤ (x.refRat r).numerator := le_of_not_gt hs
    simp [Structured.rationalBit,hs,Int.natAbs_of_nonneg hz]

/-- Exact semantics of one selected runtime integer modulo a fixed modulus. -/
theorem source_correct {V : Type} (pad modulus residue : Nat)
    (hm : 0 < modulus) (hpad : modulus ≤ 2^pad)
    (s : Env σ n V) (xv : V)
    (x : FixedInput σ n (Layout.capacity s.level))
    (hx : RV.Extensions.UniformTC0.LIA.IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool)
    (hr : Layout.Represents order x bits) :
    (source order pad modulus residue hm s xv).eval bits = true ↔
      RV.Extensions.UniformTC0.LIA.SignedMagnitudeIntCongruence modulus residue
        (fun i => Structured.rationalBit (x.refRat (s.value xv)) (signedWire (k := s.level) i)) := by
  rw [source,ThresholdCircuit.eval_subst,
    SignedCongruenceDispatch.source_eval _ _ _ _ hm hpad]
  have heq : (fun i => (feed order s.level pad modulus residue hm
      (SignedReferenceDescriptor.rootState (σ := σ) (n := n)
        0 0 pad modulus residue s xv) i).eval bits) =
      (fun i => Structured.rationalBit (x.refRat (s.value xv))
        (signedWire (k := s.level) i)) := by
    funext i
    unfold feed
    rw [ValueRefDescriptor.eval_root]
    rw [hr]
    simp [referenceAt,castReference,SignedReferenceDescriptor.rootState,
      SignedReferenceContext.ofEnv]
  rw [heq]

/-- Divisibility form used by the affine residue-vector assembly. -/
theorem source_correct_refInt {V : Type} (pad modulus residue : Nat)
    (hm : 0 < modulus) (hpad : modulus ≤ 2^pad)
    (s : Env σ n V) (xv : V)
    (x : FixedInput σ n (Layout.capacity s.level))
    (hx : RV.Extensions.UniformTC0.LIA.IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool)
    (hr : Layout.Represents order x bits) :
    (source order pad modulus residue hm s xv).eval bits = true ↔
      ExplicitSlotSemantics.refInt x (s.value xv) % (modulus : Int) =
        (residue : Int) % (modulus : Int) := by
  rw [source_correct order pad modulus residue hm hpad s xv x hx bits hr]
  unfold RV.Extensions.UniformTC0.LIA.SignedMagnitudeIntCongruence
  rw [signedBits_refInt x hx]


end
end RV.Extensions.UniformTC0.Routes.LIA.SignedReferenceSubstitution
