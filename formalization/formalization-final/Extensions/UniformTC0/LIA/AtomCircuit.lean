module

public import Extensions.UniformTC0.LIA.FixedInputTarget
public import Extensions.UniformTC0.LIA.AffineCongruenceCircuit
public import Extensions.UniformTC0.LIA.AffineIndexing
public import Extensions.Structured.ArithmeticAtoms
public import Extensions.Structured.AtomBudgets
public import Extensions.Structured.NumericWires

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions RV.Extensions.Structured RV.Extensions.ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

@[simp] theorem Affine.toReal_rename {V W : Type} (f : V → W)
    (p : Affine V) :
    (p.rename f).toReal = RV.Poly.rename f p.toReal := by
  induction p <;> simp_all [Affine.rename, Affine.toReal, RV.Poly.rename]

/-- The physical fixed-layout cell holding a free integer valuation. -/
def valuationRef (v : Fin n) : Structured.ValueRef σ n N :=
  .inl (.inr (.inr v))


/-- The integer stored literally in a physical numeric cell. -/
def cellInt (x : Structured.FixedInput σ n N)
    (c : Structured.RatCell σ n N) : Int :=
  (x.cell c).numerator

theorem refValue_cell_of_integerValid
    (x : Structured.FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (c : Structured.RatCell σ n N) :
    x.refValue (.inl c) = (cellInt x c : Real) := by
  have hden : (x.cell c).denominator = 1 := by
    rcases c with i | (p | v)
    · exact h.2.1 i
    · obtain ⟨r, i, j, k⟩ := p
      exact h.2.2.1 i r j k
    · exact h.2.2.2 v
  simp [cellInt, Structured.FixedInput.refValue,
    Structured.FixedInput.refRat, BinaryRat.value, hden]

/-- Compile an equality or order atom through its exact real comparison image.
The congruence case is deliberately handled by `AffineCongruenceCircuit`. -/
def comparisonCircuit (a : Atom (Fin n)) :
    ThresholdCircuit (Fintype.card (Structured.Wire σ n N)) :=
  match h : a.toReal? with
  | some b => Structured.compileAtom b valuationRef
  | none => .const false

theorem refValue_valuationRef_of_integerValid
    (x : Structured.FixedInput σ n N) (h : IntegerInput.IntegerValid x)
    (v : Fin n) :
    x.refValue (valuationRef v) = (IntegerInput.intValuation x v : Real) := by
  have hden := h.2.2.2 v
  simp [valuationRef, Structured.FixedInput.refValue,
    Structured.FixedInput.refRat, Structured.FixedInput.cell,
    IntegerInput.intValuation, BinaryRat.value, hden]

/-- Compile a comparison whose variables point to arbitrary physical numeric
cells.  This is the form used after finite active-domain expansion. -/
def comparisonCellCircuit {m : Nat} (a : Atom (Fin m))
    (ρ : Fin m → Structured.RatCell σ n N) :
    ThresholdCircuit (Fintype.card (Structured.Wire σ n N)) :=
  match h : a.toReal? with
  | some b => Structured.compileAtom b (fun v => .inl (ρ v))
  | none => .const false

theorem comparisonCellCircuit_correct {m : Nat} (a : Atom (Fin m))
    (b : ArithAtom (Fin m)) (hab : a.toReal? = some b)
    (ρ : Fin m → Structured.RatCell σ n N)
    (x : Structured.FixedInput σ n N) (h : IntegerInput.IntegerValid x) :
    (comparisonCellCircuit a ρ).eval x.wireBits = true ↔
      a.eval (fun v => cellInt x (ρ v)) := by
  rw [comparisonCellCircuit]
  split
  next b' hb =>
    have hbb : b' = b := by simpa [hb] using hab
    subst b'
    rw [Structured.compileAtom_correct b (fun v => .inl (ρ v)) x h.1]
    have href :
        (fun v => x.refValue (.inl (ρ v))) =
          (fun v => (cellInt x (ρ v) : Real)) := by
      funext v
      exact refValue_cell_of_integerValid x h (ρ v)
    rw [href]
    exact a.toReal?_sound (fun v => cellInt x (ρ v)) b hab
  next hb => simp [hb] at hab

/-- Input wire for the sign bit followed by the numerator magnitude bits of a
physical numeric cell. -/
noncomputable def cellSignedWire (c : Structured.RatCell σ n N) :
    Fin (N + 1) → Fin (Fintype.card (Structured.Wire σ n N)) :=
  fun j => Fintype.equivFin (Structured.Wire σ n N)
    (.inr (.inl (c, Fin.cases (.inl ()) (fun k => .inr (.inl k)) j)))

theorem signedMagnitudeValue_cellSignedWire
    (x : Structured.FixedInput σ n N) (h : x.Valid)
    (c : Structured.RatCell σ n N) :
    signedMagnitudeValue (fun j => x.wireBits (cellSignedWire c j)) =
      cellInt x c := by
  have hmag := Structured.binaryValue_rationalBit_num (x.cell c) (x.cell_fits h c)
  have hsign : x.wireBits (cellSignedWire c 0) =
      decide ((x.cell c).numerator < 0) := by
    simp [cellSignedWire, Structured.FixedInput.wireValue,
      Structured.rationalBit]
  have hmag' : binaryValue (fun i : Fin N =>
      x.wireBits (cellSignedWire c i.succ)) =
      (x.cell c).numerator.natAbs := by
    simpa [cellSignedWire, Structured.FixedInput.wireValue, binaryValue,
      Structured.Arithmetic.binaryValue] using hmag
  unfold signedMagnitudeValue cellInt
  change (if x.wireBits (cellSignedWire c 0) then
      -(binaryValue (fun i : Fin N => x.wireBits (cellSignedWire c i.succ)) : Int)
    else (binaryValue (fun i : Fin N => x.wireBits (cellSignedWire c i.succ)) : Int)) =
      (x.cell c).numerator
  rw [hsign, hmag']
  by_cases hs : (x.cell c).numerator < 0
  · simp only [hs, decide_true]
    rw [Int.ofNat_natAbs_of_nonpos hs.le]
    simp
  · have hz : 0 ≤ (x.cell c).numerator := le_of_not_gt hs
    simp only [hs, decide_false, Bool.false_eq_true, if_false]
    exact Int.natAbs_of_nonneg hz

/-- One circuit interface for all Presburger atoms over physical cells. -/
noncomputable def cellAtomCircuit {m : Nat} (a : Atom (Fin m))
    (ρ : Fin m → Structured.RatCell σ n N) :
    ThresholdCircuit (Fintype.card (Structured.Wire σ n N)) :=
  match a with
  | .congr c => affineCongruenceCircuit N c (fun v => cellSignedWire (ρ v))
  | _ => comparisonCellCircuit a ρ

theorem cellAtomCircuit_correct {m : Nat} (a : Atom (Fin m))
    (ρ : Fin m → Structured.RatCell σ n N)
    (x : Structured.FixedInput σ n N) (h : IntegerInput.IntegerValid x) :
    (cellAtomCircuit a ρ).eval x.wireBits = true ↔
      a.eval (fun v => cellInt x (ρ v)) := by
  cases a with
  | eq p q => exact comparisonCellCircuit_correct (.eq p q) (.eq p.toReal q.toReal) rfl ρ x h
  | le p q => exact comparisonCellCircuit_correct (.le p q) (.le p.toReal q.toReal) rfl ρ x h
  | lt p q => exact comparisonCellCircuit_correct (.lt p q) (.lt p.toReal q.toReal) rfl ρ x h
  | congr c =>
      rw [cellAtomCircuit, eval_affineCongruenceCircuit]
      apply Congruence.eval_iff_of_modEq
      intro v
      rw [signedMagnitudeValue_cellSignedWire x h.1 (ρ v)]

/-- Reindex an atom over any finite reference type through its canonical
finite enumeration, then feed the corresponding physical cells. -/
noncomputable def cellAtomCircuitOfFintype {V : Type} [Fintype V]
    (a : Atom V) (ρ : V → Structured.RatCell σ n N) :
    ThresholdCircuit (Fintype.card (Structured.Wire σ n N)) :=
  match a with
  | .congr c => occurrenceCongruenceCircuit N c
      (fun v => cellSignedWire (ρ v))
  | .eq p q => Structured.finiteCompileAtom (.eq p.toReal q.toReal)
      (fun v => .inl (ρ v))
  | .le p q => Structured.finiteCompileAtom (.le p.toReal q.toReal)
      (fun v => .inl (ρ v))
  | .lt p q => Structured.finiteCompileAtom (.lt p.toReal q.toReal)
      (fun v => .inl (ρ v))

theorem cellAtomCircuitOfFintype_correct {V : Type} [Fintype V]
    (a : Atom V) (ρ : V → Structured.RatCell σ n N)
    (x : Structured.FixedInput σ n N) (h : IntegerInput.IntegerValid x) :
    (cellAtomCircuitOfFintype a ρ).eval x.wireBits = true ↔
      a.eval (fun v => cellInt x (ρ v)) := by
  cases a with
  | eq p q =>
      rw [cellAtomCircuitOfFintype,
        Structured.finiteCompileAtom_correct _ _ x h.1]
      have hr := Atom.toReal?_sound (fun v => cellInt x (ρ v))
        (.eq p q) (.eq p.toReal q.toReal) rfl
      simpa [refValue_cell_of_integerValid x h] using hr
  | le p q =>
      rw [cellAtomCircuitOfFintype,
        Structured.finiteCompileAtom_correct _ _ x h.1]
      have hr := Atom.toReal?_sound (fun v => cellInt x (ρ v))
        (.le p q) (.le p.toReal q.toReal) rfl
      simpa [refValue_cell_of_integerValid x h] using hr
  | lt p q =>
      rw [cellAtomCircuitOfFintype,
        Structured.finiteCompileAtom_correct _ _ x h.1]
      have hr := Atom.toReal?_sound (fun v => cellInt x (ρ v))
        (.lt p q) (.lt p.toReal q.toReal) rfl
      simpa [refValue_cell_of_integerValid x h] using hr
  | congr c =>
      rw [cellAtomCircuitOfFintype, eval_occurrenceCongruenceCircuit]
      apply Congruence.eval_iff_of_modEq
      intro v
      rw [signedMagnitudeValue_cellSignedWire x h.1 (ρ v)]

/-- A bound for arbitrary finite reference types which erases reference names. -/
noncomputable def finiteCellAtomDepthBound {V : Type} [Fintype V] : Atom V → Nat
  | .eq p q =>
      (Structured.atomFamily (Structured.atomSkeleton (.eq p.toReal q.toReal))).depthBound + 4
  | .le p q =>
      (Structured.atomFamily (Structured.atomSkeleton (.le p.toReal q.toReal))).depthBound + 4
  | .lt p q =>
      (Structured.atomFamily (Structured.atomSkeleton (.lt p.toReal q.toReal))).depthBound + 4
  | .congr _ => 9

/-- Polynomial size expression for the arbitrary-reference atom compiler. -/
noncomputable def finiteCellAtomSizeBound {V : Type} [Fintype V] :
    Atom V → Nat → Nat
  | .eq p q => fun b =>
      (Structured.atomFamily (Structured.atomSkeleton (.eq p.toReal q.toReal))).sizeBound b *
        (4 + 6 * b)
  | .le p q => fun b =>
      (Structured.atomFamily (Structured.atomSkeleton (.le p.toReal q.toReal))).sizeBound b *
        (4 + 6 * b)
  | .lt p q => fun b =>
      (Structured.atomFamily (Structured.atomSkeleton (.lt p.toReal q.toReal))).sizeBound b *
        (4 + 6 * b)
  | .congr c => fun b => c.circuitCoefficient * (b + 1) ^ 2

theorem depth_cellAtomCircuitOfFintype_le {V : Type} [Fintype V]
    (a : Atom V) (ρ : V → Structured.RatCell σ n N) :
    (cellAtomCircuitOfFintype a ρ).depth ≤ finiteCellAtomDepthBound a := by
  cases a with
  | eq p q =>
      simpa [cellAtomCircuitOfFintype, finiteCellAtomDepthBound] using
        (Structured.depth_finiteCompileAtom_le (.eq p.toReal q.toReal)
          (fun v => .inl (ρ v)))
  | le p q =>
      simpa [cellAtomCircuitOfFintype, finiteCellAtomDepthBound] using
        (Structured.depth_finiteCompileAtom_le (.le p.toReal q.toReal)
          (fun v => .inl (ρ v)))
  | lt p q =>
      simpa [cellAtomCircuitOfFintype, finiteCellAtomDepthBound] using
        (Structured.depth_finiteCompileAtom_le (.lt p.toReal q.toReal)
          (fun v => .inl (ρ v)))
  | congr c =>
      rw [show cellAtomCircuitOfFintype (.congr c) ρ =
        occurrenceCongruenceCircuit N c (fun v => cellSignedWire (ρ v)) from rfl]
      rw [show finiteCellAtomDepthBound (.congr c) = 9 from rfl]
      exact depth_occurrenceCongruenceCircuit_le N c _

theorem size_cellAtomCircuitOfFintype_le {V : Type} [Fintype V]
    (a : Atom V) (ρ : V → Structured.RatCell σ n N) :
    (cellAtomCircuitOfFintype a ρ).size ≤ finiteCellAtomSizeBound a N := by
  cases a with
  | eq p q =>
      simpa [cellAtomCircuitOfFintype, finiteCellAtomSizeBound] using
        (Structured.size_finiteCompileAtom_le (.eq p.toReal q.toReal)
          (fun v => .inl (ρ v)))
  | le p q =>
      simpa [cellAtomCircuitOfFintype, finiteCellAtomSizeBound] using
        (Structured.size_finiteCompileAtom_le (.le p.toReal q.toReal)
          (fun v => .inl (ρ v)))
  | lt p q =>
      simpa [cellAtomCircuitOfFintype, finiteCellAtomSizeBound] using
        (Structured.size_finiteCompileAtom_le (.lt p.toReal q.toReal)
          (fun v => .inl (ρ v)))
  | congr c =>
      rw [show cellAtomCircuitOfFintype (.congr c) ρ =
        occurrenceCongruenceCircuit N c (fun v => cellSignedWire (ρ v)) from rfl]
      rw [show finiteCellAtomSizeBound (.congr c) N =
        c.circuitCoefficient * (N + 1) ^ 2 from rfl]
      exact size_occurrenceCongruenceCircuit_poly N c _

theorem finiteCellAtomSizeBound_poly {V : Type} [Fintype V] (a : Atom V) :
    Structured.Arithmetic.PolyBound (finiteCellAtomSizeBound a) := by
  cases a with
  | eq p q => exact Structured.finiteCompileAtom_size_poly (.eq p.toReal q.toReal)
  | le p q => exact Structured.finiteCompileAtom_size_poly (.le p.toReal q.toReal)
  | lt p q => exact Structured.finiteCompileAtom_size_poly (.lt p.toReal q.toReal)
  | congr c => exact ⟨c.circuitCoefficient, 2, fun _ => le_rfl⟩

theorem atomSkeleton_rename {V W : Type} [Fintype V] [Fintype W]
    (f : V → W) (a : ArithAtom V) :
    Structured.atomSkeleton (a.rename f) = Structured.atomSkeleton a := by
  unfold Structured.atomSkeleton
  rw [Structured.arithAtom_rename_comp]

@[simp] theorem finiteCellAtomDepthBound_rename {V W : Type}
    [Fintype V] [Fintype W] (f : V → W) (a : Atom V) :
    finiteCellAtomDepthBound (a.rename f) = finiteCellAtomDepthBound a := by
  cases a with
  | eq p q =>
      have hs := atomSkeleton_rename f (.eq p.toReal q.toReal)
      simpa [finiteCellAtomDepthBound, Atom.rename, ArithAtom.rename] using
        congrArg (fun b => (Structured.atomFamily b).depthBound + 4) hs
  | le p q =>
      have hs := atomSkeleton_rename f (.le p.toReal q.toReal)
      simpa [finiteCellAtomDepthBound, Atom.rename, ArithAtom.rename] using
        congrArg (fun b => (Structured.atomFamily b).depthBound + 4) hs
  | lt p q =>
      have hs := atomSkeleton_rename f (.lt p.toReal q.toReal)
      simpa [finiteCellAtomDepthBound, Atom.rename, ArithAtom.rename] using
        congrArg (fun b => (Structured.atomFamily b).depthBound + 4) hs
  | congr c =>
      simp [finiteCellAtomDepthBound, Atom.rename]

@[simp] theorem finiteCellAtomSizeBound_rename {V W : Type}
    [Fintype V] [Fintype W] (f : V → W) (a : Atom V) :
    finiteCellAtomSizeBound (a.rename f) = finiteCellAtomSizeBound a := by
  cases a with
  | eq p q =>
      have hs := atomSkeleton_rename f (.eq p.toReal q.toReal)
      funext b
      simpa [finiteCellAtomSizeBound, Atom.rename, ArithAtom.rename] using
        congrArg (fun s => (Structured.atomFamily s).sizeBound b * (4 + 6 * b)) hs
  | le p q =>
      have hs := atomSkeleton_rename f (.le p.toReal q.toReal)
      funext b
      simpa [finiteCellAtomSizeBound, Atom.rename, ArithAtom.rename] using
        congrArg (fun s => (Structured.atomFamily s).sizeBound b * (4 + 6 * b)) hs
  | lt p q =>
      have hs := atomSkeleton_rename f (.lt p.toReal q.toReal)
      funext b
      simpa [finiteCellAtomSizeBound, Atom.rename, ArithAtom.rename] using
        congrArg (fun s => (Structured.atomFamily s).sizeBound b * (4 + 6 * b)) hs
  | congr c =>
      funext b
      simp [finiteCellAtomSizeBound, Atom.rename]

/-- A formula-dependent depth bound shared by both atom backends. -/
def cellAtomDepthBound {m : Nat} : Atom (Fin m) → Nat
  | .eq p q => (Structured.atomFamily (.eq p.toReal q.toReal)).depthBound + 4
  | .le p q => (Structured.atomFamily (.le p.toReal q.toReal)).depthBound + 4
  | .lt p q => (Structured.atomFamily (.lt p.toReal q.toReal)).depthBound + 4
  | .congr _ => 9

/-- A formula-dependent polynomial size expression for a cell atom. -/
def cellAtomSizeBound {m : Nat} : Atom (Fin m) → Nat → Nat
  | .eq p q => fun N =>
      (Structured.atomFamily (.eq p.toReal q.toReal)).sizeBound N * (4 + 6 * N)
  | .le p q => fun N =>
      (Structured.atomFamily (.le p.toReal q.toReal)).sizeBound N * (4 + 6 * N)
  | .lt p q => fun N =>
      (Structured.atomFamily (.lt p.toReal q.toReal)).sizeBound N * (4 + 6 * N)
  | .congr c => fun N => affineCongruenceSizeCoefficient c * (N + 1) ^ 2

theorem depth_cellAtomCircuit_le {m : Nat} (a : Atom (Fin m))
    (ρ : Fin m → Structured.RatCell σ n N) :
    (cellAtomCircuit a ρ).depth ≤ cellAtomDepthBound a := by
  cases a with
  | eq p q => exact Structured.depth_compileAtom_le (.eq p.toReal q.toReal) _
  | le p q => exact Structured.depth_compileAtom_le (.le p.toReal q.toReal) _
  | lt p q => exact Structured.depth_compileAtom_le (.lt p.toReal q.toReal) _
  | congr c => exact depth_affineCongruenceCircuit_le N c _

theorem size_cellAtomCircuit_le {m : Nat} (a : Atom (Fin m))
    (ρ : Fin m → Structured.RatCell σ n N) :
    (cellAtomCircuit a ρ).size ≤ cellAtomSizeBound a N := by
  cases a with
  | eq p q => exact Structured.size_compileAtom_le (.eq p.toReal q.toReal) _
  | le p q => exact Structured.size_compileAtom_le (.le p.toReal q.toReal) _
  | lt p q => exact Structured.size_compileAtom_le (.lt p.toReal q.toReal) _
  | congr c => exact size_affineCongruenceCircuit_poly N c _

theorem cellAtomSizeBound_poly {m : Nat} (a : Atom (Fin m)) :
    Structured.Arithmetic.PolyBound (cellAtomSizeBound a) := by
  cases a with
  | eq p q => exact Structured.compileAtom_size_poly (.eq p.toReal q.toReal)
  | le p q => exact Structured.compileAtom_size_poly (.le p.toReal q.toReal)
  | lt p q => exact Structured.compileAtom_size_poly (.lt p.toReal q.toReal)
  | congr c => exact ⟨affineCongruenceSizeCoefficient c, 2, fun N => le_rfl⟩

theorem comparisonCircuit_correct (a : Atom (Fin n))
    (b : ArithAtom (Fin n)) (hab : a.toReal? = some b)
    (x : Structured.FixedInput σ n N) (h : IntegerInput.IntegerValid x) :
    (comparisonCircuit a).eval x.wireBits = true ↔
      a.eval (IntegerInput.intValuation x) := by
  rw [comparisonCircuit]
  split
  next b' hb =>
    have hbb : b' = b := by simpa [hb] using hab
    subst b'
    rw [Structured.compileAtom_correct b valuationRef x h.1]
    have href :
        (fun v => x.refValue (valuationRef v)) =
          (fun v => (IntegerInput.intValuation x v : Real)) := by
      funext v
      exact refValue_valuationRef_of_integerValid x h v
    rw [href]
    exact a.toReal?_sound (IntegerInput.intValuation x) b hab
  next hb => simp [hb] at hab

theorem depth_comparisonCircuit_le (a : Atom (Fin n))
    (b : ArithAtom (Fin n)) (hab : a.toReal? = some b) :
    (comparisonCircuit (σ := σ) (N := N) a).depth ≤
      (Structured.atomFamily b).depthBound + 4 := by
  rw [comparisonCircuit]
  split
  next b' hb =>
    have hbb : b' = b := by simpa [hb] using hab
    subst b'
    exact Structured.depth_compileAtom_le b valuationRef
  next hb => simp [hb] at hab

theorem size_comparisonCircuit_le (a : Atom (Fin n))
    (b : ArithAtom (Fin n)) (hab : a.toReal? = some b) :
    (comparisonCircuit (σ := σ) (N := N) a).size ≤
      (Structured.atomFamily b).sizeBound N * (4 + 6 * N) := by
  rw [comparisonCircuit]
  split
  next b' hb =>
    have hbb : b' = b := by simpa [hb] using hab
    subst b'
    exact Structured.size_compileAtom_le b valuationRef
  next hb => simp [hb] at hab

theorem comparisonCircuit_size_poly (a : Atom (Fin n))
    (b : ArithAtom (Fin n)) (hab : a.toReal? = some b) :
    Structured.Arithmetic.PolyBound (fun N =>
      (Structured.atomFamily b).sizeBound N * (4 + 6 * N)) := by
  exact Structured.compileAtom_size_poly b

end
end RV.Extensions.UniformTC0.LIA
