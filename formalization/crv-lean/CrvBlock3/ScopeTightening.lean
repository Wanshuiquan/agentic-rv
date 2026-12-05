module

public import CrvBase
public import CrvBlock1
public import CrvBlock1.StrictBridge
public import CrvBlock2

@[expose] public section

namespace CRV

namespace CoreFormula

open RV

/-! Certified conjunction scope rule.  The left conjunct is explicitly lifted
by `rename some`; this keeps the transformation capture-safe and is the form
used by the compiler when a left branch is independent of the binder. -/
/-- A partial inverse to a variable renaming, with a certificate for every success. -/
private def lowerPoly (f : V → Option W) (g : W → V)
    (inv : ∀ v w, f v = some w → g w = v) :
    (p : RV.Poly V) → Option {q : RV.Poly W // q.rename g = p}
  | .const c => some ⟨.const c, rfl⟩
  | .var v =>
      match h : f v with
      | none => none
      | some w => some ⟨.var w, by simp [RV.Poly.rename, inv v w h]⟩
  | .add a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.add a'.val b'.val, by simp [RV.Poly.rename, a'.property, b'.property]⟩
  | .sub a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.sub a'.val b'.val, by simp [RV.Poly.rename, a'.property, b'.property]⟩
  | .mul a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.mul a'.val b'.val, by simp [RV.Poly.rename, a'.property, b'.property]⟩

private def lowerAtom (f : V → Option W) (g : W → V)
    (inv : ∀ v w, f v = some w → g w = v) :
    (p : ArithAtom V) → Option {q : ArithAtom W // q.rename g = p}
  | .eq a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.eq a'.val b'.val, by simp [ArithAtom.rename, a'.property, b'.property]⟩
  | .ne a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.ne a'.val b'.val, by simp [ArithAtom.rename, a'.property, b'.property]⟩
  | .lt a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.lt a'.val b'.val, by simp [ArithAtom.rename, a'.property, b'.property]⟩
  | .le a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.le a'.val b'.val, by simp [ArithAtom.rename, a'.property, b'.property]⟩
  | .gt a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.gt a'.val b'.val, by simp [ArithAtom.rename, a'.property, b'.property]⟩
  | .ge a b => do
      let a' ← lowerPoly f g inv a
      let b' ← lowerPoly f g inv b
      return ⟨.ge a'.val b'.val, by simp [ArithAtom.rename, a'.property, b'.property]⟩

private def liftLower (f : V → Option W) : Option V → Option (Option W)
  | none => some none
  | some v => (f v).map some

private theorem liftLower_inverse (f : V → Option W) (g : W → V)
    (h : ∀ v w, f v = some w → g w = v) (v : Option V) (w : Option W)
    (he : liftLower f v = some w) : w.map g = v := by
  cases v with
  | none => cases he; rfl
  | some v =>
      simp only [liftLower, Option.map_eq_some_iff] at he
      obtain ⟨x, hx, rfl⟩ := he
      simp [h v x hx]

private def lowerCore {σ : Vocabulary} :
    {V W : Type} → (p : CoreFormula σ V) → (f : V → Option W) → (g : W → V) →
      (∀ v w, f v = some w → g w = v) → Option {q : CoreFormula σ W // q.rename g = p}
  | _, _, .atom a, f, g, inv =>
      (lowerAtom f g inv a).map (fun q => ⟨.atom q.val, by simp [rename, q.property]⟩)
  | _, _, .tp v, f, g, inv =>
      match h : f v with
      | none => none
      | some w => some ⟨.tp w, by simp [rename, inv v w h]⟩
  | _, _, .rel r xs, f, g, inv =>
      if h : ∀ j, (f (xs j)).isSome then
        some ⟨.rel r (fun j => (f (xs j)).get (h j)), by
          simp only [rename]
          congr 1
          funext j
          exact inv _ _ (Option.some_get _).symm⟩
      else none
  | _, _, .neg p, f, g, inv => do
      let p' ← lowerCore p f g inv
      return ⟨.neg p'.val, by simp [rename, p'.property]⟩
  | _, _, .conj p q, f, g, inv => do
      let p' ← lowerCore p f g inv
      let q' ← lowerCore q f g inv
      return ⟨.conj p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .disj p q, f, g, inv => do
      let p' ← lowerCore p f g inv
      let q' ← lowerCore q f g inv
      return ⟨.disj p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .prev I p, f, g, inv => do
      let p' ← lowerCore p f g inv
      return ⟨.prev I p'.val, by simp [rename, p'.property]⟩
  | _, _, .once I p, f, g, inv => do
      let p' ← lowerCore p f g inv
      return ⟨.once I p'.val, by simp [rename, p'.property]⟩
  | _, _, .since I p q, f, g, inv => do
      let p' ← lowerCore p f g inv
      let q' ← lowerCore q f g inv
      return ⟨.since I p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .next I p, f, g, inv => do
      let p' ← lowerCore p f g inv
      return ⟨.next I p'.val, by simp [rename, p'.property]⟩
  | _, _, .eventually I p, f, g, inv => do
      let p' ← lowerCore p f g inv
      return ⟨.eventually I p'.val, by simp [rename, p'.property]⟩
  | _, _, .until I p q, f, g, inv => do
      let p' ← lowerCore p f g inv
      let q' ← lowerCore q f g inv
      return ⟨.until I p'.val q'.val, by simp [rename, p'.property, q'.property]⟩
  | _, _, .exAdom p, f, g, inv => do
      let p' ← lowerCore p (liftLower f) (Option.map g) (liftLower_inverse f g inv)
      return ⟨.exAdom p'.val, by simp [rename, p'.property]⟩
  | _, _, .exR p, f, g, inv => do
      let p' ← lowerCore p (liftLower f) (Option.map g) (liftLower_inverse f g inv)
      return ⟨.exR p'.val, by simp [rename, p'.property]⟩

private theorem lowerSome_inverse (v : Option V) (w : V) (h : v = some w) : some w = v :=
  h.symm

private def lowerSome (p : CoreFormula σ (Option V)) :
    Option {q : CoreFormula σ V // q.rename some = p} :=
  lowerCore p id some lowerSome_inverse

/-- Perform one whitelist rewrite and recurse on every smaller scope it opens. -/
private def pushRealStep (again : CoreFormula σ (Option V) → CoreFormula σ V) :
    CoreFormula σ (Option V) → CoreFormula σ V
  | .disj p q => .disj (again p) (again q)
  | .conj p q =>
      match lowerSome p with
      | some p' => .conj p'.val (again q)
      | none => .exR (.conj p q)
  | .once I p => .once I (again p)
  | .eventually I p => .eventually I (again p)
  | .prev I p => .prev I (again p)
  | .next I p => .next I (again p)
  | p => .exR p

private theorem pushRealStep_sound (τ : IndexedTrace σ) (ν : V → ℝ)
    (again : CoreFormula σ (Option V) → CoreFormula σ V)
    (ih : ∀ i p, sat τ i ν (again p) ↔ sat τ i ν (.exR p))
    (i : Fin τ.len) (p : CoreFormula σ (Option V)) :
    sat τ i ν (pushRealStep again p) ↔ sat τ i ν (.exR p) := by
  cases p with
  | atom _ | rel _ _ | tp _ | neg _ | since _ _ _ | «until» _ _ _ | exAdom _ | exR _ => rfl
  | conj p q =>
      rw [pushRealStep]
      split
      · rename_i p' h
        calc
          _ ↔ sat τ i ν (.conj p'.val (.exR q)) := and_congr Iff.rfl (ih i q)
          _ ↔ sat τ i ν (.exR (.conj (p'.val.rename some) q)) :=
            (exR_conj_indep τ i ν p'.val q).symm
          _ ↔ _ := by rw [p'.property]
      · rfl
  | disj p q =>
      exact (or_congr (ih i p) (ih i q)).trans (exR_disj τ i ν p q).symm
  | prev I p =>
      refine Iff.trans ?_ (exR_prev τ i ν I p).symm
      simp only [pushRealStep, sat, ih]
  | once I p =>
      refine Iff.trans ?_ (exR_once τ i ν I p).symm
      simp only [pushRealStep, sat, ih]
  | next I p =>
      refine Iff.trans ?_ (exR_next τ i ν I p).symm
      simp only [pushRealStep, sat, ih]
  | eventually I p =>
      refine Iff.trans ?_ (exR_eventually τ i ν I p).symm
      simp only [pushRealStep, sat, ih]

private def pushRealFuel : Nat → CoreFormula σ (Option V) → CoreFormula σ V
  | 0 => CoreFormula.exR
  | n + 1 => pushRealStep (pushRealFuel n)

private theorem pushRealFuel_sound (τ : IndexedTrace σ) (ν : V → ℝ) (n : Nat) :
    ∀ i p, sat τ i ν (pushRealFuel n p) ↔ sat τ i ν (.exR p) := by
  induction n with
  | zero => intros; rfl
  | succ n ih => exact pushRealStep_sound τ ν _ ih

private def pushDepth : CoreFormula σ V → Nat
  | .disj p q => max (pushDepth p) (pushDepth q) + 1
  | .conj _ q => pushDepth q + 1
  | .prev _ p | .once _ p | .next _ p | .eventually _ p => pushDepth p + 1
  | _ => 0

/-- Push through disjunction, a proven independent left conjunct, and the
unary existential temporal operators. -/
@[no_expose] def pushReal (p : CoreFormula σ (Option V)) : CoreFormula σ V :=
  pushRealFuel (pushDepth p) p

theorem pushReal_sound (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ)
    (p : CoreFormula σ (Option V)) : sat τ i ν (pushReal p) ↔ sat τ i ν (.exR p) :=
  pushRealFuel_sound τ ν (pushDepth p) i p

def tightenRealScopes {σ : RV.Vocabulary} {V : Type} : CoreFormula σ V → CoreFormula σ V
  | .atom a => .atom a
  | .rel r xs => .rel r xs
  | .tp v => .tp v
  | .neg p => .neg (tightenRealScopes p)
  | .conj p q => .conj (tightenRealScopes p) (tightenRealScopes q)
  | .disj p q => .disj (tightenRealScopes p) (tightenRealScopes q)
  | .prev I p => .prev I (tightenRealScopes p)
  | .once I p => .once I (tightenRealScopes p)
  | .since I p q => .since I (tightenRealScopes p) (tightenRealScopes q)
  | .next I p => .next I (tightenRealScopes p)
  | .eventually I p => .eventually I (tightenRealScopes p)
  | .until I p q => .until I (tightenRealScopes p) (tightenRealScopes q)
  | .exAdom p => .exAdom (tightenRealScopes p)
  | .exR p => pushReal (tightenRealScopes p)

theorem tightenRealScopes_sound {σ : RV.Vocabulary} {V : Type} (τ : IndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℝ) (p : CoreFormula σ V) :
    sat τ i ν (tightenRealScopes p) ↔ sat τ i ν p := by
  induction p generalizing i with
  | atom a | rel _ _ | tp _ => rfl
  | neg p ih => simp [tightenRealScopes, sat, ih]
  | conj p q ihp ihq => simp [tightenRealScopes, sat, ihp, ihq]
  | disj p q ihp ihq => simp [tightenRealScopes, sat, ihp, ihq]
  | prev I p ih | once I p ih | next I p ih | eventually I p ih =>
      simp [tightenRealScopes, sat, ih]
  | since I p q ihp ihq | «until» I p q ihp ihq =>
      simp [tightenRealScopes, sat, ihp, ihq]
  | exAdom p ih => simp [tightenRealScopes, sat, ih]
  | exR p ih =>
      simp only [tightenRealScopes]
      rw [show sat τ i ν (tightenRealScopes p).pushReal ↔
        sat τ i ν (.exR (tightenRealScopes p)) from pushReal_sound τ i ν (tightenRealScopes p)]
      simp only [sat]
      constructor
      · rintro ⟨a, hs⟩
        exact ⟨a, (ih (i := i) (ν := extend ν a)).mp hs⟩
      · rintro ⟨a, hs⟩
        exact ⟨a, (ih (i := i) (ν := extend ν a)).mpr hs⟩

end CoreFormula
end CRV
