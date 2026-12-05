module

public import Extensions.UniformTC0.Routes.Arithmetic.AdditionSourceDescriptor
public import Extensions.UniformTC0.Routes.Formula.ThresholdPadding

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptor

open RV.Extensions
open RV.Extensions.UniformTC0.Layout.AdditionSpec

noncomputable section

/-- Rectangular gate names with a redundant truncated-difference coordinate.
The extra coordinate lets a numeric transition project an interval cutoff
without implementing variable subtraction. -/
def paddedGateCount (cap : Nat) : Nat := 64 * cap ^ 3

structure PaddedGate (cap : Nat) where
  tag : Fin 16
  column : Fin cap
  source : Fin cap
  variant : Fin 4
  gap : Fin cap
  deriving DecidableEq

def paddedProduct {cap : Nat} (g : PaddedGate cap) :=
  (g.tag, (g.column, (g.source, (g.variant, g.gap))))

def paddedOfProduct {cap : Nat}
    (g : Fin 16 × (Fin cap × (Fin cap × (Fin 4 × Fin cap)))) : PaddedGate cap :=
  ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩

@[simp] theorem paddedOfProduct_product {cap : Nat} (g : PaddedGate cap) :
    paddedOfProduct (paddedProduct g) = g := by cases g; rfl

@[simp] theorem paddedProduct_ofProduct {cap : Nat}
    (g : Fin 16 × (Fin cap × (Fin cap × (Fin 4 × Fin cap)))) :
    paddedProduct (paddedOfProduct g) = g := by
  rcases g with ⟨t,c,s,v,d⟩
  rfl

def paddedStructEquiv {cap : Nat} :
    PaddedGate cap ≃ Fin 16 × (Fin cap × (Fin cap × (Fin 4 × Fin cap))) where
  toFun := paddedProduct
  invFun := paddedOfProduct
  left_inv := paddedOfProduct_product
  right_inv := paddedProduct_ofProduct

def paddedTailEquiv {cap : Nat} :
    (Fin cap × (Fin cap × (Fin 4 × Fin cap))) ≃
      Fin (cap * (cap * (4 * cap))) :=
  (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv |>.trans finProdFinEquiv)).trans
      finProdFinEquiv

def paddedEquiv {cap : Nat} : PaddedGate cap ≃ Fin (paddedGateCount cap) :=
  paddedStructEquiv |>.trans
    (((Equiv.prodCongr (Equiv.refl _) paddedTailEquiv).trans finProdFinEquiv).trans
      (finCongr (by simp [paddedGateCount]; ring)))

/-- Closed arithmetic form of the five-field padded name. This is the equation
compiled by the numeric child transition. -/
theorem paddedEquiv_val {cap : Nat} (g : PaddedGate cap) :
    (paddedEquiv g).val =
      ((((g.tag.val * cap + g.column.val) * cap + g.source.val) * 4 +
        g.variant.val) * cap + g.gap.val) := by
  simp [paddedEquiv, paddedStructEquiv, paddedTailEquiv, paddedProduct,
    finProdFinEquiv]
  ring

def truncatedGap (column source : Nat) : Nat := column - source

/-- Inject every genuine gate with its redundant truncated difference. -/
def embed {a b cap : Nat} (hcap : columns a b ≤ cap) (g : Gate a b) :
    PaddedGate cap where
  tag := g.tag
  column := ⟨g.column.val, lt_of_lt_of_le g.column.isLt hcap⟩
  source := ⟨g.source.val, lt_of_lt_of_le g.source.isLt hcap⟩
  variant := g.variant
  gap := ⟨truncatedGap g.column.val g.source.val,
    lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le g.column.isLt hcap)⟩

def encode {a b cap : Nat} (hcap : columns a b ≤ cap) (g : Gate a b) :
    Fin (paddedGateCount cap) := paddedEquiv (embed hcap g)

/-- A subtraction-free validity condition for the redundant gap. -/
def validGap {cap : Nat} (g : PaddedGate cap) : Bool :=
  if g.source.val < g.column.val then
    decide (g.source.val + g.gap.val = g.column.val)
  else decide (g.gap.val = 0)

@[simp] theorem embed_validGap {a b cap : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) : validGap (embed hcap g) = true := by
  by_cases h : g.source.val < g.column.val
  · simp [validGap, embed, truncatedGap, h,
      Nat.add_sub_of_le (Nat.le_of_lt h)]
  · have hle : g.column.val ≤ g.source.val := Nat.le_of_not_gt h
    simp [validGap, embed, truncatedGap, h, Nat.sub_eq_zero_of_le hle]

/-- Decode a padded name. Out-of-range or inconsistent coordinates are false
padding slots. -/
def decode {a b cap : Nat} (slot : Fin (paddedGateCount cap)) : Option (Gate a b) :=
  let g := paddedEquiv.symm slot
  if hc : g.column.val < columns a b then
    if hs : g.source.val < columns a b then
      if hg : validGap g = true then
        some ⟨g.tag,⟨g.column.val,hc⟩,⟨g.source.val,hs⟩,g.variant⟩
      else none
    else none
  else none

@[simp] theorem decode_encode {a b cap : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) : decode (encode hcap g) = some g := by
  simp [decode, encode, embed_validGap]
  refine ⟨g.column.isLt, g.source.isLt, ?_⟩
  cases g
  rfl

/-- Every successfully decoded padded slot is the unique encoding of that
real gate. -/
theorem encode_decode {a b cap : Nat} (hcap : columns a b ≤ cap)
    (slot : Fin (paddedGateCount cap)) (g : Gate a b)
    (h : decode slot = some g) : encode hcap g = slot := by
  unfold decode at h
  let p := paddedEquiv.symm slot
  dsimp only at h
  split at h
  next hc =>
    split at h
    next hs =>
      split at h
      next hg =>
        simp only [Option.some.injEq] at h
        subst g
        have hgap : truncatedGap (paddedEquiv.symm slot).column.val
            (paddedEquiv.symm slot).source.val =
            (paddedEquiv.symm slot).gap.val := by
          by_cases hsc : (paddedEquiv.symm slot).source.val <
              (paddedEquiv.symm slot).column.val
          · simp [validGap, hsc] at hg
            unfold truncatedGap
            omega
          · have hle : (paddedEquiv.symm slot).column.val ≤
                (paddedEquiv.symm slot).source.val := Nat.le_of_not_gt hsc
            simp [validGap, hsc] at hg
            simp [truncatedGap, Nat.sub_eq_zero_of_le hle, hg]
        change paddedEquiv (embed hcap
          { tag := (paddedEquiv.symm slot).tag
            column := ⟨(paddedEquiv.symm slot).column.val, hc⟩
            source := ⟨(paddedEquiv.symm slot).source.val, hs⟩
            variant := (paddedEquiv.symm slot).variant }) = slot
        have hemb : embed hcap
            { tag := (paddedEquiv.symm slot).tag
              column := ⟨(paddedEquiv.symm slot).column.val, hc⟩
              source := ⟨(paddedEquiv.symm slot).source.val, hs⟩
              variant := (paddedEquiv.symm slot).variant } = paddedEquiv.symm slot := by
          generalize hq : paddedEquiv.symm slot = q at hc hs hg hgap ⊢
          cases q
          simp [embed, hgap]
        calc
          _ = paddedEquiv (paddedEquiv.symm slot) := congrArg paddedEquiv hemb
          _ = slot := paddedEquiv.apply_symm_apply slot
      next => contradiction
    next => contradiction
  next => contradiction

/-- The embedding on the circuit's ordinary finite gate index. -/
def encodeIndex {a b cap : Nat} (hcap : columns a b ≤ cap)
    (i : Fin (gateCount a b)) : Fin (paddedGateCount cap) :=
  encode hcap (unrank i)

def decodeIndex {a b cap : Nat} (slot : Fin (paddedGateCount cap)) :
    Option (Fin (gateCount a b)) :=
  (decode (a := a) (b := b) slot).map rank

@[simp] theorem decodeIndex_encodeIndex {a b cap : Nat}
    (hcap : columns a b ≤ cap) (i : Fin (gateCount a b)) :
    decodeIndex (encodeIndex hcap i) = some i := by
  simp [decodeIndex, encodeIndex]

theorem encodeIndex_decodeIndex {a b cap : Nat}
    (hcap : columns a b ≤ cap) (slot : Fin (paddedGateCount cap))
    (i : Fin (gateCount a b)) (h : decodeIndex slot = some i) :
    encodeIndex hcap i = slot := by
  simp only [decodeIndex, Option.map_eq_some_iff] at h
  rcases h with ⟨g,hg,rfl⟩
  simpa [encodeIndex] using encode_decode hcap slot g hg

def paddedChildren {w a b cap : Nat}
    (child : Fin (gateCount a b) → ThresholdCircuit w)
    (slot : Fin (paddedGateCount cap)) : ThresholdCircuit w :=
  match decodeIndex (a := a) (b := b) slot with
  | some i => child i
  | none => .const false

theorem eval_threshold_padding {w a b cap : Nat}
    (hcap : columns a b ≤ cap)
    (child : Fin (gateCount a b) → ThresholdCircuit w)
    (cutoff : Nat) (input : Fin w → Bool) :
    (ThresholdCircuit.threshold (paddedGateCount cap) cutoff
      (paddedChildren (a := a) (b := b) child)).eval input =
    (ThresholdCircuit.threshold (gateCount a b) cutoff child).eval input := by
  have hchildren : paddedChildren (a := a) (b := b) (cap := cap) child =
      @Formula.ThresholdPadding.children w (gateCount a b) (paddedGateCount cap)
        (decodeIndex (a := a) (b := b) (cap := cap)) child := by
    funext slot
    cases h : decodeIndex (a := a) (b := b) (cap := cap) slot <;>
      simp [paddedChildren, Formula.ThresholdPadding.children, h]
  rw [hchildren]
  exact Formula.ThresholdPadding.eval_threshold
    (encodeIndex hcap) (decodeIndex (a := a) (b := b))
    (decodeIndex_encodeIndex hcap)
    (encodeIndex_decodeIndex hcap)
    child cutoff input


open RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Arithmetic
open AdditionSourceDescriptor

/-- Padded recursive addition-source states use structured gate coordinates,
so a transition never divides by the non-power-of-two real column count. -/
inductive Node (a b : Nat) (Leaf : Type) where
  | gate (fuel : Nat) (gate : Gate a b)
  | leaf (value : Leaf)
  | constant (value : Bool)

/-- Canonical output state of the padded adder. -/
def root (a b cap : Nat) (Leaf : Type) (q : Fin (columns a b)) :
    Node a b Leaf := .gate 15 (outputGate a b q)


/-- The unique child coordinate of one of the three negation tags. This branch
is consulted only when `gateKind` identifies a negation gate. -/
def negChild (a b : Nat) (g : Gate a b) : Gate a b :=
  if g.tag.val = 6 then leftGate a b g.column
  else if g.tag.val = 7 then rightGate a b g.column
  else carryGate a b g.column

/-- Exact padded source tree. Every coordinate outside the embedded real gate
rectangle is a false child. -/
def realize {w a b cap : Nat} (hcap : columns a b ≤ cap)
    (L : System w) (leafAt : Fin (a+b) → L.State) :
    Node a b L.State → ThresholdCircuit w
  | .gate 0 g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.realize (leafAt i)
      | .const value => .const value
      | .neg => .const true
      | .threshold cutoff => .const (decide (cutoff = 0))
  | .gate (fuel+1) g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.realize (leafAt i)
      | .const value => .const value
      | .neg => .neg (realize hcap L leafAt (.gate fuel (negChild a b g)))
      | .threshold cutoff => .threshold (paddedGateCount cap) cutoff fun slot =>
          match h : decode (a := a) (b := b) slot with
          | none => .const false
          | some child =>
              if (circuit a b).edge (gateIndex g) (gateIndex child) then
                realize hcap L leafAt (.gate fuel child)
              else .const false
  | .leaf value => L.realize value
  | .constant value => .const value
termination_by u => match u with
  | .gate fuel _ => 2*fuel+1
  | .leaf _ | .constant _ => 0

@[simp] def arity {w a b cap : Nat} (L : System w)
    (leafAt : Fin (a+b) → L.State) : Node a b L.State → Nat
  | .gate 0 g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.arity (leafAt i)
      | _ => 0
  | .gate (_+1) g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.arity (leafAt i)
      | .const _ => 0
      | .neg => 1
      | .threshold _ => paddedGateCount cap
  | .leaf value => L.arity value
  | .constant _ => 0

@[simp] def cutoff {w a b cap : Nat} (L : System w)
    (leafAt : Fin (a+b) → L.State) : Node a b L.State → Nat
  | .gate 0 g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.cutoff (leafAt i)
      | _ => 0
  | .gate (_+1) g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.cutoff (leafAt i)
      | .threshold c => c
      | _ => 0
  | .leaf value => L.cutoff value
  | .constant _ => 0

@[simp] def nodeTag {w a b cap : Nat} (L : System w)
    (leafAt : Fin (a+b) → L.State) : Node a b L.State → ArithmeticSourceDescriptor.Tag
  | .gate 0 g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.tag (leafAt i)
      | _ => .constant
  | .gate (_+1) g =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => L.tag (leafAt i)
      | .const _ => .constant
      | .neg => .negation
      | .threshold _ => .threshold
  | .leaf value => L.tag value
  | .constant _ => .constant


/-- Total-on-valid-slots padded child transition. -/
def child? {w a b cap : Nat} (hcap : columns a b ≤ cap) (L : System w)
    (leafAt : Fin (a+b) → L.State) :
    Node a b L.State → Nat → Option (Node a b L.State)
  | .gate 0 g, slot =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => (L.child? (leafAt i) slot).map .leaf
      | _ => none
  | .gate (fuel+1) g, slot =>
      match (circuit a b).kind (gateIndex g) with
      | .input i => (L.child? (leafAt i) slot).map .leaf
      | .const _ => none
      | .neg => if slot = 0 then some (.gate fuel (negChild a b g)) else none
      | .threshold _ =>
          if hs : slot < paddedGateCount cap then
            match decode (a := a) (b := b) ⟨slot,hs⟩ with
            | some child =>
                if (circuit a b).edge (gateIndex g) (gateIndex child) then
                  some (.gate fuel child) else some (.constant false)
            | none => some (.constant false)
          else none
  | .leaf value, slot => (L.child? value slot).map .leaf
  | .constant _, _ => none

@[simp] theorem arity_realize {w a b cap : Nat} (hcap : columns a b ≤ cap)
    (L : System w) (leafAt : Fin (a+b) → L.State) (u : Node a b L.State) :
    ArithmeticSourceDescriptor.arity (realize hcap L leafAt u) =
      arity (cap := cap) L leafAt u := by
  cases u with
  | leaf value => simpa [realize] using L.arity_realize value
  | constant value => simp [realize, ArithmeticSourceDescriptor.arity]
  | gate fuel g =>
      cases fuel with
      | zero =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i => rw [realize.eq_1, hk]; simpa only [arity, hk] using L.arity_realize (leafAt i)
          | const v => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.arity]
      | succ fuel =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i => rw [realize.eq_2, hk]; simpa only [arity, hk] using L.arity_realize (leafAt i)
          | const v => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.arity]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.arity]

@[simp] theorem cutoff_realize {w a b cap : Nat} (hcap : columns a b ≤ cap)
    (L : System w) (leafAt : Fin (a+b) → L.State) (u : Node a b L.State) :
    ArithmeticSourceDescriptor.cutoff (realize hcap L leafAt u) =
      cutoff (cap := cap) L leafAt u := by
  cases u with
  | leaf value => simpa [realize] using L.cutoff_realize value
  | constant value => simp [realize, ArithmeticSourceDescriptor.cutoff]
  | gate fuel g =>
      cases fuel with
      | zero =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i => rw [realize.eq_1, hk]; simpa only [cutoff, hk] using L.cutoff_realize (leafAt i)
          | const v => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
      | succ fuel =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i => rw [realize.eq_2, hk]; simpa only [cutoff, hk] using L.cutoff_realize (leafAt i)
          | const v => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.cutoff]

@[simp] theorem tag_realize {w a b cap : Nat} (hcap : columns a b ≤ cap)
    (L : System w) (leafAt : Fin (a+b) → L.State) (u : Node a b L.State) :
    ArithmeticSourceDescriptor.tag (realize hcap L leafAt u) =
      nodeTag (cap := cap) L leafAt u := by
  cases u with
  | leaf value => simpa [realize] using L.tag_realize value
  | constant value => simp [realize, ArithmeticSourceDescriptor.tag]
  | gate fuel g =>
      cases fuel with
      | zero =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i => rw [realize.eq_1, hk]; simpa only [nodeTag, hk] using L.tag_realize (leafAt i)
          | const v => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.tag]
      | succ fuel =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i => rw [realize.eq_2, hk]; simpa only [nodeTag, hk] using L.tag_realize (leafAt i)
          | const v => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | neg => simp [realize, hk, ArithmeticSourceDescriptor.tag]
          | threshold c => simp [realize, hk, ArithmeticSourceDescriptor.tag]

@[simp] theorem child?_some_lt {w a b cap slot : Nat}
    (hcap : columns a b ≤ cap) (L : System w)
    (leafAt : Fin (a+b) → L.State) {u v : Node a b L.State}
    (hchild : child? hcap L leafAt u slot = some v) :
    slot < arity (cap := cap) L leafAt u := by
  cases u with
  | constant value => simp [child?] at hchild
  | leaf value =>
      simp only [child?] at hchild
      rcases Option.map_eq_some_iff.mp hchild with ⟨next,hn,rfl⟩
      exact L.child_some_lt hn
  | gate fuel g =>
      cases fuel with
      | zero =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next,hn,rfl⟩
              simpa [arity, hk] using L.child_some_lt hn
          | const value => simp [child?, hk] at hchild
          | neg => simp [child?, hk] at hchild
          | threshold c => simp [child?, hk] at hchild
      | succ fuel =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next,hn,rfl⟩
              simpa [arity, hk] using L.child_some_lt hn
          | const value => simp [child?, hk] at hchild
          | neg =>
              by_cases hs : slot = 0
              · simpa [arity, hk, hs]
              · simp [child?, hk, hs] at hchild
          | threshold c =>
              by_cases hs : slot < paddedGateCount cap
              · simpa [arity, hk]
              · simp [child?, hk, hs] at hchild

/-- Every accepted padded transition realizes the exact selected source child. -/
theorem child?_realize {w a b cap slot : Nat}
    (hcap : columns a b ≤ cap) (L : System w)
    (leafAt : Fin (a+b) → L.State) {u v : Node a b L.State}
    (hchild : child? hcap L leafAt u slot = some v) :
    ArithmeticSourceDescriptor.child (realize hcap L leafAt u)
      ⟨slot, by rw [arity_realize hcap L leafAt u]; exact child?_some_lt hcap L leafAt hchild⟩ =
      realize hcap L leafAt v := by
  cases u with
  | constant value => simp [child?] at hchild
  | leaf value =>
      simp only [child?] at hchild
      rcases Option.map_eq_some_iff.mp hchild with ⟨next,hn,rfl⟩
      have hD : realize hcap L leafAt (.leaf value) = L.realize value := realize.eq_3 _ _ _ _
      have hs : slot < ArithmeticSourceDescriptor.arity (L.realize value) := by
        rw [L.arity_realize]; exact L.child_some_lt hn
      calc
        _ = ArithmeticSourceDescriptor.child (L.realize value) ⟨slot,hs⟩ :=
          AdditionSourceDescriptor.child_congr hD _ _ _
        _ = L.realize next := L.child_realize hn
        _ = realize hcap L leafAt (.leaf next) := (realize.eq_3 _ _ _ _).symm
  | gate fuel g =>
      cases fuel with
      | zero =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next,hn,rfl⟩
              have hD : realize hcap L leafAt (.gate 0 g) = L.realize (leafAt i) := by
                rw [realize.eq_1, hk]
              have hs : slot < ArithmeticSourceDescriptor.arity (L.realize (leafAt i)) := by
                rw [L.arity_realize]; exact L.child_some_lt hn
              calc
                _ = ArithmeticSourceDescriptor.child (L.realize (leafAt i)) ⟨slot,hs⟩ :=
                  AdditionSourceDescriptor.child_congr hD _ _ _
                _ = L.realize next := L.child_realize hn
                _ = realize hcap L leafAt (.leaf next) := (realize.eq_3 _ _ _ _).symm
          | const value => simp [child?, hk] at hchild
          | neg => simp [child?, hk] at hchild
          | threshold c => simp [child?, hk] at hchild
      | succ fuel =>
          cases hk : (circuit a b).kind (gateIndex g) with
          | input i =>
              simp only [child?, hk] at hchild
              rcases Option.map_eq_some_iff.mp hchild with ⟨next,hn,rfl⟩
              have hD : realize hcap L leafAt (.gate (fuel+1) g) = L.realize (leafAt i) := by
                rw [realize.eq_2, hk]
              have hs : slot < ArithmeticSourceDescriptor.arity (L.realize (leafAt i)) := by
                rw [L.arity_realize]; exact L.child_some_lt hn
              calc
                _ = ArithmeticSourceDescriptor.child (L.realize (leafAt i)) ⟨slot,hs⟩ :=
                  AdditionSourceDescriptor.child_congr hD _ _ _
                _ = L.realize next := L.child_realize hn
                _ = realize hcap L leafAt (.leaf next) := (realize.eq_3 _ _ _ _).symm
          | const value => simp [child?, hk] at hchild
          | neg =>
              by_cases hs0 : slot = 0
              · simp only [child?, hk, hs0, ↓reduceIte, Option.some.injEq] at hchild
                subst v
                have hD : realize hcap L leafAt (.gate (fuel+1) g) =
                    .neg (realize hcap L leafAt (.gate fuel (negChild a b g))) := by
                  rw [realize.eq_2, hk]
                have hsD : slot < ArithmeticSourceDescriptor.arity
                    (.neg (realize hcap L leafAt (.gate fuel (negChild a b g)))) := by
                  simpa [hs0]
                calc
                  _ = ArithmeticSourceDescriptor.child
                      (.neg (realize hcap L leafAt (.gate fuel (negChild a b g))))
                      ⟨slot,hsD⟩ := AdditionSourceDescriptor.child_congr hD _ _ _
                  _ = _ := by subst slot; rfl
              · simp [child?, hk, hs0] at hchild
          | threshold c =>
              by_cases hs : slot < paddedGateCount cap
              · simp only [child?, hk, hs, dite_true] at hchild
                let F : Fin (paddedGateCount cap) → ThresholdCircuit w := fun q =>
                  match decode (a := a) (b := b) q with
                  | none => .const false
                  | some child =>
                      if (circuit a b).edge (gateIndex g) (gateIndex child) then
                        realize hcap L leafAt (.gate fuel child) else .const false
                have hD : realize hcap L leafAt (.gate (fuel+1) g) =
                    .threshold (paddedGateCount cap) c F := by
                  rw [realize.eq_2, hk]
                  simp [F]
                  funext q
                  cases hq : decode (a := a) (b := b) q <;> simp [F, hq]
                cases hd : decode (a := a) (b := b) ⟨slot,hs⟩ with
                | none =>
                    simp only [hd, Option.some.injEq] at hchild
                    subst v
                    calc
                      _ = ArithmeticSourceDescriptor.child
                          (.threshold (paddedGateCount cap) c F) ⟨slot,hs⟩ :=
                        AdditionSourceDescriptor.child_congr hD _ _ _
                      _ = F ⟨slot,hs⟩ := rfl
                      _ = .const false := by simp [F, hd]
                      _ = realize hcap L leafAt (.constant false) :=
                        (realize.eq_4 _ _ _ _).symm
                | some child =>
                    by_cases he : (circuit a b).edge (gateIndex g) (gateIndex child) = true
                    · simp only [hd, he, ↓reduceIte, Option.some.injEq] at hchild
                      subst v
                      calc
                        _ = ArithmeticSourceDescriptor.child
                            (.threshold (paddedGateCount cap) c F) ⟨slot,hs⟩ :=
                          AdditionSourceDescriptor.child_congr hD _ _ _
                        _ = F ⟨slot,hs⟩ := rfl
                        _ = realize hcap L leafAt (.gate fuel child) := by simp [F, hd, he]
                    · simp only [hd, he, Bool.false_eq_true, if_false,
                        Option.some.injEq] at hchild
                      subst v
                      calc
                        _ = ArithmeticSourceDescriptor.child
                            (.threshold (paddedGateCount cap) c F) ⟨slot,hs⟩ :=
                          AdditionSourceDescriptor.child_congr hD _ _ _
                        _ = F ⟨slot,hs⟩ := rfl
                        _ = .const false := by simp [F, hd, he]
                        _ = realize hcap L leafAt (.constant false) :=
                          (realize.eq_4 _ _ _ _).symm
              · simp [child?, hk, hs] at hchild

/-- The padded recursive adder packaged as a composable source system. -/
def sourceSystem {w a b cap : Nat} (hcap : columns a b ≤ cap)
    (L : System w) (leafAt : Fin (a+b) → L.State) : System w where
  State := Node a b L.State
  realize := realize hcap L leafAt
  arity := arity (cap := cap) L leafAt
  cutoff := cutoff (cap := cap) L leafAt
  tag := nodeTag (cap := cap) L leafAt
  child? := child? hcap L leafAt
  arity_realize := arity_realize hcap L leafAt
  cutoff_realize := cutoff_realize hcap L leafAt
  tag_realize := tag_realize hcap L leafAt
  child_some_lt := child?_some_lt hcap L leafAt
  child_realize := child?_realize hcap L leafAt

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptor
