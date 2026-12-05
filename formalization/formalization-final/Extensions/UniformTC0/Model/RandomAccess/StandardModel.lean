module

public import Extensions.UniformTC0.Model.QuerySize

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.RandomAccess.Standard

inductive Move where | stay | left | right
  deriving DecidableEq

instance : Fintype Move := Fintype.ofList [.stay, .left, .right]
  (by intro d; cases d <;> simp)

/-- An ordinary two-way tape.  The lists contain optional cells, rather than
only nonblank symbols: crossing a blank cell and coming back therefore preserves
the head position.  `position` records the head coordinate relative to the
fixed origin used by the random-access address tape. -/
structure Tape (Γ : Type) where
  left : List (Option Γ)
  head : Option Γ
  right : List (Option Γ)
  position : Int

namespace Tape

def blank : Tape Γ := ⟨[], none, [], 0⟩

def fromWord : List Γ → Tape Γ
  | [] => blank
  | x :: xs => ⟨[], some x, xs.map some, 0⟩

def write (x : Option Γ) (t : Tape Γ) : Tape Γ := { t with head := x }

def move : Move → Tape Γ → Tape Γ
  | .stay, t => t
  | .left, ⟨[], head, right, p⟩ => ⟨[], none, head :: right, p - 1⟩
  | .left, ⟨x :: left, head, right, p⟩ => ⟨left, x, head :: right, p - 1⟩
  | .right, ⟨left, head, [], p⟩ => ⟨head :: left, none, [], p + 1⟩
  | .right, ⟨left, head, x :: right, p⟩ => ⟨head :: left, x, right, p + 1⟩

def act (writeSymbol : Option Γ) (direction : Move) (t : Tape Γ) : Tape Γ :=
  (t.write writeSymbol).move direction

end Tape

def bitAt (position : Int) (bit : Option Bool) : Nat :=
  if 0 ≤ position ∧ bit = some true then 2 ^ position.toNat else 0

def leftAddressValue : List (Option Bool) → Int → Nat
  | [], _ => 0
  | bit :: bits, position =>
      bitAt (position - 1) bit + leftAddressValue bits (position - 1)

def rightAddressValue : List (Option Bool) → Int → Nat
  | [], _ => 0
  | bit :: bits, position =>
      bitAt (position + 1) bit + rightAddressValue bits (position + 1)

/-- Value represented by true cells at nonnegative coordinates of the address
work tape.  The coordinate origin is fixed and does not move with the head. -/
def addressValue (address : Tape Bool) : Nat :=
  leftAddressValue address.left address.position +
    bitAt address.position address.head +
    rightAddressValue address.right address.position

structure Observation (K Γ : Type) where
  sequentialInput : Option Bool
  randomInput : Option Bool
  work : K → Option Γ

structure Action (Q K Γ : Type) where
  next : Option Q
  inputMove : Move
  write : K → Option Γ
  move : K → Move

/-- Deterministic random-access multitape TM.  Each transition reads the
read-only sequential-input head, every work-tape head, and one input symbol
indexed by the finite address tape.  It writes and moves each work head by at
most one cell. -/
structure Machine where
  Q : Type
  [qDecidableEq : DecidableEq Q]
  [qFintype : Fintype Q]
  K : Type
  [kDecidableEq : DecidableEq K]
  [kFintype : Fintype K]
  Γ : Type
  [alphabetDecidableEq : DecidableEq Γ]
  [alphabetFintype : Fintype Γ]
  boolOfSymbol : Γ → Bool
  address : K
  start : Q
  answer : Q → Option Bool
  transition : Q → Observation K Γ → Action Q K Γ

attribute [instance] Machine.qDecidableEq Machine.qFintype Machine.kDecidableEq
  Machine.kFintype Machine.alphabetDecidableEq Machine.alphabetFintype

structure Config (M : Machine) where
  control : Option M.Q
  input : Tape Bool
  work : M.K → Tape M.Γ

namespace Machine

def addressTape (M : Machine) (c : Config M) : Tape Bool :=
  let t := c.work M.address
  ⟨t.left.map (Option.map M.boolOfSymbol), t.head.map M.boolOfSymbol,
    t.right.map (Option.map M.boolOfSymbol), t.position⟩

def observe (M : Machine) (word : List Bool) (c : Config M) : Observation M.K M.Γ where
  sequentialInput := c.input.head
  randomInput := word[addressValue (M.addressTape c)]?
  work k := (c.work k).head

def step (M : Machine) (word : List Bool) (c : Config M) : Option (Config M) :=
  c.control.bind fun q =>
    let action := M.transition q (M.observe word c)
    some {
      control := action.next
      input := c.input.move action.inputMove
      work := fun k => (c.work k).act (action.write k) (action.move k) }

def init (M : Machine) (word : List Bool) : Config M :=
  ⟨some M.start, Tape.fromWord word, fun _ => Tape.blank⟩

def result (M : Machine) (c : Config M) : Option Bool :=
  c.control.bind M.answer

end Machine

end RV.Extensions.UniformTC0.Model.RandomAccess.Standard
