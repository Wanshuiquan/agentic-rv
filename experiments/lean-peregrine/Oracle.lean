import Kernels

deriving instance Repr for AnchorAction
deriving instance Repr for QueueAction

/-- Exhaust every input, including combinations the host never constructs. -/
def main : IO Unit := do
  for i in [:32] do
    IO.println (repr (singleAction (i.testBit 0) (i.testBit 1) (i.testBit 2)
      (i.testBit 3) (i.testBit 4)))
  for i in [:4] do
    IO.println (repr (queueStart (i.testBit 0) (i.testBit 1)))
  for i in [:8] do
    IO.println (repr (queueNext (i.testBit 0) (i.testBit 1) (i.testBit 2)))
