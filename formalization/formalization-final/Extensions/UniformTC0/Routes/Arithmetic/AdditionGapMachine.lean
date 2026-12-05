module

public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptor
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMachine

open RV.Extensions
open AdditionGapDescriptor
open Machines Machines.NumericExpression

noncomputable section

/-- Runtime state of the fixed decoder. The radix is represented only by its
level, so the machine code is independent of the ambient input length. -/
structure State where
  level : Nat
  tag : Nat
  column : Nat
  source : Nat
  variant : Nat
  gap : Nat
  slot : Nat

def fields (s : State) : Fin 7 → Nat :=
  ![2^s.level,s.tag,s.column,s.source,s.variant,s.gap,s.slot]

abbrev encoding := RecordProjection.encodeRecord ∘ fields

def ofGate {cap level : Nat} (hpow : cap = 2^level)
    (g : PaddedGate cap) (slot : Nat) : State :=
  ⟨level,g.tag.val,g.column.val,g.source.val,g.variant.val,g.gap.val,slot⟩

abbrev E := Expr 7 2

def gapExpr : E := .low 0 (.field 6)
def afterGap : E := .high 0 (.field 6)
def variantExpr : E := .low 1 afterGap
def afterVariant : E := .high 1 afterGap
def sourceExpr : E := .low 0 afterVariant
def afterSource : E := .high 0 afterVariant
def columnExpr : E := .low 0 afterSource
def tagExpr : E := .high 0 afterSource

def decodedRecord : Fin 7 → E :=
  ![.field 0,tagExpr,columnExpr,sourceExpr,variantExpr,gapExpr,.literal 0]

/-- The two powers are the padded capacity and the fixed variant radix four.
The capacity is read from the same input record; `hpow` only identifies its
semantic exponent. -/
def environment : Environment encoding 7 2 where
  value := fun i s => fields s i
  exponent := ![State.level, fun _ => 2]
  valueMachine := fun i => (RecordProjection.witness i).reindex encoding fields
    (by intro s; rfl)
  powerMachine := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
    · exact (RecordProjection.witness (0 : Fin 7)).reindex encoding fields
        (by intro s; rfl)
    · exact ((WordConstant.witness encoding
        (Computability.encodeNat 4)).outputCongr
        Computability.encodeNat (fun _ : State => 2^2)
        (by intro q; rfl))

def decodeWitness :
    WordLinearWitness encoding RecordProjection.encodeRecord
      (fun x i => environment.evaluate (decodedRecord i) x) :=
  environment.compileRecord 7 decodedRecord

@[simp] theorem evaluate_gap {cap exponent : Nat} (hpow : cap = 2^exponent)
    (g : PaddedGate cap) (slot : Nat) :
    environment.evaluate gapExpr (ofGate hpow g slot) = slot % cap := by
  simp [Environment.evaluate, environment, Expr.eval, gapExpr, fields, ofGate, hpow]

@[simp] theorem evaluate_variant {cap exponent : Nat} (hpow : cap = 2^exponent)
    (g : PaddedGate cap) (slot : Nat) :
    environment.evaluate variantExpr (ofGate hpow g slot) = (slot / cap) % 4 := by
  simp [Environment.evaluate, environment, Expr.eval, variantExpr, afterGap, fields, ofGate, hpow]

@[simp] theorem evaluate_source {cap exponent : Nat} (hpow : cap = 2^exponent)
    (g : PaddedGate cap) (slot : Nat) :
    environment.evaluate sourceExpr (ofGate hpow g slot) = (slot / cap / 4) % cap := by
  simp [Environment.evaluate, environment, Expr.eval, sourceExpr, afterVariant,
    afterGap, fields, ofGate, hpow]

@[simp] theorem evaluate_column {cap exponent : Nat} (hpow : cap = 2^exponent)
    (g : PaddedGate cap) (slot : Nat) :
    environment.evaluate columnExpr (ofGate hpow g slot) =
      (slot / cap / 4 / cap) % cap := by
  simp [Environment.evaluate, environment, Expr.eval, columnExpr, afterSource,
    afterVariant, afterGap, fields, ofGate, hpow]

@[simp] theorem evaluate_tag {cap exponent : Nat} (hpow : cap = 2^exponent)
    (g : PaddedGate cap) (slot : Nat) :
    environment.evaluate tagExpr (ofGate hpow g slot) = slot / cap / 4 / cap / cap := by
  simp [Environment.evaluate, environment, Expr.eval, tagExpr, afterSource,
    afterVariant, afterGap, fields, ofGate, hpow]

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMachine
