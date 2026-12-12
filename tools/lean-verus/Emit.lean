module

public import Lean

namespace LeanVerus

/-- One complete ghost definition or a signature with its contract. The driver
    pairs this record with a parsed Rust declaration, preserving its exec/proof body. -/
public def emit (moduleName owner name kind source code : String) : IO Unit := do
  let fields := [("module", moduleName), ("owner", owner), ("name", name),
    ("kind", kind), ("source", source), ("code", code)]
  IO.println (Lean.Json.mkObj (fields.map fun (k, v) => (k, Lean.toJson v))).compress

end LeanVerus
