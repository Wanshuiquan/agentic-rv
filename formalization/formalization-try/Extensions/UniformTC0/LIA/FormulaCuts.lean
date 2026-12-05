module

public import Extensions.UniformTC0.LIA.FormulaCuts.Basic
public import Extensions.UniformTC0.LIA.FormulaCuts.Semantics
public import Extensions.UniformTC0.LIA.FormulaCuts.Cardinality
public import Extensions.UniformTC0.LIA.FormulaCuts.Witness
public import Extensions.UniformTC0.LIA.FormulaCuts.Templates

@[expose] public section

/-!
# Explicit formula cuts for restricted integer formulas

This module exports the concrete semantic cut construction, its invariance
theorem under common residue and cut order, and the polynomially bounded
candidate-set theorem.
-/
