module

public import Extensions.RQC.Collapse
public import Extensions.RQC.Syntax.Propagation
public import Extensions.RQC.Arithmetic.Symbolic.BooleanElimination
public import Extensions.RQC.Arithmetic.QE.RootSignReduction

/-!
# Checked RQC quantifier elimination

This development follows Libkin, Elements of Finite Model Theory,
Theorem 13.19 and Lemma 13.20 (printed pages 261--264).

The original targets are now proved without additional hypotheses:

* `RV.Extensions.RQC.realExistsElimination` proves
  `RealExistsEliminationStatement`.
* `RV.Extensions.RQC.foCollapse` proves `FOCollapseStatement`.
* `RV.Extensions.RQC.finalCore` proves `FinalCoreStatement`.

The proof has two parts. The rational-polynomial arithmetic construction
stratifies parameter specializations by degree and vanishing, uses signed
principal subresultants for Tarski queries, and applies BKR sign determination
at roots of a family product and its derivative. The two unbounded tails
complete the sample set. Boolean normalization and structural induction then
prove `Arithmetic.QE.pureRealQE` for arbitrary pure arithmetic formulas.
All generated constants remain rational.

The RQC compiler first normalizes database atoms away from the eliminated
variable. Finite observation templates, bounded ordered/default root indices,
and a fixed menu of root/offset/midpoint shapes supply the candidates.
Arithmetic QE compiles entire atoms at one or two uniquely defined roots;
contextual compilation preserves database atoms and active-domain binders.
The finite template slots are bound with `exAdom`. The resulting output is
chosen before the event sequence and valuation, and is proved `OnlyAdom`.

Sol supervisors split and reviewed these steps, with bounded lemma proposals
from DeepSeek Flash and root-session integration. Every accepted proof is
checked by Lean. The vendored Tau Ceti Sturm--Tarski/BKR core retains its
Apache-2.0 license and exact provenance in `third_party/TauCeti`.

These are semantic existence theorems. A computable extracted compiler,
uniform circuit generation, and the original-bit TC0 circuit construction
are not claimed. The TC0 target remains separate and open.
-/
