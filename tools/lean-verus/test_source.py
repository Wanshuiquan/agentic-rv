"""Check that changes in Lean inputs reach the generated Verus code."""
import os
from pathlib import Path
import subprocess
import tempfile

import binding
from lean_build import HERE


def check_model_change(records, work):
    # Both versions accept the representation of any mathematical interval.
    # Their behavior differs on malformed Rust endpoints.
    source = HERE / "FrontendRepresentation.lean"
    changed = source.read_text().replace(
        "interval.left.wf ∧ interval.right.wf",
        "interval.left.wf ∨ interval.right.wf",
    ).replace(
        "⟨Rational.wf_ofLean interval.left, RightBound.wf_ofLean interval.right⟩",
        "Or.inl (Rational.wf_ofLean interval.left)",
    )
    with tempfile.TemporaryDirectory(dir=work) as folder:
        root = Path(folder)
        (root / source.name).write_text(changed)
        subprocess.run(["lean", "-o", source.with_suffix(".olean").name, source.name],
                       cwd=root, check=True)
        env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.environ["LEAN_PATH"])
        text = subprocess.check_output(["lean", "Frontend.lean"], cwd=HERE, env=env, text=True)
    actual = binding.unique(binding.read_output(text, "modified Frontend.lean"))
    key = "interval::Interval::wf"
    original = records[key]["code"]
    expected = original.replace("self.left.wf() && self.right.wf()", "self.left.wf() || self.right.wf()")
    if expected == original or actual[key]["code"] != expected:
        raise binding.BindingError("the Lean interval predicate change did not reach the Verus spec")
    print("Lean interval predicate change propagated to Verus")


def check_order_change(records, work):
    # Reverse both operands and the relation. This preserves the Lean theorem
    # and exercises the selected match arm as well as both pair projections.
    source = HERE / "Rational.lean"
    changed = source.read_text().replace(
        "| .lt => (rat_cmp_keys a b).1 < (rat_cmp_keys a b).2",
        "| .lt => (rat_cmp_keys a b).2 > (rat_cmp_keys a b).1",
    )
    with tempfile.TemporaryDirectory(dir=work) as folder:
        (Path(folder) / source.name).write_text(changed)
        text = subprocess.check_output(["lean", source.name], cwd=folder, text=True)
    actual = binding.unique(binding.read_output(text, "modified Rational.lean"))
    key = "num::ExactRat::cmp_rat"
    original = records[key]["code"]
    keys = "rat_cmp_keys(self.view_rat(), other.view_rat())"
    expected = original.replace(f"{keys}.0 < {keys}.1", f"{keys}.1 > {keys}.0")
    if expected == original or actual[key]["code"] != expected:
        raise binding.BindingError("the Lean comparison change did not reach the Verus contract")
    print("Lean ordering equation change propagated to Verus")


def check_sort_change(records, work):
    # Swapping the two sides of the equivalence must exchange the two
    # containment obligations at both specializations.
    source = HERE / "SortDedup.lean"
    changed = source.read_text().replace(
        "x ∈ xs ↔ x ∈ CRV.sortDedup xs", "x ∈ CRV.sortDedup xs ↔ x ∈ xs"
    ).replace("CRV.mem_sortDedup.symm", "CRV.mem_sortDedup")
    with tempfile.TemporaryDirectory(dir=work) as folder:
        (Path(folder) / source.name).write_text(changed)
        text = subprocess.check_output(["lean", source.name], cwd=folder, text=True)
    actual = binding.unique(binding.read_output(text, "modified SortDedup.lean"))
    for key in ("lia_rqc::sort_and_dedup_ints", "rqc::sort_and_dedup_roots"):
        original = records[key]["code"]
        head, forward, reverse = original.rsplit("\n", 2)
        if forward == reverse or actual[key]["code"] != "\n".join((head, reverse, forward)):
            raise binding.BindingError(f"{key}: membership change did not reach the contract")
    print("Lean sortDedup membership change propagated to both Verus contracts")


def check_fallible_change(records, work):
    # Both orders are valid mathematical conjunctions. The assumed Rust
    # contract is byte-locked, so even this harmless change must be visible.
    source = HERE / "RealEval.lean"
    first = "(need ≤ supplied → checkedResult need supplied answer = some answer)"
    second = "(supplied < need → checkedResult need supplied answer = none)"
    ok = "fun h => ite_eq_left h"
    short = "fun h => ite_eq_right (Nat.not_le.mpr h)"
    changed = source.read_text().replace(
        f"{first} ∧\n    {second}", f"{second} ∧\n    {first}"
    ).replace(f"⟨{ok}, {short}⟩", f"⟨{short}, {ok}⟩")
    with tempfile.TemporaryDirectory(dir=work) as folder:
        (Path(folder) / source.name).write_text(changed)
        text = subprocess.check_output(["lean", source.name], cwd=folder, text=True)
    actual = binding.unique(binding.read_output(text, "modified RealEval.lean"))
    key = "compiler::try_eval_plan"
    original = records[key]["code"]
    header, success, failure = original.split("\n        (plan.wf()")
    expected = "\n        (plan.wf()".join((header, failure, success))
    if expected == original or actual[key]["code"] != expected:
        raise binding.BindingError("the Lean result split did not reach the generated LRA contract")
    print("Lean environment split change propagated to verified LRA contract")


def check_projection_dispatch(work):
    """Treating an existential over the reals as a closed node must break the proof."""
    source = HERE / "NraPlan.lean"
    body = source.read_text()
    arm = "| _, .exR _ => false"
    if body.count(arm) != 1:
        raise binding.BindingError("NRA projection dispatch mutation no longer matches")
    with tempfile.TemporaryDirectory(dir=work) as folder:
        (Path(folder) / source.name).write_text(body.replace(arm, "| _, .exR _ => true"))
        run = subprocess.run(["lean", source.name], cwd=folder, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode == 0 or "case exR" not in run.stdout or "unsolved goals" not in run.stdout:
        raise binding.BindingError("expected the ExR case of projectionFree_eq to fail\n"
                                   + run.stdout[:1000])
    print("Lean rejected projection-free dispatch for a real existential")
