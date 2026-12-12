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
