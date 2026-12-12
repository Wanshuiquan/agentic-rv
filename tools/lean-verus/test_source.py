"""Change only a Lean representation predicate and check its Rust translation."""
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
