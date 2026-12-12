"""Integration tests against the same Rust parser used for production edits."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import binding
from driver import (WORK, build_index, migration, require_complete, require_defined,
                    require_private_exec, require_trust_boundary, trust_report)

SOURCE = """// 中文 and fake braces in comments should not shift the edits.
verus! {
impl A {
    pub open spec fn bit(x: bool) -> bool { true }

    /// Keep this comment.
    pub fn run(x: bool) -> (b: bool)
        ensures true,
    {
        // } pub fn run() {
        let msg = "}";
        x
    }
}
impl B {
    pub fn run(x: bool) -> (b: bool) { !x }
}
#[verifier::external_body]
pub fn trusted(x: bool) -> (b: bool)
    ensures b == x,
{ x }
pub uninterp spec fn opaque(x: bool) -> bool;
}
pub fn outside() {}
"""


def record(name="run", code="pub fn run(x: bool) -> (b: bool)\n    ensures b == x,",
           owner="A", kind="exec"):
    return dict(module="test", owner=owner, name=name, kind=kind, source="T.run", code=code)


class BindingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        WORK.mkdir(parents=True, exist_ok=True)
        cls.binary = build_index()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=WORK)
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.src, self.stage = root / "src", root / "stage"
        self.src.mkdir()
        self.stage.mkdir()
        self.file = self.src / "test.rs"
        self.file.write_text(SOURCE)

    def plan(self, *rows):
        with tempfile.TemporaryDirectory(dir=self.stage) as run:
            return binding.plan(self.binary, self.src, Path(run), binding.unique(rows))[0]

    def test_missing_generator(self):
        inventory = binding.index(self.binary, self.src)
        keys = {"test::A::bit", "test::A::run", "test::B::run", "test::trusted"}
        require_complete(inventory, keys)
        with self.assertRaisesRegex(binding.BindingError, "test::B::run"):
            require_complete(inventory, keys - {"test::B::run"})

    def test_external_contract_is_mandatory_but_does_not_verify_the_body(self):
        inventory = binding.index(self.binary, self.src)
        trusted = {"test::trusted"}
        with self.assertRaisesRegex(binding.BindingError, "test::trusted"):
            require_complete(inventory, set(inventory) - trusted)
        require_trust_boundary(inventory, trusted, trusted, trusted)
        self.assertFalse(migration(inventory, trusted, set(), trusted))
        with self.assertRaisesRegex(binding.BindingError, "unexpected external body"):
            require_trust_boundary(inventory, trusted, set(), trusted)
        inventory["test::trusted"]["external"] = False
        require_trust_boundary(inventory, trusted, set(), trusted)
        self.assertEqual(migration(inventory, trusted, set(), trusted), trusted)
        inventory["test::trusted"]["verus"] = False
        with self.assertRaisesRegex(binding.BindingError, "public generated"):
            require_trust_boundary(inventory, trusted, set(), trusted)

    def test_opaque_spec_rejected_even_without_generator(self):
        inventory = binding.index(self.binary, self.src)
        with self.assertRaisesRegex(binding.BindingError, "test::opaque"):
            require_defined(inventory)
        del inventory["test::opaque"]
        require_defined(inventory)
        inventory["test::A::bit"]["external"] = True
        with self.assertRaisesRegex(binding.BindingError, "test::A::bit"):
            require_defined(inventory)

    def test_restricted_slots_preserve_visibility(self):
        self.file.write_text(SOURCE.replace("pub open spec", "pub(crate) open spec"))
        restricted = record("bit", "pub(crate) open spec fn bit(x: bool) -> bool { x }", kind="spec")
        self.assertEqual(list(binding.read_output(json.dumps(restricted), "fixture")), [restricted])
        after = self.plan(restricted)[self.file][1]
        self.assertIn(b"pub(crate) open spec fn bit(x: bool) -> bool { x }", after)
        restricted["code"] = restricted["code"].replace("pub(crate)", "pub")
        with self.assertRaises(binding.BindingError):
            self.plan(restricted)

    def test_migration_counts_only_generated_nonexternal_bodies(self):
        inventory = binding.index(self.binary, self.src)
        prior = {"test::trusted", "test::A::run", "test::B::run", "test::outside", "test::removed"}
        generated = prior - {"test::B::run"}
        self.assertEqual(migration(inventory, generated, set(), prior), {"test::A::run"})
        with self.assertRaisesRegex(binding.BindingError, "missing former opaque"):
            migration(inventory, generated, {"test::A::bit"}, prior)
        self.assertEqual(migration(inventory, {"test::A::bit"}, {"test::A::bit"}, prior), set())

    def test_private_external_bridge_counts_against_net_reduction(self):
        self.file.write_text(SOURCE.replace("pub fn trusted", "fn trusted"))
        inventory = binding.index(self.binary, self.src)
        rows = trust_report(inventory, {"test::A::run"}, {"test::A::run", "test::removed"})
        self.assertIn("| 转为检查实现 | `test::A::run` |", rows)
        self.assertIn("| 未确认去向 | `test::removed` |", rows)
        self.assertIn("| 新增外部 | `test::trusted` |", rows)
        self.assertIn("当前共 1 个，其中公开或受限公开 0 个，私有 1 个", rows[2])
        with self.assertRaisesRegex(binding.BindingError, "unsupported target"):
            self.plan(record("trusted", "pub fn trusted(x: bool) -> (b: bool)", ""))

    def test_registered_private_exec_preserves_body_and_visibility(self):
        source = SOURCE.replace("pub fn trusted", "fn trusted").replace("#[verifier::external_body]", "")
        self.file.write_text(source)
        code = "fn trusted(x: bool) -> (b: bool)\n    ensures b == x,"
        row = record("trusted", code, "")
        with self.assertRaisesRegex(binding.BindingError, "invalid generated"):
            list(binding.read_output(json.dumps(row), "fixture"))
        with self.assertRaisesRegex(binding.BindingError, "unsupported target"):
            self.plan(row)
        keys = {"test::trusted"}
        with patch("binding.PRIVATE_EXEC", keys), patch("driver.PRIVATE_EXEC", keys):
            records = binding.unique(binding.read_output(json.dumps(row), "fixture"))
            inventory = binding.index(self.binary, self.src)
            require_private_exec(inventory, records)
            with self.assertRaisesRegex(binding.BindingError, "checked private exec"):
                require_private_exec(inventory, {})
            self.assertFalse(self.plan(row))
            changed = dict(row, code=code.replace("b == x", "b <==> x"))
            self.assertEqual(self.plan(changed)[self.file][1].decode(),
                             source.replace("b == x", "b <==> x"))
            for vis in ("pub ", "pub(crate) "):
                with self.assertRaisesRegex(binding.BindingError, "unsupported target"):
                    self.plan(dict(row, code=vis + code))
            self.file.write_text(SOURCE)
            with self.assertRaisesRegex(binding.BindingError, "unsupported target"):
                self.plan(row)
            self.file.write_text(SOURCE.replace("pub fn trusted", "fn trusted"))
            with self.assertRaisesRegex(binding.BindingError, "checked private exec"):
                require_private_exec(binding.index(self.binary, self.src), records)

    def test_round_trip(self):
        spec = record("bit", "pub open spec fn bit(x: bool) -> bool { x }", kind="spec")
        before, after = self.plan(spec, record())[self.file]
        self.assertEqual(self.file.read_bytes(), before)
        self.assertEqual(after.decode(), SOURCE.replace("{ true }", "{ x }")
                         .replace("ensures true,", "ensures b == x,"))
        self.file.write_bytes(after)
        self.assertFalse(self.plan(record(), spec))

    def test_concurrent_edit(self):
        parse = binding.index
        changed = SOURCE.replace("run(x: bool)", "run(x: char)")

        def edit_after_index(binary, folder):
            parsed = parse(binary, folder)
            if folder.name == "before":
                self.file.write_text(changed)
            return parsed

        with patch.object(binding, "index", edit_after_index):
            with self.assertRaisesRegex(binding.BindingError, "changed during generation"):
                self.plan(record())
        self.assertEqual(self.file.read_text(), changed)

    def test_bad_output(self):
        for text in ("", "{}", "warning", json.dumps(record(kind="axiom"))):
            with self.assertRaises(binding.BindingError):
                list(binding.read_output(text, "fixture"))
        with self.assertRaisesRegex(binding.BindingError, "ambiguous"):
            self.plan(record(), record())

    def test_drift(self):
        for bad in (record(owner="C"), record(kind="proof"),
                    record(code="pub fn run(x: &bool) -> (b: bool)"),
                    record("outside", "pub fn outside()", ""),
                    record("opaque", "pub open spec fn opaque(x: bool) -> bool { x }", "", "spec"),
                    record("trusted", "pub fn trusted(x: bool) -> (b: bool)\n    ensures true,", "")):
            with self.subTest(bad=bad), self.assertRaises(binding.BindingError):
                self.plan(bad)
        self.assertEqual(self.file.read_text(), SOURCE)

    def test_external_literal_whitespace_is_semantic(self):
        src = SOURCE.replace("ensures b == x,", 'ensures b == ("a  b" == "a  b"),')
        self.file.write_text(src)
        code = 'pub fn trusted(x: bool) -> (b: bool)\n    ensures b == ("a  b" == "a  b"),'
        self.assertFalse(self.plan(record("trusted", code, "")))
        with self.assertRaisesRegex(binding.BindingError, "external contract"):
            self.plan(record("trusted", code.replace('== "a  b"', '== "a b"'), ""))

    def test_extra_body_cannot_replace_exec(self):
        forged = record(code="pub fn run(x: bool) -> (b: bool) { false }\n    fn hidden()")
        with self.assertRaisesRegex(binding.BindingError, "boundary"):
            self.plan(forged)

    def test_empty_slots_are_errors(self):
        preview = binding.interfaces(binding.unique([record()]))["test.rs.in"]
        self.assertIn('compile_error!("missing body for test::A::run")', preview)
        self.assertNotIn("external_body", preview)


if __name__ == "__main__":
    unittest.main()
