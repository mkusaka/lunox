import json
from pathlib import Path
import tempfile
import unittest

from kani_shard import inventory, partition, verify_output


class Shards(unittest.TestCase):
    def test_disjoint_and_complete(self):
        for count in range(3, 128):
            names = sorted(f"vm::proof_{i}" for i in range(count))
            parts = [partition(names, i) for i in range(3)]
            self.assertEqual(sorted(sum(parts, [])), names)
            self.assertLessEqual(max(map(len, parts)) - min(map(len, parts)), 1)

    def test_clean_target(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / "lunox.kani-metadata.json"
            with self.assertRaises(ValueError):
                inventory(root)
            for names in (["b", "a"], ["a", "a"], ["", "b"]):
                unit = {"crate_name": "lunox",
                        "proof_harnesses": [{"pretty_name": n} for n in names]}
                path.write_text(json.dumps(unit))
                if names == ["b", "a"]:
                    self.assertEqual(inventory(root), ["a", "b"])
                    extra = root / "old.kani-metadata.json"
                    extra.write_text(path.read_text())
                    with self.assertRaises(ValueError):
                        inventory(root)
                    extra.unlink()
                else:
                    with self.assertRaises(ValueError):
                        inventory(root)

    def test_exact_run(self):
        names = ["ops::round", "vm::round"]
        for observed in ([], names[:1], names + names[:1], ["vm::round", "other"]):
            with self.assertRaises(ValueError):
                verify_output("".join(f"Checking harness {n}...\n" for n in observed), names)
        verify_output("Checking harness vm::round...\nChecking harness ops::round...\n", names)


if __name__ == "__main__":
    unittest.main()
