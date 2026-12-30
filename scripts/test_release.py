"""Regression tests for the release evidence validator."""
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

gate = runpy.run_path(str(Path(__file__).with_name("check-release.py")))
required = gate["REQUIRED"]
missing = gate["missing"]
revision = "a" * 40


class Qualification(unittest.TestCase):
    def setUp(self):
        # Exercise hypothetical complete evidence independently of the live ledger.
        ledger = patch.dict(gate["OPEN"], {}, clear=True)
        ledger.start()
        self.addCleanup(ledger.stop)
        self.rows = {key: dict(passed=True, evidence=f"test-{key}") for key in required}
        self.report = dict(revision=revision, checks=self.rows)

        for key in ("in-process-abi", "vm-refinement", "matched-dynamic"):
            self.rows[key]["revision"] = revision
        for key in ("in-process-abi", "vm-refinement"):
            self.rows[key]["open"] = []
        self.rows["matched-dynamic"]["wall_ns"] = {
            mode: [{case: [[1_200_000] * 21, [1_000_000] * 21]
                    for case in ("startup", "sum", "table", "calls", "strings")}
                   for _ in range(3)] for mode in ("source", "registers")
        }
        self.rows["matched-dynamic"]["rounds"] = {
            mode: [dict.fromkeys(("startup", "sum", "table", "calls", "strings"), 1.2)
                   for _ in range(3)] for mode in ("source", "registers")
        }

    def test_report_all_slow_cases_despite_passing_averages(self):
        rounds = self.rows["matched-dynamic"]["rounds"]
        for row in rounds["source"][:2]:
            row["sum"] = 1
        for row in rounds["registers"][1:]:
            row["calls"] = 0.99
        self.assertEqual(gate["performance_gaps"](rounds),
                         ["source sum 1x", "registers calls 0.99x"])
        self.assertEqual(missing(self.report, revision), ["matched-dynamic"])
        rounds["source"][0]["sum"] = 10**500
        self.assertFalse(gate["faster"](rounds))

    def test_raw_pairs_required_even_for_winning_ratios(self):
        perf = self.rows["matched-dynamic"]
        wall = perf.pop("wall_ns")
        self.assertEqual(missing(self.report, revision), ["matched-dynamic"])
        perf["wall_ns"] = wall
        pair = wall["source"][1]["calls"]
        for bad in ([], [1] * 20, [1] * 22, [True] * 21, [0] * 21, [1_300_000] * 21):
            pair[0] = bad
            self.assertEqual(missing(self.report, revision), ["matched-dynamic"])
        pair[0] = [2_000_000] * 10 + [1_200_000] + [1] * 10
        self.assertEqual(missing(self.report, revision), [])

    def test_known_obligations_block_even_a_preassembled_green_report(self):
        for key in ("in-process-abi", "vm-refinement"):
            with patch.dict(gate["OPEN"], {key: ["unresolved"]}):
                self.assertEqual(missing(self.report, revision), [key])

    def test_revision(self):
        self.assertEqual(missing(self.report, revision), [])
        self.assertEqual(missing(self.report, "b" * 40), ["revision"])
        self.assertEqual(missing(dict(revision="abc"), "abc"), ["revision"])

    def test_incomplete(self):
        for key in required:
            with self.subTest(key=key):
                previous = self.rows.pop(key)
                self.assertEqual(missing(self.report, revision), [key])
                for invalid in [None, {}, dict(passed=True, evidence=" "),
                                dict(passed=1, evidence="test"), dict(passed=False, evidence="test")]:
                    self.rows[key] = invalid
                    self.assertEqual(missing(self.report, revision), [key])
                self.rows[key] = previous

    def test_relabelled_report_cannot_reuse_previous_reviews(self):
        other = "c" * 40
        self.report["revision"] = other
        self.assertEqual(missing(self.report, other),
                         ["in-process-abi", "vm-refinement", "matched-dynamic"])

    def test_invalid_document(self):
        self.assertTrue(missing([], revision))
        self.assertTrue(missing(dict(revision=revision, checks=None), revision))


if __name__ == "__main__":
    unittest.main()
