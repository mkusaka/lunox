"""Check the job-to-evidence mapping without a GitHub connection."""
import unittest
from unittest.mock import patch
import qualify as q


class Report(unittest.TestCase):
    def setUp(self):
        # Exercise hypothetical complete evidence independently of the live ledger.
        ledger = patch.dict(q.gate["OPEN"], {}, clear=True)
        ledger.start()
        self.addCleanup(ledger.stop)
        self.sha = "b" * 40

        def jobs(names, workflow, run):
            rows = [dict(name=name, head_sha=self.sha, head_branch="main", workflow_name=workflow,
                         id=i, run_id=run, run_attempt=1, status="completed", conclusion="success",
                         html_url=f"https://github.com/mkusaka/lunox/actions/runs/{run}/job/{i}")
                    for i, name in enumerate(sorted(names), run * 100)]
            return {"total_count": len(rows), "jobs": rows}

        self.ci = jobs(q.CI, "CI", 101)
        self.ext = jobs(q.EXTENDED, "Extended checks", 202)
        self.review = {"revision": self.sha,
                       "checks": {k: {"passed": True, "evidence": k} for k in q.MANUAL}}

        for key in ("in-process-abi", "vm-refinement"):
            self.review["checks"][key].update(open=[], revision=self.sha)
        self.review["checks"]["matched-dynamic"].update(revision=self.sha, run_id=202, run_attempt=1)
        self.review["checks"]["matched-dynamic"]["wall_ns"] = {
            mode: [{case: [[1_200_000] * 21, [1_000_000] * 21]
                    for case in ("startup", "sum", "table", "calls", "strings")}
                   for _ in range(3)] for mode in ("source", "registers")
        }
        self.review["checks"]["matched-dynamic"]["rounds"] = {
            mode: [dict.fromkeys(("startup", "sum", "table", "calls", "strings"), 1.2)
                   for _ in range(3)] for mode in ("source", "registers")
        }

    def failures(self):
        return q.gate["missing"](q.assemble(self.sha, self.ci, self.ext, self.review), self.sha)

    def test_green_jobs_and_review_cannot_clear_repository_obligations(self):
        for key in ("in-process-abi", "vm-refinement"):
            with patch.dict(q.gate["OPEN"], {key: ["pending"]}):
                for reported in ([], ["pending"], ["pending", "other"]):
                    self.review["checks"][key]["open"] = reported
                    row = q.assemble(self.sha, self.ci, self.ext, self.review)["checks"][key]
                    self.assertFalse(row["passed"])
                    self.assertEqual(row["open"], reported or ["pending"])
                    self.assertEqual(self.failures(), [key])
                self.review["checks"][key]["open"] = []

    def test_every_job_required(self):
        self.assertEqual(self.failures(), [])
        for job in self.ci["jobs"] + self.ext["jobs"]:
            for conclusion in ["cancelled", "failure", None, "skipped"]:
                job["conclusion"] = conclusion
                self.assertTrue(self.failures())
            job["conclusion"] = "success"

    def test_manual_obligations(self):
        for key in q.MANUAL:
            decision = self.review["checks"].pop(key)
            self.assertEqual(self.failures(), [key])
            self.review["checks"][key] = decision
        self.review["checks"]["proofs"] = {"passed": True, "evidence": "override"}
        self.assertRaises(ValueError, self.failures)

    def test_green_jobs_cannot_close_open_work(self):
        decisions = self.review["checks"]
        for key in ("in-process-abi", "vm-refinement"):
            for remaining in (None, ["unresolved"]):
                decisions[key]["open"] = remaining
                self.assertEqual(self.failures(), [key])
            decisions[key]["open"] = []
        perf = decisions["matched-dynamic"]
        for key, bad in (("revision", "f" * 40), ("run_id", 101), ("run_attempt", 2)):
            old, perf[key] = perf[key], bad
            self.assertEqual(self.failures(), ["matched-dynamic"])
            perf[key] = old
        rows = perf["rounds"]["registers"]
        rows[0]["startup"] = 0.9
        self.assertEqual(self.failures(), ["matched-dynamic"])
        perf["wall_ns"]["registers"][0]["startup"][0] = [900_000] * 21
        self.assertEqual(self.failures(), [])
        rows[1]["startup"] = 1
        perf["wall_ns"]["registers"][1]["startup"][0] = [1_000_000] * 21
        self.assertEqual(self.failures(), ["matched-dynamic"])
        for value in (True, float("inf"), float("nan"), 0):
            rows[1]["startup"] = value
            self.assertEqual(self.failures(), ["matched-dynamic"])
        del rows[1]["startup"]
        self.assertEqual(self.failures(), ["matched-dynamic"])

    def test_stale_review_does_not_survive_green_rerun(self):
        for key in ("in-process-abi", "vm-refinement", "matched-dynamic"):
            decision = self.review["checks"][key]
            del decision["revision"]
            self.assertEqual(self.failures(), [key])
            decision["revision"] = "a" * 40
            self.assertEqual(self.failures(), [key])
            decision["revision"] = self.sha
        self.assertEqual(self.failures(), [])

    def test_duplicate_job_coordinates(self):
        # Different labels cannot point to the same evidence, even when
        # each individual URL matches the supplied job and run numbers.
        for source in (self.ext, self.ci):
            job = self.ext["jobs"][1]
            job["id"] = source["jobs"][0]["id"]
            job["html_url"] = job["html_url"].rsplit("/", 1)[0] + f"/{job['id']}"
            with self.assertRaisesRegex(ValueError, "duplicate job ID"):
                self.failures()

    def test_distinct_runs_required(self):
        run = self.ci["jobs"][0]["run_id"]
        for job in self.ext["jobs"]:
            job["run_id"] = run
            job["html_url"] = f"https://github.com/mkusaka/lunox/actions/runs/{run}/job/{job['id']}"
        with self.assertRaisesRegex(ValueError, "duplicate workflow run ID"):
            self.failures()

    def test_mixed_or_incomplete(self):
        for key, value in [("head_branch", "other"), ("run_attempt", 2), ("head_sha", "a"*40),
                           ("html_url", "invalid"), ("workflow_name", "unexpected")]:
            job = self.ext["jobs"][0]
            old = job[key]
            job[key] = value
            self.assertRaises(ValueError, self.failures)
            job[key] = old
        self.ci["jobs"][1] = self.ci["jobs"][0]
        self.assertRaises(ValueError, self.failures)


if __name__ == "__main__":
    unittest.main()
