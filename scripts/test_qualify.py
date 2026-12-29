"""Check the job-to-evidence mapping without a GitHub connection."""
import unittest
import qualify as q


class Report(unittest.TestCase):
    def setUp(self):
        self.sha = "b" * 40

        def jobs(names, workflow, run):
            rows = [dict(name=name, head_sha=self.sha, head_branch="main", workflow_name=workflow,
                         id=i, run_id=run, run_attempt=1, status="completed", conclusion="success",
                         html_url=f"https://github.com/mkusaka/lunox/actions/runs/{run}/job/{i}")
                    for i, name in enumerate(sorted(names), 1)]
            return {"total_count": len(rows), "jobs": rows}

        self.ci = jobs(q.CI, "CI", 101)
        self.ext = jobs(q.EXTENDED, "Extended checks", 202)
        self.review = {"revision": self.sha,
                       "checks": {k: {"passed": True, "evidence": k} for k in q.MANUAL}}

    def failures(self):
        return q.gate["missing"](q.assemble(self.sha, self.ci, self.ext, self.review), self.sha)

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
