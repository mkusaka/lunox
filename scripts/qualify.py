"""Join downloaded GitHub job records with a revision-specific human review.

Read only local files. The result is an index of evidence, not a signature or
a substitute for inspecting the jobs, code and assumptions. Manual evidence
strings are copied into the report, so only include public-safe text.
"""
import argparse
import json
from pathlib import Path
import re
import runpy
import sys

gate = runpy.run_path(str(Path(__file__).with_name("check-release.py")))
CI = {"test", "pins", "portable (macos-latest)", "portable (windows-latest)"}
MUTATIONS = {f"verify ({suite}-{i})" for suite in ("operators", "opcodes") for i in range(3)}
KANI = tuple(f"verify (kani-{i})" for i in range(3))
EXTENDED = MUTATIONS | set(KANI) | {f"verify ({name})" for name in
            "coverage upstream soak fuzz verus".split()}
MANUAL = {"in-process-abi", "vm-refinement", "matched-dynamic",
          "language", "stdlib", "official-suite", "resource-limits",
          "assumptions-reviewed", "documentation", "licenses", "upstream-policy"}


def records(sha, payload, workflow, names, seen_jobs):
    if not isinstance(payload, dict) or not isinstance(payload.get("jobs"), list):
        raise ValueError("missing jobs")
    jobs = payload["jobs"]
    if len(jobs) != len(names) or payload.get("total_count") != len(names):
        raise ValueError(f"unexpected job count in {workflow}")
    result = {}
    attempts = set()
    for job in jobs:
        if not isinstance(job, dict):
            raise ValueError("invalid job record")
        name = job.get("name")
        if not isinstance(name, str) or name not in names or name in result:
            raise ValueError(f"missing or duplicate job in {workflow}")
        if (job.get("head_sha") != sha or job.get("head_branch") != "main"
                or job.get("workflow_name") != workflow):
            raise ValueError("wrong workflow, branch or revision")
        run, job_id, attempt = (job.get(k) for k in ("run_id", "id", "run_attempt"))
        if not all(type(x) is int and x > 0 for x in (run, job_id, attempt)):
            raise ValueError("invalid job coordinates")
        url = f"https://github.com/mkusaka/lunox/actions/runs/{run}/job/{job_id}"
        if job.get("html_url") != url:
            raise ValueError("wrong repository or job URL")
        if job_id in seen_jobs:
            raise ValueError("duplicate job ID")
        seen_jobs.add(job_id)
        attempts.add((run, attempt))
        result[name] = (job.get("status") == "completed" and job.get("conclusion") == "success", url)
    if len(attempts) != 1:
        raise ValueError("mixed workflow attempts")
    return attempts.pop()[0], result


def assemble(sha, ci, extended, review):
    if not isinstance(sha, str) or not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError("expected a full commit SHA")
    seen_jobs = set()
    ci_run, jobs = records(sha, ci, "CI", CI, seen_jobs)
    extended_run, extra = records(sha, extended, "Extended checks", EXTENDED, seen_jobs)
    if ci_run == extended_run:
        raise ValueError("duplicate workflow run ID")
    jobs.update(extra)
    if not isinstance(review, dict) or review.get("revision") != sha:
        raise ValueError("review revision mismatch")
    decisions = review.get("checks")
    if not isinstance(decisions, dict) or set(decisions) - MANUAL:
        raise ValueError("invalid review fields")
    checks = {}

    def require(keys, *names):
        for key in keys.split():
            ok = all(jobs[n][0] for n in names)
            links = [jobs[n][1] for n in names]
            if key in MANUAL:
                decision = decisions.get(key)
                if not isinstance(decision, dict):
                    decision = {}
                note = decision.get("evidence")
                if not isinstance(note, str) or not note.strip() or decision.get("passed") is not True:
                    ok = False
                if isinstance(note, str) and note.strip():
                    links.append(note.strip())
            checks[key] = {"passed": ok, "evidence": " ".join(links)}

    require("cli embedding bytecode clippy nextest release-build integration property", "test")
    require("platforms", *sorted(CI))
    require("language stdlib official-suite differential", "test", "verify (upstream)")
    require("in-process-abi", "test", "verify (upstream)")
    require("vm-refinement", "test", *KANI, "verify (verus)")
    require("benchmarks matched-dynamic", "verify (upstream)")
    upstream = next(j for j in extended["jobs"] if j["name"] == "verify (upstream)")
    for key in ("in-process-abi", "vm-refinement", "matched-dynamic"):
        decision = decisions.get(key)
        field = "rounds" if key == "matched-dynamic" else "open"
        if isinstance(decision, dict):
            checks[key][field] = decision.get(field)
            checks[key]["revision"] = decision.get("revision")
            if key == "matched-dynamic":
                checks[key]["wall_ns"] = decision.get("wall_ns")
                if not gate["reproduces"](decision.get("rounds"), decision.get("wall_ns")):
                    checks[key]["passed"] = False
            if decision.get("revision") != sha or (key == "matched-dynamic" and any(
                type(decision.get(k)) is not int or decision[k] != upstream[k]
                for k in ("run_id", "run_attempt")
            )):
                checks[key]["passed"] = False
        if (key == "matched-dynamic" and not gate["faster"](checks[key].get(field))
                or key != "matched-dynamic" and checks[key].get(field) != []):
            checks[key]["passed"] = False
    require("coverage", "verify (coverage)")
    require("fuzz", "verify (fuzz)")
    require("memory gc-pause soak", "verify (soak)")
    require("resource-limits", "test", "verify (soak)")
    require("mutation", *sorted(MUTATIONS))
    require("proofs assumptions-reviewed", *KANI, "verify (verus)")
    require("documentation licenses upstream-policy", "pins")
    if set(checks) != set(gate["REQUIRED"]):
        raise ValueError("qualification criteria have changed")
    gate["include_open"](checks)
    return {"revision": sha, "checks": checks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    for key in ("ci", "extended", "review"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    try:
        docs = [json.loads(p.read_text(encoding="utf8")) for p in (args.ci, args.extended, args.review)]
        report = assemble(args.revision, *docs)
    except (OSError, ValueError) as error:
        parser.error("invalid input" if isinstance(error, (OSError, UnicodeError, json.JSONDecodeError))
                     else str(error))
    print(json.dumps(report, indent=2))
    failures = gate["missing"](report, args.revision)
    if failures:
        print("Unqualified checks:", ", ".join(failures), file=sys.stderr)
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
