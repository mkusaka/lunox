"""Require explicit revision-matched evidence before marking a build stable."""
import argparse
import json
import re
import math
from statistics import geometric_mean, median
import sys
from pathlib import Path

REQUIRED = [
    "in-process-abi", "vm-refinement", "matched-dynamic",
    "language", "stdlib", "bytecode", "cli", "embedding", "official-suite",
    "differential", "property", "fuzz", "mutation", "coverage", "clippy",
    "nextest", "proofs", "assumptions-reviewed", "benchmarks", "memory",
    "gc-pause", "resource-limits", "soak", "platforms", "integration",
    "documentation", "licenses", "upstream-policy", "release-build",
]


# Keep known implementation gaps under review in the same tree as the
# implementation. Human evidence cannot erase these by submitting open=[].
# Retire an entry with its implementation and verification evidence.
OPEN = {
    "in-process-abi": [
        "Nested Lua and C loader failure frames, slot edits and close timing",
        "Allocator accounting, collection and finalization across host callbacks",
        "Callback depth on fallback worker stacks",
    ],
    "vm-refinement": [
        "Refine source evaluation and compiler output to Lua 5.5.1 semantics",
        "Compose register dispatch, metamethod calls, effects and errors",
        "Relate suspension, protected calls and native reentry to concrete frames",
        "Prove heap reachability, allocation failure and finalization across transitions",
    ],
}


def include_open(checks):
    for key, pending in OPEN.items():
        if pending:
            decision = checks[key]
            reported = decision.get("open")
            extra = reported if isinstance(reported, list) else []
            decision["open"] = pending + [item for item in extra if item not in pending]
            decision["passed"] = False


def performance_gaps(rounds):
    """Return each mode and workload still requiring investigation."""
    cases = {"startup", "sum", "table", "calls", "strings"}
    modes = ("source", "registers")
    if not isinstance(rounds, dict) or set(rounds) != set(modes):
        return ["invalid execution modes"]
    gaps = []
    for mode in modes:
        rows = rounds[mode]
        if not isinstance(rows, list) or len(rows) != 3 or any(
            not isinstance(row, dict) or set(row) != cases
            or any(type(v) not in (int, float) or not 0 < v < math.inf or v > sys.float_info.max
                   for v in row.values())
            for row in rows
        ):
            gaps.append(f"{mode} invalid measurements")
            continue
        ratios = {"geometric mean": median(geometric_mean(row.values()) for row in rows)}
        ratios.update({case: median(row[case] for row in rows) for case in sorted(cases)})
        for name, ratio in ratios.items():
            if ratio <= 1:
                gaps.append(f"{mode} {name} {ratio!r}x")
    return gaps


def reproduces(rounds, samples):
    """Recompute every unrounded speedup from the same timed pairs as bench.py."""
    if not isinstance(samples, dict) or set(samples) != {"source", "registers"}:
        return False
    if not isinstance(rounds, dict) or set(rounds) != set(samples):
        return False
    for mode, runs in samples.items():
        if any(not isinstance(v, list) or len(v) != 3 for v in (runs, rounds[mode])):
            return False
        for run, ratios in zip(runs, rounds[mode], strict=True):
            if not isinstance(run, dict) or not isinstance(ratios, dict):
                return False
            if set(run) != set(ratios) or set(run) != {"startup", "sum", "table", "calls", "strings"}:
                return False
            for case, pair in run.items():
                if not isinstance(pair, list) or len(pair) != 2:
                    return False
                if any(not isinstance(row, list) or len(row) != 21 or any(
                        type(ns) is not int or not 0 < ns <= sys.maxsize for ns in row)
                       for row in pair):
                    return False
                ref, candidate = (median(row) / 1_000_000 for row in pair)
                if type(ratios[case]) not in (int, float) or ref / candidate != ratios[case]:
                    return False
    return True


def faster(rounds):
    return not performance_gaps(rounds)


def missing(report, sha):
    if not isinstance(report, dict) or not re.fullmatch("[a-f0-9]{40}", sha) or report.get("revision") != sha:
        return ["revision"]
    rows = report.get("checks", {})
    if not isinstance(rows, dict):
        return ["checks"]
    return [name for name in REQUIRED if not (
        not OPEN.get(name) and isinstance(rows.get(name), dict) and rows[name].get("passed") is True
        and isinstance(rows[name].get("evidence"), str)
        and rows[name]["evidence"].strip()
        and (name not in {"in-process-abi", "vm-refinement", "matched-dynamic"}
             or rows[name].get("revision") == sha)
        and (name not in {"in-process-abi", "vm-refinement"}
             or rows[name].get("open") == [])
        and (name != "matched-dynamic" or (
            faster(rows[name].get("rounds"))
            and reproduces(rows[name].get("rounds"), rows[name].get("wall_ns"))))
    )]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("report", type=Path)
    options = parser.parse_args()
    try:
        report = json.loads(options.report.read_text(encoding="utf8"))
    except (ValueError, OSError) as error:
        parser.error(f"cannot read report ({type(error).__name__})")
    failures = missing(report, options.revision)
    if failures:
        print("Missing or failed evidence:", ", ".join(failures), file=sys.stderr)
        return 1
    print("All evidence fields present. Review the linked results before release.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
