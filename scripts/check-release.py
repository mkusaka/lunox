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


def faster(rounds):
    """Compare three matched dynamic rounds separately for each execution mode."""
    cases = {"startup", "sum", "table", "calls", "strings"}
    if not isinstance(rounds, dict) or set(rounds) != {"source", "registers"}:
        return False
    for rows in rounds.values():
        if not isinstance(rows, list) or len(rows) != 3:
            return False
        for row in rows:
            if not isinstance(row, dict) or set(row) != cases:
                return False
            if any(type(value) not in (int, float) or not 0 < value < math.inf
                   for value in row.values()):
                return False
        if median(geometric_mean(row.values()) for row in rows) <= 1:
            return False
        if any(median(row[case] for row in rows) <= 1 for case in cases):
            return False
    return True


def missing(report, sha):
    if not isinstance(report, dict) or not re.fullmatch("[a-f0-9]{40}", sha) or report.get("revision") != sha:
        return ["revision"]
    rows = report.get("checks", {})
    if not isinstance(rows, dict):
        return ["checks"]
    return [name for name in REQUIRED if not (
        isinstance(rows.get(name), dict) and rows[name].get("passed") is True
        and isinstance(rows[name].get("evidence"), str)
        and rows[name]["evidence"].strip()
        and (name not in {"in-process-abi", "vm-refinement"}
             or rows[name].get("open") == [])
        and (name != "matched-dynamic" or faster(rows[name].get("rounds")))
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
