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


def faster(rounds):
    return not performance_gaps(rounds)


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
        and (name not in {"in-process-abi", "vm-refinement", "matched-dynamic"}
             or rows[name].get("revision") == sha)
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
