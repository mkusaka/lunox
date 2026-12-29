"""Require explicit revision-matched evidence before marking a build stable."""
import argparse
import json
import re
import sys
from pathlib import Path

REQUIRED = [
    "language", "stdlib", "bytecode", "cli", "embedding", "official-suite",
    "differential", "property", "fuzz", "mutation", "coverage", "clippy",
    "nextest", "proofs", "assumptions-reviewed", "benchmarks", "memory",
    "gc-pause", "resource-limits", "soak", "platforms", "integration",
    "documentation", "licenses", "upstream-policy", "release-build",
]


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
