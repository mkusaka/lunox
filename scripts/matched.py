"""Capture all standard dynamic rounds after CI verifies the ELF dependencies."""
import json
import os
from pathlib import Path

import bench
import qualify


def measure(wall_ns):
    rounds = {"source": [], "registers": []}
    args = ["--samples", "21", "--cpu"]
    for i in range(3):
        print(f"Matched dynamic dependencies, round {i + 1}")
        for mode, flags in (("source", []), ("registers", ["--registers"])):
            print("Source execution" if mode == "source" else "Dump and reload")
            samples = {}
            rounds[mode].append(bench.main([*args, *flags], wall_ns=samples))
            wall_ns[mode].append(samples)
    return rounds


if __name__ == "__main__":
    import profile_cli
    reference = Path("target/reference/lua-5.5.1/src/lua")
    profile_cli.verify(Path("target/release/lunox"), profile_cli.dependencies(reference))
    wall_ns = {"source": [], "registers": []}
    results = measure(wall_ns)
    if not qualify.gate["reproduces"](results, wall_ns):
        raise SystemExit("invalid matched timing evidence")
    report = {"revision": os.environ["GITHUB_SHA"],
              "run_id": int(os.environ["GITHUB_RUN_ID"]),
              "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
              "rounds": results,
              "wall_ns": wall_ns,
              "passed": qualify.gate["faster"](results)}
    print("Matched dynamic evidence " + json.dumps(report, allow_nan=False, separators=(",", ":")))
    for gap in qualify.gate["performance_gaps"](results):
        print(f"::warning::Dynamic performance target remains open for {gap}")

    # Keep diagnostic launches out of the qualification rounds and result.
    import launch
    launch.report()
