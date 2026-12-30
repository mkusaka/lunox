"""Capture all standard dynamic rounds after CI verifies the ELF dependencies."""
import json
import os
from pathlib import Path

import bench
import qualify


def measure():
    rounds = {"source": [], "registers": []}
    args = ["--samples", "21", "--cpu"]
    for i in range(3):
        print(f"Matched dynamic dependencies, round {i + 1}")
        print("Source execution")
        rounds["source"].append(bench.main(args))
        print("Dump and reload")
        rounds["registers"].append(bench.main([*args, "--registers"]))
    return rounds


if __name__ == "__main__":
    import profile_cli
    reference = Path("target/reference/lua-5.5.1/src/lua")
    profile_cli.verify(Path("target/release/lunox"), profile_cli.dependencies(reference))
    results = measure()
    report = {"revision": os.environ["GITHUB_SHA"],
              "run_id": int(os.environ["GITHUB_RUN_ID"]),
              "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
              "rounds": results,
              "passed": qualify.gate["faster"](results)}
    print("Matched dynamic evidence " + json.dumps(report, allow_nan=False))
    for gap in qualify.gate["performance_gaps"](results):
        print(f"::warning::Dynamic performance target remains open for {gap}")

    # Keep diagnostic launches out of the qualification rounds and result.
    import launch
    launch.report()
