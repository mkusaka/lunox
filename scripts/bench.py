"""Measure paired whole-process timings after differential checks."""
import argparse
import math
import statistics
import subprocess
import time
from pathlib import Path

CASES = {
    "startup": "print(1)",
    "sum": "local n=0 for i=1,50000 do n=n+i end print(n)",
    "table": "local t={} for i=1,10000 do t[i]=i end print(#t,t[9000])",
    "calls": "local function f(x) return x+1 end local n=0 for i=1,10000 do n=f(n) end print(n)",
    "strings": "local s='abc' for i=1,5000 do s=string.reverse(s) end print(s)",
}


def sample(exe, source):
    start = time.perf_counter_ns()
    result = subprocess.run([exe, "-"], input=source.encode(), capture_output=True,
                            timeout=30, check=True)
    return (time.perf_counter_ns() - start) / 1e6, result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=11)
    parser.add_argument(
        "--registers", action="store_true",
        help="dump and reload each workload to exercise binary chunk execution",
    )
    args = parser.parse_args()
    if args.samples < 3:
        parser.error("need at least three samples")
    binaries = [Path("target/reference/lua-5.5.1/src/lua"), Path("target/release/lunox")]
    ratios = []
    print("case,reference_ms,lunox_ms,speedup")
    for name, body in CASES.items():
        timings = [[], []]
        # Keep the oracle independent of the dump/load path. Both timed
        # processes include serialization, validation and startup costs.
        expected = sample(binaries[0], body)[1]
        source = (f"assert(load(string.dump(function() {body} end)))()"
                  if args.registers else body)
        for i in range(args.samples + 1):
            for j in (i % 2, 1 - i % 2):
                elapsed, result = sample(binaries[j], source)
                if result != expected:
                    raise SystemExit(f"result mismatch in {name}")
                if i:
                    timings[j].append(elapsed)
        ref, candidate = map(statistics.median, timings)
        ratios.append(ref / candidate)
        print(f"{name},{ref:.4f},{candidate:.4f},{ratios[-1]:.3f}")
    print(f"geometric mean speedup: {math.prod(ratios)**(1/len(ratios)):.3f}")


if __name__ == "__main__":
    main()
