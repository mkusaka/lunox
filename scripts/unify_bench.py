"""Branch-only: compare the tree and register builds within one job."""
import json
from pathlib import Path
from statistics import geometric_mean, median
import subprocess
import time

import bench

ROOT = Path("target/unify")
LUA = Path("target/reference/lua-5.5.1/src/lua")
TREE, REG = ROOT / "tree", ROOT / "register"


def rounds():
    out = {}
    pairs = {"lua/tree": (LUA, TREE), "lua/register": (LUA, REG), "tree/register": (TREE, REG)}
    for i in range(3):
        for name in list(pairs)[:: 1 if i % 2 == 0 else -1]:
            a, b = pairs[name]
            print(f"round {i + 1} {name}", flush=True)
            out.setdefault(name, []).append(
                bench.main(["--samples", "21", "--cpu", "--lua", str(a), "--lunox", str(b)]))
    return out


def floor(samples=101):
    """Wall time of launching each binary, including empty C and Rust mains."""
    runs = {"empty-c": [ROOT / "empty-c"], "empty-rust": [ROOT / "empty-rust"],
            "lua -v": [LUA, "-v"], "tree -v": [TREE, "-v"], "register -v": [REG, "-v"],
            "lua print": [LUA, "-e", "print(1)"], "tree print": [TREE, "-e", "print(1)"],
            "register print": [REG, "-e", "print(1)"]}
    times = {name: [] for name in runs}
    for i in range(samples):
        for name in list(runs)[:: 1 if i % 2 == 0 else -1]:
            start = time.perf_counter_ns()
            subprocess.run(runs[name], stdin=subprocess.DEVNULL, capture_output=True, check=True)
            times[name].append(time.perf_counter_ns() - start)
    return {name: round(median(ts) / 1000, 1) for name, ts in times.items()}


results = rounds()
for name, rows in results.items():
    cases = {case: [round(row[case], 4) for row in rows] for case in rows[0]}
    geo = median(geometric_mean(row.values()) for row in rows)
    print("SUMMARY", name, "geo", round(geo, 4), json.dumps(cases))
print("FLOOR_US", json.dumps(floor()))
