"""Compare whole-process compilation time and stripped chunk size.

Use only trusted upstream fixtures. Both engines read the same bytes from
stdin and write the binary to stdout. Neither executes the input program.
"""
import argparse
import statistics
import subprocess
import time
from pathlib import Path

from upstream import LUA, RELEASE, SUITE


def measure(command, source):
    start = time.perf_counter_ns()
    chunk = subprocess.run(command, input=source, capture_output=True,
                           timeout=30, check=True).stdout
    return (time.perf_counter_ns() - start) / 1e6, chunk


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--lunoxc", type=Path, default=RELEASE / "lunoxc")
    opts = parser.parse_args()
    if opts.samples < 3:
        parser.error("use at least three measured samples")
    if not opts.lunoxc.is_file() or not LUA.is_file():
        parser.error("build lunoxc and run scripts/reference.sh first")
    commands = [
        [LUA, "-E", "-e", 'io.write(string.dump(assert(loadfile(nil,"t")),true))'],
        [opts.lunoxc, "-s", "-o", "-", "-"],
    ]
    validate = [LUA, "-E", "-e", 'assert(loadfile(nil, "b"))']
    print("case,source_bytes,lua_ms,lunox_ms,lua_bytes,lunox_bytes")
    for name in ("all", "sort", "calls", "strings", "locals"):
        source = (SUITE / f"{name}.lua").read_bytes()
        times = [[], []]
        sizes = [0, 0]
        for i in range(opts.samples + 1):
            for j in (i % 2, 1 - i % 2):
                elapsed, data = measure(commands[j], source)
                if not i:
                    # Verify a warmup sample outside the timed region.
                    subprocess.run(validate, input=data, check=True, timeout=30)
                    sizes[j] = len(data)
                else:
                    if sizes[j] != len(data):
                        raise SystemExit(f"unstable output size in {name}")
                    times[j].append(elapsed)
        ref, candidate = map(statistics.median, times)
        print(f"{name},{len(source)},{ref:.4f},{candidate:.4f},{sizes[0]},{sizes[1]}")


if __name__ == "__main__":
    main()
