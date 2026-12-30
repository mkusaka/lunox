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


# Keep this group separate so the original five-case geometric mean stays
# comparable. Include a nested identity and a captured counter update.
def leaf(declaration, call, check=""):
    return (f"{declaration} local n=0 for i=1,100000 do n={call} end "
            f"{check} print(n)")


def unpack(proxy):
    # Read across zero. Check holes, cardinality and the final sparse entry
    # without timing construction of a second large table via table.pack.
    source = "setmetatable({}, {__index=data})" if proxy else "data"
    return """
        local data={[-3]=11,[0]=22,[16380]=33}
        local function check(a,b,c,d,...)
            assert(a==11 and b==nil and c==nil and d==22)
            assert(select("#",...)==16380 and select(-1,...)==33)
            return a+d
        end
        local t=""" + source + """
        local n=0
        for i=1,4 do n=n+check(table.unpack(t,-3,16380)) end
        print(n)
    """


IDENTITY = "local function f(x) return x end"
PATH_CASES = {
    "identity": leaf(IDENTITY, "f(i)"),
    "literal": leaf("local function f(x) return 33 end", "f(i)"),
    "duplicate": leaf("local function f(a,a) return a end", "f(n,i)"),
    "increment": leaf("local function f(x) return x+1 end", "f(n)"),
    "nested": leaf(IDENTITY, "f(f(i))"),
    "side_effect": leaf("local c=0 local function f(x) c=c+1 return x end",
                        "f(i)", "assert(c==100000)"),
    "unpack_sparse": unpack(False),
    "unpack_index": unpack(True),
}


def child_cpu_ms():
    import resource
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return 1000 * (usage.ru_utime + usage.ru_stime)


def sample(exe, source):
    start = time.perf_counter_ns()
    result = subprocess.run([exe, "-"], input=source.encode(), capture_output=True,
                            timeout=30, check=True)
    return (time.perf_counter_ns() - start) / 1e6, result.stdout


def main(argv=None, *, wall_ns=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=11)
    parser.add_argument(
        "--registers", action="store_true",
        help="dump and reload each workload to exercise binary chunk execution",
    )
    parser.add_argument(
        "--paths", action="store_true",
        help="measure integer loop and unpack fast paths and fallback cases separately",
    )
    parser.add_argument("--cpu", action="store_true",
                        help="also report child process CPU time on POSIX systems")
    parser.add_argument("--lunox", type=Path, default=Path("target/release/lunox"))
    parser.add_argument("--lua", type=Path, default=Path("target/reference/lua-5.5.1/src/lua"))
    args = parser.parse_args(argv)
    if args.cpu:
        try:
            child_cpu_ms()
        except ImportError:
            parser.error("--cpu requires POSIX resource accounting")
    if args.samples < 3:
        parser.error("need at least three samples")
    binaries = [args.lua, args.lunox]
    ratios = []
    suffix = ",reference_cpu_ms,lunox_cpu_ms" if args.cpu else ""
    print("case,reference_ms,lunox_ms,speedup" + suffix)
    cases = PATH_CASES if args.paths else CASES
    for name, body in cases.items():
        timings = [[], []]
        cpu_times = [[], []]
        # Keep the oracle independent of the dump/load path. Both timed
        # processes include serialization, validation and startup costs.
        expected = sample(binaries[0], body)[1]
        source = (f"assert(load(string.dump(function() {body} end)))()"
                  if args.registers else body)
        for i in range(args.samples + 1):
            for j in (i % 2, 1 - i % 2):
                if args.cpu:
                    cpu_start = child_cpu_ms()
                elapsed, result = sample(binaries[j], source)
                if args.cpu and i:
                    cpu_times[j].append(child_cpu_ms() - cpu_start)
                if result != expected:
                    raise SystemExit(f"result mismatch in {name}")
                if i:
                    timings[j].append(elapsed)
        if wall_ns is not None:
            wall_ns[name] = [[round(ms * 1_000_000) for ms in series] for series in timings]
        ref, candidate = map(statistics.median, timings)
        ratios.append(ref / candidate)
        row = f"{name},{ref:.4f},{candidate:.4f},{ratios[-1]:.3f}"
        if args.cpu:
            row += "".join(f",{statistics.median(ts):.4f}" for ts in cpu_times)
        print(row)
    print(f"geometric mean speedup: {math.prod(ratios)**(1/len(ratios)):.3f}")
    return dict(zip(cases, ratios, strict=True))


if __name__ == "__main__":
    main()
