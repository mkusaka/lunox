"""Run portable official tests independently under source and dump/load execution."""
import argparse
import shutil
import tempfile
from pathlib import Path

from upstream import LUA, RELEASE, ROOT, SUITE, invoke

TESTS = ("attrib bitwise calls closure constructs coroutine cstack db errors events gc "
         "gengc goto literals locals math nextvar pm sort strings tpack utf8 vararg verybig").split()
PRELUDE = "_U=true;_soft=true;_port=true;_nomsg=true;function Message() end;"
LOAD = "local f=assert(loadfile('{}')); assert(load(string.dump(f,{})))()"


def run(binary, mode, name, *, reference=False):
    # Keep independent work trees even when one engine leaves files behind.
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp) / "tests"
        shutil.copytree(SUITE, work)
        script = name + ".lua"
        cmd = [binary, "-E" if reference else "--allow-files", "-e", PRELUDE]
        if mode == "source":
            cmd.append(script)
        else:
            cmd[-1] += LOAD.format(script, str(mode == "stripped").lower())
        status = invoke(cmd, work)
        return (status.replace(temp, "<tmp>").replace(str(binary), binary.name)
                .replace(str(ROOT), "<workspace>"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lunox", type=Path, default=RELEASE / "lunox")
    parser.add_argument("--mode", choices=["source", "dump", "stripped", "all"], default="all")
    parser.add_argument("--compare-reference", action="store_true",
                        help="Run the same cases with Lua 5.5.1. Only joint successes pass.")
    parser.add_argument("tests", nargs="*")
    opts = parser.parse_args()
    names = opts.tests or TESTS
    if not set(names).issubset(TESTS) or len(set(names)) != len(names):
        parser.error("choose distinct tests from " + " ".join(TESTS))
    binary = opts.lunox.resolve()
    if not binary.is_file() or not (SUITE / "all.lua").is_file():
        parser.error("build Lunox and run scripts/reference.sh first")
    if opts.compare_reference and not LUA.is_file():
        parser.error("build the reference Lua binary with scripts/reference.sh first")
    runs = passed = both_failed = lunox_only = reference_only = 0
    for mode in (["source", "dump", "stripped"] if opts.mode == "all" else [opts.mode]):
        for name in names:
            status = run(binary, mode, name)
            runs += 1
            if not opts.compare_reference:
                print(mode, name, status, flush=True)
                passed += status == "pass"
                continue
            reference = run(LUA, mode, name, reference=True)
            if status == reference == "pass":
                passed += 1
                print(mode, name, "pass", flush=True)
                continue
            # A stripped test may need debug metadata that neither engine
            # has. Shared failures provide no evidence of compatibility.
            if status == "pass":
                reference_only += 1
            elif reference == "pass":
                lunox_only += 1
            else:
                both_failed += 1
            print(mode, name, f"Lunox [{status}] Lua [{reference}]", flush=True)
    print(f"Passed {passed}/{runs} portable cases")
    if opts.compare_reference:
        print(f"Failures on Lunox only {lunox_only}, Lua only {reference_only}, both {both_failed}")
    return int(passed != runs)


if __name__ == "__main__":
    raise SystemExit(main())
