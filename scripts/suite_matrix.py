"""Run portable official tests independently under source and dump/load execution."""
import argparse
import shutil
import tempfile
from pathlib import Path

from upstream import RELEASE, SUITE, invoke

TESTS = ("attrib bitwise calls closure constructs coroutine cstack db errors events gc "
         "gengc goto literals locals math nextvar pm sort strings tpack utf8 vararg verybig").split()
PRELUDE = "_U=true;_soft=true;_port=true;_nomsg=true;function Message() end;"
LOAD = "local f=assert(loadfile('{}')); assert(load(string.dump(f,{})))()"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lunox", type=Path, default=RELEASE / "lunox")
    parser.add_argument("--mode", choices=["source", "dump", "stripped", "all"], default="all")
    parser.add_argument("tests", nargs="*")
    opts = parser.parse_args()
    names = opts.tests or TESTS
    if not set(names).issubset(TESTS) or len(set(names)) != len(names):
        parser.error("choose distinct tests from " + " ".join(TESTS))
    binary = opts.lunox.resolve()
    if not binary.is_file() or not (SUITE / "all.lua").is_file():
        parser.error("build Lunox and run scripts/reference.sh first")
    runs = passed = 0
    for mode in (["source", "dump", "stripped"] if opts.mode == "all" else [opts.mode]):
        for name in names:
            with tempfile.TemporaryDirectory() as temp:
                work = Path(temp) / "tests"
                shutil.copytree(SUITE, work)
                script = name + ".lua"
                cmd = [binary, "--allow-files", "-e", PRELUDE]
                if mode == "source":
                    cmd.append(script)
                else:
                    cmd[-1] += LOAD.format(script, str(mode == "stripped").lower())
                status = invoke(cmd, work)
                print(mode, name, status.replace(temp, "<tmp>"), flush=True)
                runs += 1
                passed += status == "pass"
    print(f"Executed {passed}/{runs} portable cases")
    return int(passed != runs)


if __name__ == "__main__":
    raise SystemExit(main())
