"""Exercise native library loading, C test modules and compiler interoperability.

The T module lives in the C test interpreter. Running a Lunox chunk in
that process tests the compiler and never counts as a T pass in the Rust VM.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from upstream import RELEASE, SUITE

NATIVE = SUITE.parent / "native"
PROBE = r"""
assert(package.loadlib("libs/lib1.so", "*"))
local one = assert(package.loadlib("libs/lib1.so", "onefunction"))
local a,b = one(false, nil)
assert(a == nil and b == false)
assert(one(1, 1.25) == 1.25)
assert(select(2,one(math.mininteger,math.maxinteger)) == math.mininteger)
local f = assert(package.loadlib("libs/lib11.so","luaopen_lib11"))
assert(f() == "exported")
package.cpath = "libs/?.so"
local m = require "lib2-v2"
assert(x == "lib2-v2" and y == "libs/lib2-v2.so")
local data = "A\0B\255"
assert(m.newstr(data) == data)
local ok,v,w = m.id("test",nil)
assert(ok and v == "test" and w == nil)
assert(not pcall(m.newstr,false))
assert(m.newstr("recovered") == "recovered")
assert(require("lib1.sub").id(42)==42)
print("bridge OK")
"""


def check(args, work, label, marker):
    run = subprocess.run(args, cwd=work, capture_output=True, timeout=180, stdin=subprocess.DEVNULL,
                         env={"LC_ALL": "C", "TZ": "UTC"})
    if run.returncode or run.stdout.splitlines()[-1:] != [marker]:
        raise SystemExit(f"{label} failed (exit {run.returncode}, expected final marker)")
    print(label, "pass", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=RELEASE)
    parser.add_argument("--internal", nargs="+", choices=["api", "memerr", "code"], default=[])
    opts = parser.parse_args()
    bins = opts.bin_dir.resolve()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        shutil.copytree(NATIVE / "libs", work / "libs")
        (work / "libs/P1").mkdir(exist_ok=True)
        shutil.copyfile(SUITE / "attrib.lua", work / "attrib.lua")
        for name, cmd in [
            ("Lua", [NATIVE / "lua", "-E"]),
            ("Lunox", [bins / "lunox", "--allow-files", "--temp-files",
                       f"--native-host={NATIVE / 'lua'}"]),
        ]:
            check(cmd + ["-e", PROBE], work, name + " native calls", b"bridge OK")
            check(cmd + ["-e", "_port=false;_soft=false;debug=nil", "attrib.lua"],
                  work, name + " native attrib.lua", b"OK")
        for name in ["api", "code", "memerr"]:
            source = name + ".lua"
            shutil.copyfile(SUITE / source, work / source)
            cmd = [NATIVE / "testlua", "-E", "-e",
                   "assert(T and T.testC);_port=false;_soft=false;debug=nil;Message=print"]
            marker = b"Ok" if name == "memerr" else b"OK"
            check(cmd + [source], work, "C internal reference " + source, marker)
            if name in opts.internal:
                subprocess.run([bins / "lunoxc", "-o", "chunk", source], cwd=work,
                               check=True, timeout=60)
                check(cmd + ["chunk"], work, "Lunox compiler to C internal " + source, marker)


if __name__ == "__main__":
    main()
