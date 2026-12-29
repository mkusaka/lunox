"""Run the pinned Lua 5.5.1 main.lua using stock Lua as the Unix test driver.

This is an opt-in host integration test. The upstream driver invokes a shell,
starts child processes and tests SIGINT. Lunox receives file access for its
private working directory and Lua startup variables. Pass --native-dir to
include the official native libraries via a separate trusted Lua executable.
No command callback is installed in Lunox.
Failures, including unavailable platform capabilities, are fatal.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile

from upstream import LUA, RELEASE, SUITE


DRIVER_SHA256 = "844d13f96bdbf03a554b8b466fdf21aeac2bcddb907ad2b971814c994898d457"

# main.lua obtains the target executable from the lowest index in arg.
# Keep the driver's temporary files in its private directory even when
# libc tmpnam ignores TMPDIR. No source line or assertion is changed.
PRELUDE = """
io.stdout:setvbuf("no")
arg = {[0] = './lunox'}
local serial = 0
os.tmpname = function()
    serial = serial + 1
    return 'fixture' .. serial
end
"""


# Match the program name visible to the stock driver even when invoking
# an interpreter installed in a path with spaces or shell metacharacters.
LAUNCHER = """#!/usr/bin/env python3
import os, sys
# The final upstream interrupt test intentionally runs a quadratic search.
options = ["--allow-env", "--allow-files", "--allow-writes", "--pattern-work=100000000000"]
if os.path.isfile("native-lua"):
    options.append("--native-host=" + os.path.abspath("native-lua"))
os.execv("./interpreter", ["./lunox", *options, *sys.argv[1:]])
"""


def run(binary, timeout, native):
    source = (SUITE / "main.lua").read_bytes()
    if hashlib.sha256(source).hexdigest() != DRIVER_SHA256:
        raise ValueError("unexpected main.lua digest")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "main.lua").write_bytes(source)
        (work / "interpreter").symlink_to(binary.resolve(strict=True))
        launcher = work / "lunox"
        if native:
            (work / "native-lua").symlink_to((native / "lua").resolve(strict=True))
            (work / "libs").mkdir()
            for name in ("lib1.so", "lib11.so", "lib2-v2.so"):
                shutil.copyfile(native / "libs" / name, work / "libs" / name)
        launcher.write_text(LAUNCHER)
        launcher.chmod(0o700)
        # Do not interpolate paths or inherit Lua startup code, loader paths
        # or shell options. All child processes belong to a fresh session.
        # The generic build of Lua does not support io.popen. The native
        # reference is stock Unix Lua, suitable for the final Ctrl-C tests.
        lua = (native / "lua").resolve(strict=True) if native else LUA
        with subprocess.Popen(
            [lua, "-E", "-e", PRELUDE, "main.lua"], cwd=work,
            env={"PATH": os.defpath, "LC_ALL": "C", "TZ": "UTC", "HOME": tmp},
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            start_new_session=True,
        ) as driver:
            try:
                stdout, stderr = driver.communicate(timeout=timeout)
            except subprocess.TimeoutExpired as err:
                if b"testing Ctrl C" in (err.stdout or b""):
                    return "timed out during Ctrl-C tests"
                raise
            finally:
                # main.lua can leave an infinite loop behind on failure.
                try:
                    os.killpg(driver.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            if driver.returncode == 0 and stdout.splitlines()[-1:] == [b"OK"]:
                return "pass"
            # Do not print arbitrary script output or local filenames.
            lines = re.findall(rb"main\.lua:(\d+):", stderr)
            location = " -> ".join(dict.fromkeys(s.decode() for s in lines))
            message = f"failed at main.lua:{location}" if location else "failed without final OK"
            if b"module 'lib2-v2' not found" in stderr:
                message += " (native test module lib2-v2 unavailable)"
            return message


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lunox", type=Path, default=RELEASE / "lunox")
    parser.add_argument("--native-dir", type=Path, help="trusted reference build with lua and libs/")
    parser.add_argument("--timeout", type=int, default=90)
    args = parser.parse_args()
    if os.name != "posix" or args.timeout <= 0:
        parser.error("requires Unix and a positive timeout")
    if not LUA.is_file() or not (SUITE / "main.lua").is_file() or not args.lunox.is_file():
        parser.error("run bash scripts/reference.sh and build Lunox first")
    try:
        result = run(args.lunox, args.timeout, args.native_dir)
    except subprocess.TimeoutExpired:
        result = "timed out"
    except ValueError as err:
        result = str(err)
    except OSError as err:
        result = f"host error ({err.errno})"
    print(f"Standalone main.lua: {result}")
    return int(result != "pass")


if __name__ == "__main__":
    raise SystemExit(main())
