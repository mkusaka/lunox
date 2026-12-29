"""Compare globals, libraries, searchers and stream metatables with Lua 5.5."""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PROBE = b"""
assert(_VERSION == "Lua 5.5")
local function scan(name, t)
    for key, value in next, t do
        assert(type(key) == "string" or type(key) == "number")
        print(name .. "." .. key, type(value))
    end
end
for _, name in ipairs{"_G","coroutine","debug","io","math","os","package","string","table","utf8"} do
    scan(name, _G[name])
end
scan("@loaded", package.loaded)
scan("@preload", package.preload)
scan("@searchers", package.searchers)
local str = getmetatable("")
assert(str.__index == string)
scan("@string", str)
local file = getmetatable(io.stdout)
assert(file.__name == "FILE*" and file.__gc == file.__close)
scan("@file", file)
scan("@methods", file.__index)
local function stream(s)
    assert(io.type(s) == "file" and getmetatable(s) == file)
    for key, value in next, file.__index do assert(s[key] == value) end
end
stream(io.stdout)
stream(io.stderr)
if io.stdin then stream(io.stdin) end
if io.tmpfile then
    local tmp = assert(io.tmpfile())
    stream(tmp)
    assert(tmp:close() and io.type(tmp) == "closed file")
end
"""

# The CLI has no command handler. A virtual filesystem enables the writable
# operations plus virtual environment access, even without host reads.
COMMANDS = {"io.popen", "os.execute"}
WRITES = {"io.tmpfile", "os.getenv", "os.remove", "os.rename", "os.tmpname"}
READS = {
    "_G.dofile", "_G.loadfile", "io.close", "io.input", "io.lines", "io.open",
    "io.read", "io.stdin", "package.searchpath",
    "@searchers.2", "@searchers.3", "@searchers.4",
}
POLICIES = {
    (): COMMANDS | WRITES | READS,
    ("--allow-files",): COMMANDS | WRITES,
    ("--temp-files",): COMMANDS,
    ("--allow-files", "--temp-files"): COMMANDS,
}


def inventory(executable, flags, cwd):
    proc = subprocess.run(
        [executable, "-E", *flags, "-"], input=PROBE, cwd=cwd,
        capture_output=True, timeout=10, check=False,
    )
    if proc.returncode or proc.stderr:
        raise ValueError(f"probe failed (exit {proc.returncode})")
    entries = {}
    for line in proc.stdout.decode("ascii").splitlines():
        key, kind = line.split("\t")
        if key in entries:
            raise ValueError(f"duplicate key {key}")
        entries[key] = kind
    if entries.get("_G._VERSION") != "string":
        raise ValueError("incomplete probe output")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=ROOT / "target/reference/lua-5.5.1/src/lua")
    parser.add_argument("--lunox", type=Path, default=ROOT / "target/release/lunox")
    args = parser.parse_args()
    failed = False
    with tempfile.TemporaryDirectory() as cwd:
        reference = inventory(args.lua.resolve(), (), cwd)
        for flags, excluded in POLICIES.items():
            label = " ".join(flags) or "default"
            if excluded - reference.keys():
                raise ValueError(f"unknown exclusions {sorted(excluded - reference.keys())}")
            expected = {k: v for k, v in reference.items() if k not in excluded}
            actual = inventory(args.lunox.resolve(), flags, cwd)
            nested = sum(key.startswith("@") for key in actual)
            print(f"{label}: {len(actual) - nested} exports, {nested} nested entries, "
                  f"{len(excluded)} excluded from {len(reference)}")
            for key in sorted(expected.keys() | actual.keys()):
                if expected.get(key) != actual.get(key):
                    print(f"  {key}: expected {expected.get(key, 'absent')}, got {actual.get(key, 'absent')}")
                    failed = True
    return int(failed)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, subprocess.TimeoutExpired, ValueError) as error:
        raise SystemExit(str(error) if isinstance(error, ValueError) else type(error).__name__) from None
