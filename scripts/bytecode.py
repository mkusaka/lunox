"""Check Lua 5.5.1 interoperability in both directions using release binaries.

Run after scripts/reference.sh, the release build, and building the roundtrip
example in release mode. Work in a fresh directory with relative source names
so debug records contain only the stable test name.
"""

import argparse
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
REFERENCE = ROOT / "target/reference/lua-5.5.1/src"
RELEASE = ROOT / "target/release"
LUA = REFERENCE / "lua"
LUAC = REFERENCE / "luac"

# Exercise the standalone codec even for programs with no Lunox VM support.
CODEC_CASES = {
    "nested": b"""
        local function outer(s)
            return function()
                local function inner() return s, "same string" end
                return inner()
            end
        end
        print(outer("same string")())
    """,
    "large_constants": (
        b"print(0x8000000000000000, 0x7fffffffffffffff, 1.25, "
        b"'a\\0b', '" + b"x" * 200 + b"')"
    ),
    "line_records": b"local x=0\n" + b"x=x+1\n" * 260 + b"\n" * 200 + b"print(x)",
}


COMPILER_CASES = {
    "captured-index-suspension": (ROOT / "tests/lua/captured-index-suspension.lua").read_bytes(),
    "number": b"print(1 + 2)",
    "message": b"print('hello')",
    "sum": b"local n=0; for i=1,5 do n=n+i end print(n)",
    "branch": b"if 2<3 then print('ok') end",
    "array": b"local t={1,2}; print(t[1])",
    "geti-metamethod-reply": (ROOT / "tests/lua/geti-metamethod-reply.lua").read_bytes(),
    "lowering-generic-for": (ROOT / "tests/lua/lowering-generic-for.lua").read_bytes(),
    "lowering-aliased-assign": (ROOT / "tests/lua/lowering-aliased-assign.lua").read_bytes(),
    "lowering-aliased-close": (ROOT / "tests/lua/lowering-aliased-close.lua").read_bytes(),
    "yielding-comparisons": (ROOT / "tests/lua/yielding-comparisons.lua").read_bytes(),
    "unary-metamethod-errors": (ROOT / "tests/lua/unary-metamethod-errors.lua").read_bytes(),
}
VM_CASES = {
    "concat-edit-error-recovery": (ROOT / "tests/lua/concat-edit-error-recovery.lua").read_bytes(),
    "dispatch-yield-close": (ROOT / "tests/lua/dispatch-yield-close.lua").read_bytes(),
    **COMPILER_CASES,
    "ipairs-callback-depth": (ROOT / "tests/lua/ipairs-callback-depth.lua").read_bytes(),
    "ipairs-callback-slot-gc": (ROOT / "tests/lua/ipairs-callback-slot-gc.lua").read_bytes(),
    "ipairs-late-return-hook": (ROOT / "tests/lua/ipairs-late-return-hook.lua").read_bytes(),
    "insert-callback-slot-gc": (ROOT / "tests/lua/insert-callback-slot-gc.lua").read_bytes(),
    "math-callback-depth": (ROOT / "tests/lua/math-callback-depth.lua").read_bytes(),
    "native-tail-count": (ROOT / "tests/lua/native-tail-count.lua").read_bytes(),
    "native-tail-departure": (ROOT / "tests/lua/native-tail-departure.lua").read_bytes(),
    "library-protected-close-depth": (ROOT / "tests/lua/library-protected-close-depth.lua").read_bytes(),
    "library-resumed-close-depth": (ROOT / "tests/lua/library-resumed-close-depth.lua").read_bytes(),
    "pairs-return-hook-resume": (ROOT / "tests/lua/pairs-return-hook-resume.lua").read_bytes(),
    "closure": b"local n=20; local function f(x) return n+x end print(f(22))",
    "library": b"print(string.sub('abcdef', 2, 4))",
}


def invoke(cwd, executable, *args, data=b""):
    result = subprocess.run(
        [executable, *args],
        input=data,
        cwd=cwd,
        env={**os.environ, "LUA_INIT": "", "LUA_INIT_5_5": "", "LC_ALL": "C"},
        capture_output=True,
        timeout=10,
        check=False,
    )
    if result.returncode != 0:
        raise ValueError(f"{executable.name} exited with status {result.returncode}")
    return result.stdout


def require_equal(actual, expected, stage):
    if actual != expected:
        raise ValueError(f"{stage} differs ({len(actual)} vs {len(expected)} bytes)")


def run_case(cwd, name, program, tools):
    source = cwd / "case.lua"
    source.write_bytes(program)
    expected = invoke(cwd, tools.lua if name in VM_CASES else tools.lua_setup, "-E", source.name)
    if not expected:
        raise ValueError("reference program produced no output")
    dest = cwd / "reference.luac"
    for flags in ([], ["-s"]):
        invoke(cwd, tools.luac, *flags, "-o", dest.name, source.name)
        reference = dest.read_bytes()
        if not flags:
            stripped = invoke(cwd, tools.codec, "--strip", data=reference)
        if not reference.startswith(b"\x1bLua\x55"):
            raise ValueError("missing Lua 5.5 chunk signature")
        encoded = invoke(cwd, tools.codec, data=reference)
        require_equal(encoded, reference, "binary round trip")
        output = invoke(cwd, tools.lua_setup, "-E", "-", data=encoded)
        require_equal(output, expected, "Lua execution after round trip")
        # Skip the standard header and top-level upvalue byte. A
        # multiple of four extra groups preserves instruction alignment.
        padded = reference[:41] + b"\x80" * 16 + reference[41:]
        require_equal(invoke(cwd, tools.lua_setup, "-E", "-", data=padded), expected,
                      "Lua zero-padded line number")
        require_equal(invoke(cwd, tools.codec, data=padded), reference,
                      "canonicalize padded line number")
        if name in VM_CASES:
            output = invoke(cwd, tools.codec, "--run", data=reference)
            require_equal(output, expected, "Lunox execution of luac output")
    require_equal(stripped, reference, "debug stripping")
    if name in COMPILER_CASES:
        dest = cwd / "generated.luac"
        for flags in ([], ["-s"]):
            invoke(cwd, tools.lunoxc, *flags, "-o", dest.name, source.name)
            generated = dest.read_bytes()
            if not generated.startswith(b"\x1bLua\x55"):
                raise ValueError("lunoxc did not emit a Lua 5.5 chunk")
            output = invoke(cwd, tools.lua_setup, "-E", dest.name)
            require_equal(output, expected, "Lua execution of lunoxc output")
            output = invoke(cwd, tools.codec, "--run", data=generated)
            require_equal(output, expected, "Lunox execution of lunoxc output")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=LUA)
    parser.add_argument("--luac", type=Path, default=LUAC)
    parser.add_argument("--lua-setup", type=Path, help="Lua for reference-only execution checks")
    parser.add_argument("--codec", type=Path, default=RELEASE / "examples/roundtrip")
    parser.add_argument("--lunoxc", type=Path, default=RELEASE / "lunoxc")
    tools = parser.parse_args()
    tools.lua = tools.lua.resolve()
    tools.luac = tools.luac.resolve()
    tools.lua_setup = (tools.lua_setup or tools.lua).resolve()
    tools.codec = tools.codec.resolve()
    tools.lunoxc = tools.lunoxc.resolve()
    for exe in [tools.lua, tools.luac, tools.lua_setup, tools.lunoxc, tools.codec]:
        if not exe.is_file():
            print(f"missing {exe.name} executable", file=sys.stderr)
            return 1
    cases = CODEC_CASES | VM_CASES | COMPILER_CASES
    failures = 0
    for name, source in cases.items():
        try:
            with tempfile.TemporaryDirectory() as tmp:
                run_case(Path(tmp), name, source, tools)
        except (ValueError, OSError, subprocess.TimeoutExpired) as error:
            message = str(error) if isinstance(error, ValueError) else type(error).__name__
            print(f"FAIL {name}: {message}", file=sys.stderr)
            failures += 1
    print(f"Bytecode interoperability: {len(cases) - failures}/{len(cases)} passed")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
