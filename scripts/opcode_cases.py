"""Exercise Lua 5.5 extended constants, vararg tables and arithmetic helpers."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from generated import ROOT, invoke


def cases():
    # A 17-bit Bx fits 131072 constants. Start above LOADI's signed range.
    values = b",".join(str(i).encode() for i in range(65537, 65537 + 131073))
    yield "wide", (
        b"local t={" + values + b"}; assert(#t==131073 and t[131072]==196608 "
        b"and t[131073]==196609); print('OK')"
    )
    yield "varargs", b"""
        local function f(...v)
            assert(type(v)=='table' and v.n==3 and v[1]==9 and v[3]==7)
            v[1]=42; v.n=1
            assert(select('#',...)==1 and (...)==42)
        end
        f(9,nil,7); print('OK')
    """
    yield "addition", b"""
        local x=setmetatable({}, {__add=function(a,b) return b end})
        assert(x+x==x and x+2==2 and x+200==200)
        assert(2+x==x and 200+x==x)
        print('OK')
    """


def check_code(chunk, case):
    # Inspect only the main prototype in the pinned 64-bit Lua 5.5 format.
    # Its first line follows the 40-byte header and one upvalue count byte.
    if not chunk.startswith(b"\x1bLua\x55"):
        raise ValueError("expected a Lua 5.5 chunk")
    pos = 41

    def varint():
        nonlocal pos
        result = 0
        while True:
            b = chunk[pos]
            pos += 1
            result = (result << 7) | (b & 127)
            if b < 128:
                return result

    varint()  # first line
    varint()  # last line
    pos += 3  # parameters, flags, stack size
    count = varint()
    start = (pos + 3) & ~3
    ops = bytes(b & 127 for b in chunk[start:start + 4 * count:4])
    # Numeric wire IDs from lopcodes.h. The fallback must immediately follow
    # the corresponding register, immediate, or constant arithmetic opcode.
    required = {
        "wide": {"LOADKX EXTRAARG": (4, 84)},
        "varargs": {"VARARGPREP": (83,)},
        "addition": {
            "ADD MMBIN": (34, 46),
            "ADDI MMBINI": (21, 47),
            "ADDK MMBINK": (22, 48),
        },
    }[case]
    for name, pattern in required.items():
        if bytes(pattern) not in ops:
            raise ValueError(f"missing {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=ROOT / "target/reference/lua-5.5.1/src/lua")
    parser.add_argument("--lunox", type=Path, default=ROOT / "target/release/lunox")
    parser.add_argument("--lunoxc", type=Path, default=ROOT / "target/release/lunoxc")
    parser.add_argument("--lua-setup", type=Path, help="Lua for chunk preparation")
    tools = parser.parse_args()
    tools.lua_setup = tools.lua_setup or tools.lua
    for name, path in vars(tools).items():
        if not path.is_file():
            parser.error(f"missing {name} executable")
        setattr(tools, name, path.resolve())
    if tools.lua.samefile(tools.lunox):
        parser.error("expected two distinct interpreters")
    dump = 'io.write(string.dump(assert(load(io.read("a")))))'
    compilers = (("Lua", tools.lua_setup, "-E", "-e", dump), ("Lunox", tools.lunoxc, "-o", "-"))
    with tempfile.TemporaryDirectory() as cwd:
        for case, source in cases():
            for compiler, exe, *flags in compilers:
                stage = f"{case} / {compiler} compiler"
                try:
                    result = invoke(cwd, exe, source, *flags, timeout=60)
                    if result.returncode or result.stderr:
                        raise ValueError("compilation failed")
                    check_code(result.stdout, case)
                    for name, vm in (("Lua", tools.lua), ("Lunox", tools.lunox)):
                        stage = f"{case} / {compiler} compiler / {name} VM"
                        run = invoke(cwd, vm, result.stdout, timeout=60)
                        if run.returncode or run.stderr or run.stdout != b"OK\n":
                            raise ValueError("execution failed or output differed")
                except (OSError, subprocess.TimeoutExpired, IndexError, ValueError) as err:
                    reason = str(err) if isinstance(err, ValueError) else type(err).__name__
                    raise SystemExit(f"{stage} failed ({reason})") from None
            print(f"PASS {case} with both compilers and both runtimes")


if __name__ == "__main__":
    main()
