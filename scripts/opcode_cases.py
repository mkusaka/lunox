"""Compare Lua 5.5 opcode encodings and edited native tail trailers."""

import argparse
from itertools import product
from pathlib import Path
import re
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


OPERATORS = "+ - * / % ^ // & | ~ << >> < <= > >= == ~= ..".split()


def checked(cwd, exe, data, *flags):
    run = invoke(cwd, exe, data, *flags, timeout=60)
    if run.returncode or run.stderr:
        raise ValueError(f"{exe.name}: {run.stderr.decode(errors='replace').strip()}")
    return run.stdout


def listings(cwd, luac, chunk):
    # Use one disassembler for both chunk formats, including line records,
    # operand fields and the K bit. Ignore only return scaffolding.
    listing = checked(cwd, luac, chunk, "-l", "-p").decode()
    return [
        [(line, op, fields.strip()) for line, op, fields in re.findall(
            r"^\s*\d+\s+\[(\d+)\]\s+(\w+)\s*([^;\n]*)", body, re.M
        ) if not op.startswith("RETURN")]
        for body in listing.split("\nfunction <")[1:]
    ]


def compare_listings(cwd, tools, compilers, source, expressions):
    reference, candidate = [checked(cwd, exe, source, *flags) for _, exe, *flags in compilers]
    expected, actual = [listings(cwd, tools.luac, chunk) for chunk in (reference, candidate)]
    if len(expected) != len(expressions) or len(actual) != len(expressions):
        raise ValueError("unexpected listing function count")
    for expr, want, got in zip(expressions, expected, actual, strict=True):
        if want != got:
            raise ValueError(f"{expr!r}: reference {want}, Lunox {got}")
    return reference, candidate


def check_binary_lines(cwd, tools, compilers):
    literals = ("3", "128", "129", "3.0", "1.5", '"k"', "true")
    operands = [("x", "y"), *((v, "x") for v in literals), *(("x", v) for v in literals)]
    breaks = ((" ", " "), ("\n", " "), (" ", "\n"), ("\n", "\n"))
    expressions = [f"{a}{before}{op}{after}{b}" for op in OPERATORS for a, b in operands for before, after in breaks]
    # Only these child functions are listed below. Argument errors map to
    # a line number here, independently of VM-specific diagnostic wording.
    bodies = ",\n".join(f"function(x,y)\n return {expr}\nend" for expr in expressions)
    source = ("local functions = {\n" + bodies + "\n}\n"
              "for _, f in ipairs(functions) do\n"
              " local ok, err = pcall(f, {}, {})\n"
              " print(ok and 'ok' or assert(err:match(':(%d+):')))\n"
              "end\n").encode()

    reference, candidate = compare_listings(cwd, tools, compilers, source, expressions)
    lines = checked(cwd, tools.lua, source).splitlines()
    if len(lines) != len(expressions):
        raise ValueError("unexpected binary line matrix result count")
    for vm, data in ((tools.lunox, source), (tools.lunox, reference),
                     (tools.lua, candidate), (tools.lunox, candidate)):
        for expr, want, got in zip(expressions, lines, checked(cwd, vm, data).splitlines(), strict=True):
            if want != got:
                raise ValueError(f"{expr!r}: {vm.name} reported line {got!r}, expected {want!r}")
    print(f"PASS {len(expressions)} binary instruction and error line cases")


def check_left_literals(cwd, tools, compilers):
    literals = ("3", "129", "1000", "3.0", "1.5", '"k"')
    matrix = [f"{a} {op} {b}" for a in literals for op in OPERATORS for b in ("x", "x[1]")]
    wide_params = "x,y," + ",".join(f"p{i}" for i in range(198))

    def body(params, expr, pad):
        value = expr if pad is None else f"y({'false,' * pad}{expr})"
        return f"function({params})\n return {value}\nend"

    def source(params, expressions, pad):
        return ("return {\n" + ",\n".join(body(params, e, pad) for e in expressions) + "\n}").encode()

    # Lua permits at most 200 lexical locals. Put the expression at register
    # 250 using the callee and 49 previous arguments; at 254, only one slot is left.
    fits_at_254 = ["3 + x[1]", "3 << x[1]", "3.0 < x[1]", '"k" == x[1]']
    for params, expressions, pad in (("x,y", matrix, None), (wide_params, matrix, 49), (wide_params, fits_at_254, 53)):
        compare_listings(cwd, tools, compilers, source(params, expressions, pad), expressions)

    # A failed short-K selection must not change when the left operand is
    # committed. EQ retains a numeral, but spills a string at infix.
    full_pool = ["1000 + x[1]", "1000 == x[1]", '"k" == x[1]']
    prefix = " ".join(f'y("k{i}");' for i in range(260))
    pool_source = ("return {\n" + ",\n".join(
        f"function(x,y)\n {prefix}\n return {e}\nend" for e in full_pool
    ) + "\n}").encode()
    compare_listings(cwd, tools, compilers, pool_source, full_pool)

    too_many_locals = "return function() local " + ",".join(f"v{i}" for i in range(250)) + "; return 3-v0 end"
    for name, exe, *flags in compilers:
        for data, reason in (
            (too_many_locals.encode(), b"too many local variables (limit is 200)"),
            (source(wide_params, ["1000 - x[1]"], 53), b"registers (limit is 255)"),
            (source(wide_params, ['"k" .. x[1]'], 53), b"registers (limit is 255)"),
        ):
            run = invoke(cwd, exe, data, *flags, timeout=60)
            # Lua diagnoses the register limit while parsing. Lunox may
            # instead reach its checked register allocation in lowering.
            late_limit = (name == "Lunox" and reason.startswith(b"registers")
                          and b"bytecode operand overflow" in run.stderr)
            if not run.returncode or (reason not in run.stderr and not late_limit):
                raise ValueError(f"{name} did not report {reason.decode()}: {run.stderr.decode(errors='replace')}")
    total = 2 * len(matrix) + len(fits_at_254) + len(full_pool)
    print(f"PASS {total} left literal instruction cases and register limits")


def check_index_immediates(cwd, tools, compilers):
    comparisons = ("<", "<=", ">", ">=", "==", "~=")
    numbers = ("3", "(3.0)", "(1+2)", "128")
    expressions = [
        f"x[1]{before}{op}{after}{number}"
        for op in comparisons
        for number in numbers
        for before, after in ((" ", " "), ("\n", "\n"))
    ]
    params = "x,y," + ",".join(f"p{i}" for i in range(198))
    # One slot remains at register 254, which must hold the indexed operand.
    args = "false," * 53
    bodies = [
        f"function({params})\n return y({args}{expr})\nend"
        for expr in expressions
    ]
    source = ("return {\n" + ",\n".join(bodies) + "\n}").encode()
    compare_listings(cwd, tools, compilers, source, expressions)
    print(f"PASS {len(expressions)} indexed comparisons with small right literals")


def check_index_pool(cwd, tools, compilers):
    expressions = [
        "x[1] == (129)", "x[1] ~= (129)", "x[1] == 'short'", "x[1] ~= 'short'",
        "x[1] == nil", "x[1] ~= false", "x[1] == (true)", "x[1] == ('short')",
    ]
    params = "x,y," + ",".join(f"p{i}" for i in range(198))
    # The short pool fits at 254. A full pool falls back to a second
    # register, which fits at 253 but cannot fit at 254.
    prefix = " ".join(f'y("k{i}");' for i in range(260))

    def source(setup, pad):
        args = "false," * pad
        bodies = [
            f"function({params})\n {setup}\n return y({args}{expr})\nend"
            for expr in expressions
        ]
        return ("return {\n" + ",\n".join(bodies) + "\n}").encode()

    compare_listings(cwd, tools, compilers, source("", 53), expressions)
    compare_listings(cwd, tools, compilers, source(prefix, 52), expressions)
    for name, exe, *flags in compilers:
        run = invoke(cwd, exe, source(prefix, 53), *flags, timeout=60)
        late_limit = name == "Lunox" and b"bytecode operand overflow" in run.stderr
        if not run.returncode or (b"registers (limit is 255)" not in run.stderr and not late_limit):
            raise ValueError(f"{name} accepted a full-pool indexed comparison without a register")
    print(f"PASS {2 * len(expressions)} indexed equality pool cases and register limits")


def check_tail_trailers(cwd, tools, compilers):
    matrix = list(product(range(1, 6), range(1, 8), ('return', 'yield', 'error'), range(1, 4)))
    rows = ',\n'.join(f'{{{trailer},{target},"{mode}",{receiver}}}'
                       for trailer, target, mode, receiver in matrix)
    source = ('local matrix = {\n' + rows + '\n}\n').encode() + b"""
local pack, unpack = table.pack, table.unpack
local function word(op, a, b, c) return string.pack('<I4', op | a << 7 | b << 16 | (c or 0) << 24) end
local function patch(fn, old, new)
    local data = string.dump(fn, true)
    local pc = assert(data:find(old, 1, true), 'missing tail patch site')
    assert(not data:find(old, pc + 1, true), 'ambiguous tail patch site')
    return assert(load(data:sub(1, pc - 1) .. new .. data:sub(pc + #old), '@tail-matrix', 'b'))
end
local function ret(f, a, b) local prefix = 5; return f(a, b) end
local function call(use, f, a, b) local v = use(f(a, b)); return v end
local function list(f, a, b) return {5, f(a, b)} end
local function vararg(f, a, ...) local prefix = 5; return f(a, ...) end
local function consume(...) return pack(...) end
local entries = {
    patch(ret, word(70, 4, 0), word(70, 4, 0)),
    patch(ret, word(70, 4, 0), word(70, 3, 0)),
    patch(call, word(68, 5, 3), word(69, 5, 3)),
    patch(list, word(68, 5, 3), word(69, 5, 3)),
    patch(vararg, word(70, 4, 0, 3), word(70, 3, 0, 3)),
}
local function callback(mode)
    return function()
        if mode == 'error' then error('matrix error', 0) end
        if mode == 'yield' then return coroutine.yield('stop') end
        return 7, nil, 9
    end
end
local function target(kind, mode)
    local body = callback(mode)
    if kind == 1 then
        if mode == 'return' then return pack(table.unpack, pack(7, nil, 9), 1) end
        if mode == 'yield' then return pack(coroutine.yield, 'stop') end
        return pack(error, 'matrix error', 0)
    elseif kind == 2 then
        if mode == 'return' then return pack(setmetatable({v = 7}, {__call = rawget}), 'v') end
        if mode == 'yield' then return pack(setmetatable({}, {__call = coroutine.yield}), 'stop') end
        return pack(setmetatable({}, {__call = table.unpack}), 'invalid index')
    elseif kind == 3 then return pack(body)
    elseif kind == 4 then return pack(setmetatable({}, {__call = body}))
    elseif kind == 5 then return pack(pcall, body)
    elseif kind == 6 then return pack(xpcall, body, function(e) return 'caught:' .. e end)
    else return pack(coroutine.wrap(body)) end
end
local function show(v)
    if type(v) == 'table' then
        local parts = {}
        for i = 1, v.n or 7 do parts[i] = show(v[i]) end
        return '{' .. table.concat(parts, ',') .. '}'
    end
    -- The driver has a different source label when compiled via load().
    if type(v) == 'string' then return (v:gsub('^.-:%d+: ', '')) end
    return tostring(v)
end
for _, row in ipairs(matrix) do
    local trailer, kind, mode, receiver = unpack(row)
    local entry, args = entries[trailer], target(kind, mode)
    if trailer == 3 then table.insert(args, 1, consume); args.n = args.n + 1 end
    local function protected(...) return pcall(entry, ...) end
    local function lua(...) local r = pack(entry(...)); return 'lua', unpack(r, 1, r.n) end
    local co = coroutine.create(({entry, protected, lua})[receiver])
    local function resume(...)
        local result = pack(coroutine.resume(co, ...))
        local parts = {coroutine.status(co), tostring(result.n)}
        for i = 1, result.n do parts[#parts+1] = show(result[i]) end
        return table.concat(parts, '|')
    end
    local outcome = resume(unpack(args, 1, args.n))
    if coroutine.status(co) == 'suspended' then outcome = outcome .. '/' .. resume(7, nil, 9) end
    assert(coroutine.status(co) == 'dead')
    print(trailer, kind, mode, receiver, outcome)
end
"""
    expected = checked(cwd, tools.lua, source).splitlines()
    if len(expected) != len(matrix):
        raise ValueError('unexpected native tail matrix result count')
    for compiler, exe, *flags in compilers:
        chunk = checked(cwd, exe, source, *flags)
        for vm in (tools.lua, tools.lunox):
            actual = checked(cwd, vm, chunk).splitlines()
            for want, got in zip(expected, actual, strict=True):
                if want != got:
                    raise ValueError(f'{compiler} chunk / {vm.name}: {got!r}, expected {want!r}')
    print(f'PASS {len(matrix)} edited native tail cases with both compilers and both runtimes')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=ROOT / "target/reference/lua-5.5.1/src/lua")
    parser.add_argument("--lunox", type=Path, default=ROOT / "target/release/lunox")
    parser.add_argument("--lunoxc", type=Path, default=ROOT / "target/release/lunoxc")
    parser.add_argument("--lua-setup", type=Path, help="Lua for chunk preparation")
    parser.add_argument("--luac", type=Path, help="Pinned reference disassembler (defaults to sibling of --lua)")
    tools = parser.parse_args()
    tools.lua_setup = tools.lua_setup or tools.lua
    tools.luac = tools.luac or tools.lua.with_name("luac")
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
        try:
            check_binary_lines(cwd, tools, compilers)
            check_left_literals(cwd, tools, compilers)
            check_index_immediates(cwd, tools, compilers)
            check_index_pool(cwd, tools, compilers)
            check_tail_trailers(cwd, tools, compilers)
        except (OSError, subprocess.TimeoutExpired, ValueError) as err:
            raise SystemExit(f"binary opcode comparison failed ({err})") from None


if __name__ == "__main__":
    main()
