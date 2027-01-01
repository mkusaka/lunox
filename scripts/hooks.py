"""Compare hook traces on identical Lua 5.5.1 instructions.

Run after scripts/reference.sh and a Lunox build. The reference interpreter
compiles each probe once with debug records. Both VMs then run that binary
in fresh processes, so compiler instruction selection cannot skew counts.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from upstream import LUA, RELEASE


PROBES = {
    "return-local-transfer": r"""
local function fixed(a)
    local result = a + 1
    return result
end
local function variadic(a, ...)
    local result = a + 1
    return result
end
for _, work in ipairs{fixed, variadic} do
    local co = coroutine.create(work)
    debug.sethook(co, function(event)
        local info = debug.getinfo(2, 'fr')
        if event == 'return' and info.func == work then
            local name, value = debug.getlocal(2, info.ftransfer)
            print(info.ftransfer, info.ntransfer, name, value)
            assert(name == 'result' and value == 4 and info.ntransfer == 1)
            assert(debug.setlocal(2, info.ftransfer, 42) == 'result')
        end
    end, 'r')
    assert(select(2, coroutine.resume(co, 3, 8)) == 42)
end
""",
    "nested-count-periods": r"""
local f=function()
    local x=0
    for i=1,30 do
        x=x+i
    end
    return x
end
for period=1,17 do
    local c=coroutine.create(f)
    local t={}
    debug.sethook(c,function(e, line)
        t[#t+1]=line or e
    end,"l",period)
    assert(select(2,coroutine.resume(c))==465)
    print(period,table.concat(t,","))
end
""",
    "yield-and-error": r"""
local function worker(a, b)
    local v = a + b
    v = v + 1
    local ok, x = pcall(function() return coroutine.yield(v) end)
    local fail, msg = pcall(function() error(4, 0) end)
    return ok, x, fail, msg
end
local co = coroutine.create(worker)
local labels = {[pcall]="pcall", [coroutine.yield]="yield", [error]="error", [worker]="worker"}
local events = {}
debug.sethook(co, function(event)
    local i = debug.getinfo(2, "flr")
    events[#events+1] = table.concat({
        event, labels[i.func] or "other", i.currentline, i.ftransfer, i.ntransfer
    }, ":")
end, "cr", 1)
local started, v = coroutine.resume(co, 1, 2)
assert(started and v == 4)
local done, ok, x, fail, msg = coroutine.resume(co, 99)
assert(done and ok and x == 99 and not fail and msg == 4)
print(table.concat(events, "\n"))
""",
    "operator-dispatch": r"""
local mt = {__add=function() return 7 end, __lt=function() return false end}
local obj = setmetatable({}, mt)
local function worker(...)
    local t = ...
    local x = t + t
    local y = t < t
    local z = "3" + 2
    return x, y, z
end
local co = coroutine.create(worker)
local labels = {[worker]="worker", [mt.__add]="add", [mt.__lt]="lt",
                [getmetatable("").__add]="string.add"}
local events = {}
debug.sethook(co, function(event, line)
    local i = debug.getinfo(2, "flr")
    if event == "line" then assert(line == i.currentline) end
    events[#events+1] = table.concat({
        event, labels[i.func] or "other", i.currentline, i.ftransfer, i.ntransfer
    }, ":")
end, "crl", 1)
local ok, x, y, z = coroutine.resume(co, obj)
assert(ok and x == 7 and y == false and z == 5)
print(table.concat(events, "\n"))
""",
    "helper-count": r"""
local function sum(a, b)
    return a + b
end
local mt = getmetatable("")
local function trace(value)
    local co = coroutine.create(sum)
    local counts, lines, offset = 0, 0, 0
    debug.sethook(co, function(event)
        local i = debug.getinfo(2, "fr")
        if i.func == sum then
            if event == "count" then counts = counts + 1 end
            if event == "line" then lines = lines + 1 end
        elseif i.func == mt.__add and event == "return" then
            offset = i.ftransfer
        end
    end, "rl", 1)
    local ok, result = coroutine.resume(co, value, 3)
    assert(ok and result == 5 and counts == lines)
    print(counts, lines, offset)
    return counts, offset
end
local n = trace(2)
local m, offset = trace("2")
assert(m == n + 1 and offset == 3)
""",
    "protected-transfers": r"""
local function worker(a)
    local ok, x = pcall(function() return coroutine.yield(a) end)
    local failed, e = xpcall(function() error(10, 0) end, function(v) return v+1 end)
    return ok, x, failed, e
end
local co = coroutine.create(worker)
local seen = {}
debug.sethook(co, function(event)
    local i = debug.getinfo(2, "frl")
    local kind = i.func == pcall and "p" or i.func == xpcall and "x"
    if kind then
        local _, value = debug.getlocal(2, i.ftransfer)
        local id = event .. kind .. i.ftransfer .. "/" .. i.ntransfer
        if event == "return" then id = id .. ":" .. tostring(value) end
        seen[#seen+1] = id
    elseif i.func == worker then
        assert(i.currentline > 0)
    end
end, "cr")
local a, b = coroutine.resume(co, 7)
assert(a and b == 7)
local ok, success, value, status, err = coroutine.resume(co, 32)
assert(ok and success and value == 32 and not status and err == 11)
assert(table.concat(seen, ",") == "callp1/1,returnp1/2:true,callx1/2,returnx5/2:false")
print(table.concat(seen, "\n"))
""",
    "count-only-position": r"""
local function worker(n)
    local value = n + 1
    value = value + 2
    return value
end
local co = coroutine.create(worker)
local previous, events = 0, 0
debug.sethook(co, function(event)
    local info = debug.getinfo(2, "fl")
    if info.func == worker then
        local line = info.currentline
        assert(line > 0)
        print(event, line)
        if event == "count" and line ~= previous then
            previous = line
            events = events + 1
        end
    end
end, "cr", 1)
local ok, v = coroutine.resume(co, 4)
assert(ok and v == 7 and events == 3)
""",
}


def invoke(exe, cwd, *args, data=b""):
    result = subprocess.run(
        [exe, "-E", *args], input=data, cwd=cwd, capture_output=True, timeout=15,
        env={**os.environ, "LC_ALL": "C", "TZ": "UTC"},
    )
    if result.returncode or result.stderr:
        raise ValueError(f"{exe.name} returned {result.returncode}, "
                         f"{len(result.stderr)} stderr bytes")
    return result.stdout


def compare(lua, lunox, program, *, check_source=False, lua_setup=None):
    with tempfile.TemporaryDirectory() as cwd:
        dump = 'io.write(string.dump(assert(load(io.read("a"), "=probe", "t"))))'
        chunk = invoke(lua_setup or lua, cwd, "-e", dump, data=program.encode())
        if not chunk.startswith(b"\x1bLua\x55"):
            raise ValueError("expected a Lua 5.5 binary chunk")
        filename = "probe.luac"
        (Path(cwd) / filename).write_bytes(chunk)
        expected = invoke(lua, cwd, filename)
        if not expected:
            raise ValueError("empty reference trace")
        actual = invoke(lunox, cwd, filename)
        if check_source and invoke(lunox, cwd, "-", data=program.encode()) != expected:
            raise ValueError("source hook trace differs from reference")
        if actual != expected:
            for n, (ref, got) in enumerate(zip(expected.splitlines(), actual.splitlines()), 1):
                if ref != got:
                    raise ValueError(f"event {n} expected {ref!r}, got {got!r}")
            raise ValueError(f"trace lengths {len(expected)} vs {len(actual)} bytes")
        return len(actual.splitlines())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=LUA)
    parser.add_argument("--lunox", type=Path, default=RELEASE / "lunox")
    parser.add_argument("--lua-setup", type=Path, help="Lua for chunk preparation")
    args = parser.parse_args()
    args.lua_setup = args.lua_setup or args.lua
    for name, binary in vars(args).items():
        if not binary.is_file():
            parser.error(f"missing {name} executable")
    if args.lua.samefile(args.lunox):
        parser.error("expected two distinct executables")
    passed = 0
    for name, source in PROBES.items():
        try:
            lines = compare(args.lua.resolve(), args.lunox.resolve(), source,
                            check_source=name == "nested-count-periods",
                            lua_setup=args.lua_setup.resolve())
        except subprocess.TimeoutExpired:
            print(name, "timeout")
        except OSError as error:
            print(name, type(error).__name__)
        except ValueError as error:
            print(name, error)
        else:
            print(name, "pass", lines, "trace lines")
            passed += 1
    print(f"Matched {passed}/{len(PROBES)} hook probes")
    return int(passed != len(PROBES))


if __name__ == "__main__":
    raise SystemExit(main())
