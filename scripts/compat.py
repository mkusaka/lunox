"""Compare standalone Lunox chunks with the pinned Lua interpreter.

Run after bash scripts/reference.sh and a release build. This corpus is
independent of the full upstream test suite, which also uses C extensions.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent.parent
CASES = {
    "unary-metamethod-errors": (ROOT / "tests/lua/unary-metamethod-errors.lua").read_text(),
    "gc-reservation-deltas": """
local function probe(a,h)
 collectgarbage('collect');collectgarbage('stop')
 local b=collectgarbage('count')
 local t=table.create(a,h)
 local d=collectgarbage('count')-b
 print(a,h,d,#t)
end
for _,a in ipairs{0,1,2,31,32,1000} do
 for _,h in ipairs{0,1,2,3,4,5,7,8,9,16,100} do probe(a,h) end
end
    """,
    "gc-closure-delta": """
      local t=table.create(32,0)
      collectgarbage("collect")
      collectgarbage("stop")
      local before=collectgarbage("count")
      for i=1,32 do t[i]=function(x) return x end end
      local after=collectgarbage("count")
      print(#t,after-before,t[1]~=t[32])
    """,
    "gc-string-delta": """
      local t=table.create(8,0)
      collectgarbage("collect")
      collectgarbage("stop")
      local before=collectgarbage("count")
      t[1]=string.rep("z",40)
      t[2]=string.rep("z",40)
      t[3]=string.rep("z",41)
      t[4]=t[3]
      t[5]=string.rep("z",41)
      local after=collectgarbage("count")
      print(#t,(after-before)*1024)
    """,
    "gc-shared-captures": """
      local a,b=7,9
      local t=table.create(4,0)
      collectgarbage("collect")
      collectgarbage("stop")
      local before=collectgarbage("count")
      t[1]=function() return a end
      t[2]=function() return a,b end
      t[3]=function() return a end
      local middle=collectgarbage("count")
      t[4]=function() return b end
      local after=collectgarbage("count")
      print((middle-before)*1024,(after-middle)*1024,t[3](),t[4]())
    """,
    "gc-option-terminator": r"""
      local gc=collectgarbage
      print(gc("param\0rest","pause\0rest",33),gc("param","pause",32),gc("param","pause",250))
      print(gc("stop\0x"),gc("isrunning\0"),gc("restart\0x"),gc("isrunning"))
      print(os.setlocale("C\0bad","numeric\0bad"))
      print(string.len("C\0bad"))
    """,
    "gc-table-delta": """
      collectgarbage("collect")
      collectgarbage("stop")
      local before = collectgarbage("count")
      local t = {}
      for i=1,1000 do t[i]=i end
      print(#t, collectgarbage("count")-before)
    """,
    "named-read": "local function f(x,...v) return v[1.0],v.n,v[x],v[0],v[false],... end print(f(2,6,7))",
    "named-write": "local function f(...v) v.n=4; v[4]=7; return ... end print(f(1,2))",
    "generic-close": "local mt={__close=function() print('done') end} for k in function() return nil end,nil,nil,setmetatable({},mt) do end",
    "coroutine": "local t=coroutine.create(function(a) local x=coroutine.yield(a,2) return x+4 end) print(coroutine.resume(t,'hi')); print(coroutine.resume(t,8)); print(coroutine.status(t))",
    "coroutine-protected": "local f=coroutine.wrap(function() return pcall(function() coroutine.yield(1); return 5,6 end) end) print(f()); print(f())",
    "pairs-yield": "local t=setmetatable({}, {__pairs=function() coroutine.yield('paused'); return next,{},nil,1 end}); local f=coroutine.wrap(function() return pairs(t) end); print(f());print(select('#',f()))",
    "weak-key-projection": r"""
      local function trial(mode)
        local t=setmetatable({}, {__mode=mode,anchor={tag=11}})
        local a=setmetatable({}, {__mode='k'})
        local b=setmetatable({}, {__mode='k'})
        do
          local k={}
          t[t]=k
          a[k]={tag=17}
          b[k]={tag=19}
          local dead={}
          t[dead]={dead}
          t[1]={tag=23}
          t[2]={tag=29}
          t[1]=nil
        end
        collectgarbage("collect")
        collectgarbage("collect")
        local k=t[t]
        local n=0
        for _ in pairs(t) do n=n+1 end
        print(n,getmetatable(t).anchor.tag,k and a[k].tag,k and b[k].tag,t[2] and t[2].tag)
      end
      trial("k\0v")
      trial("v\0k")
      trial("kv")
      trial("\0kv")
    """,
    "weak-key": "local t=setmetatable({},{__mode='k'}) do local k={} t[k]={k} end collectgarbage() collectgarbage() print(next(t)==nil)",
    "gc-final": "local t=setmetatable({},{__gc=function() print('final') end}); t=nil; collectgarbage(); print('after')",
    "dump": "local function add(x) return x+2 end print(assert(load(string.dump(add,true)))(40))",
    "dbg": "local function f(x,y,...) return x end local d=debug.getinfo(f,'u') print(d.nparams,d.isvararg)",
    "virtual-userdata": "print(type(io.stdout),io.type(io.stdout), (pcall(rawlen,io.stdout)))",
    "global-const": "global print; global <const> k=20 print(k+22)",
    "dense": "local t=table.create(100,4); for i=100,1,-1 do t[i]=i end; print(#t,table.concat(t,',',98,100))",
    "sparse": "local t={} t[1]=42; t[3]=1; t[7]=true; print(t[#t]~=nil and not t[#t+1])",
    "eq-numeric": "print(9007199254740993==9007199254740992.0,math.maxinteger<9223372036854775808.0)",
    "term-key": "local t={1,2,3,x=4} local n=0; for k in pairs(t) do t[k]=nil n=n+1 end print(n,next(t))",
    "reader": "local a={'ret','urn ',8,', x'} local i=0 local f=assert(load(function() i=i+1 return a[i] end,'reader','t',{x=9})) print(f())",
    "reader-error": "local f,e=load(function() error({}) end) print(f,type(e))",
    "reader-type": "local f,e=load(function() return {} end) print(f,type(e))",
    "labels": "local i=1 ::loop:: i=i+1 if i < 5 then goto loop end print(i)",
    "close": "do local x <close> = setmetatable({}, {__close=function(_,e) print('closed',e) end}) end",
    "gmatch": "for n,w in string.gmatch('ab cd','()(%w+)') do print(n,w) end",
    "gsub-fn": "print(string.gsub('ab cd','%a+',string.upper))",
    "gsub-table": "print(string.gsub('ab cd','%a+',{ab=12}))",
    "preload": "package.preload.demo=function(n,d) return n..d end print(require('demo'));print(require('demo'))",
    "seeded-random": "math.randomseed(42,7); print(math.random(100), math.random(-100,100), math.random(0))",
    "lazy-position": "print(string.match('axbxc','()a.-x()'))",
    "version": "print(_VERSION)",
    "booleans": "print(not 0, not nil, false or 0, true and 'x')",
    "short-circuit": "print(false and error('bad'), true or error('bad'))",
    "precedence": "print(1+2*3, 1<<2+1, 8//3*3, 1+2==3 and 5 or 0)",
    "shift": "print(1 << -1, 10 >> -2, 1 << 64, -1 >> 62)",
    "overflow": "print(math.maxinteger+1, math.mininteger-1, -math.mininteger)",
    "hex": "print(0xffffffffffffffff, 0xdeadbeef, math.tointeger(0x1.fp+4))",
    "literal": r'''print("a\0\255\x00a", [==[hello]=]world]==])''',
    "comment": "--[==[ ignored token { ]==]\nprint(7)",
    "function": "local function f(n) if n<=1 then return 1 end return n*f(n-1) end print(f(5))",
    "capture": "local x=2; local function f() x=x+1 return x end; local x=0; print(f(),f(),x)",
    "loops": "local s=0; for i=7,1,-2 do s=s+i end; while s>12 do s=s-1 end; print(s)",
    "repeat": "local x=0; repeat x=x+1; local done=x==4 until done; print(x)",
    "for-in": "local n=0; for k,v in ipairs({4,3,2}) do n=n+k*v end print(n)",
    "scope": "local a <const> = 2; do local a=3; print(a) end print(a)",
    "assign": "local a,b=1,2; a,b=b,a; print(a,b)",
    "method": "local t={x=42}; function t:f(y) return self.x+y end print(t:f(1))",
    "select-indices": "print(pcall(select)); for _,x in ipairs{0,-4,1.25,'1.25',{},false,'#prefix','#'..string.char(0),'2','-1',2.0} do print(pcall(select,x,5,nil,9)) end",
    "varargs": "local function f(...) return select('#', ...), ... end print(f(1,nil,3))",
    "adjustment": "local function f() return 1,2 end print((f()),f(),f())",
    "table-key": "local t={[1]='a'}; t[1.0]='b'; print(t[1],t[1.0])",
    "sequence": "local t={4,1,3}; table.insert(t,2,2); table.sort(t); print(table.concat(t,','))",
    "pack": "local t=table.pack(1,nil,3,nil); print(t.n,table.unpack(t,1,t.n))",
    "move": "local t={1,2,3}; table.move(t,1,3,2); print(table.concat(t))",
    "math": "print(math.type(1),math.type(1.0),math.tointeger(2.5),math.floor(-0.5))",
    "strings": "print(('abc'):sub(-2),string.rep('a',3,'-'),string.byte('hello',2,4))",
    "utf8": "local s=utf8.char(97,233,65536); print(#s,utf8.len(s),utf8.codepoint(s,1,-1))",
    "metatable": "local t=setmetatable({}, {__index={a=2}, __len=function() return 7 end}); print(t.a,#t)",
    "protected": "local ok=pcall(function() error('failed') end); print(ok)",
}
# Deterministic cross-product, including signed division with nonzero divisor.
for a in (-17, -1, 0, 1, 17):
    for b in (-5, -1, 1, 5):
        CASES[f"div-{a}-{b}"] = f"local a,b={a},{b}; print(a//b,a%b,(a//b)*b+a%b)"


for captured in ("x", "i", "x,i", "print"):
    CASES["gc-upvalue-" + captured] = f"""
        local x=42
        local t=table.create(32,0)
        collectgarbage("collect")
        collectgarbage("stop")
        local before=collectgarbage("count")
        for i=1,32 do t[i]=function() return {captured} end end
        local after=collectgarbage("count")
        print((after-before)*1024)
    """

CASES["capture-weak-roots"] = """
local w=setmetatable({}, {__mode="v"})
local function outer()
    local retained,unused={},{}
    w[1],w[2]=retained,unused
    return function()
        return function() return retained end
    end
end
local factory=outer()
collectgarbage("collect")
print(w[1]~=nil,w[2]==nil,factory()()==w[1])
local function shadow()
    local x={}
    w[3]=x
    return function(x) return x end
end
local f=shadow()
collectgarbage("collect")
print(w[3]==nil,f(42))
"""

CASES["load-binary-suffix"] = """
-- The outer driver is also compiled with -s. Build the fixture with
-- its own debug names so x is still present in the serialized bytes.
local f = assert(load("local x=3; return function() return x end"))()
local b = string.dump(f)
assert(b:sub(-4) == string.char(1,2,120,0))
for _,bytes in ipairs{b.."tail", b:sub(1,-5)..string.char(7,2,120,0),
                      b:sub(1,-2).."!"} do
  local g = assert(load(bytes, "binary", "b", 42))
  print(g(), debug.getupvalue(g,1))
end
"""

# Lua batches constructor list fields according to the free register count.
# Interleave a record store to slot 1 so flushing before or after that store
# is observable. An open final call also checks the next batch's offset.
constructor_cases = []
for free, count, first in ((160, 10, 1), (159, 10, 2), (80, 1, 1), (79, 1, 2)):
    locals_ = ",".join(f"v{i}" for i in range(254 - free))
    fields = ",".join(["1"] * count + ["[1]=2", "tail()"])
    constructor_cases.append(f"""
do
    local function build()
        local {locals_}
        return {{{fields}}}
    end
    local t = build()
    assert(t[1] == {first} and #t == {count + 2})
    print(t[1], t[{count + 1}], t[{count + 2}])
end
""")
CASES["constructor-batch-boundaries"] = (
    "local function tail() return 3, 4 end\n" + "".join(constructor_cases)
)

for script in sorted((ROOT / "tests" / "lua").glob("*.lua")):
    source = script.read_text(encoding="utf8")
    CASES[f"script-{script.stem}"] = source
    # Repeat stack-depth, GC and numeric regressions through the register VM
    # without local names or source locations.
    if script.stem in {
        "concat-edit-gc", "concat-resumed-method", "generic-iterator-gc", "gsub-recursive-depth", "ipairs-callback-depth",
        "insert-callback-slot-gc", "ipairs-edit-error", "ipairs-late-return-hook",
        "library-direct-descent", "library-edit-error",
        "library-first-callback-depth", "library-mixed-callback-depth",
        "library-protected-close-depth", "library-resumed-close-depth", "library-string-count",
        "load-reader-depth",
        "load-reader-order",
        "math-boundary", "math-callable", "math-callback-depth", "math-handler",
        "math-protected-depth", "math-reentrant",
        "pairs-ipairs-edit-error", "pairs-overflow-recovery-depth", "pairs-return-hook-resume",
        "parser-callback-depth",
        "parser-raw-token",
        "protected-native-admission", "reader-raw-token",
        "sequence-protected-depth", "sort-gsub-nested-edit-error",
    }:
        CASES[f"script-{script.stem}-stripped"] = (
            f"assert(load(string.dump(function()\n{source}\nend, true)))()"
        )


# Keep each delta inside one frame. Dumping and loading the probe before
# its baseline also exercises the register VM's representation of captures.
for probe in ("gc-closure-delta", "gc-shared-captures", "gc-string-delta", "gc-table-delta"):
    CASES[probe + "-registers"] = f"assert(load(string.dump(function() {CASES[probe]} end)))()"


def lunox_args(name):
    if name == "script-base-file-errors":
        return ("--allow-files",)
    if name == "script-debug-coverage":
        return ("--allow-files", "--temp-files")
    # File probes use the in-memory file API, without host filesystem writes.
    return ("--temp-files",) if name in {"script-base-coverage", "script-debug-options",
                                        "script-table-sites", "script-deep-dofile-hook",
                                        "script-io-coverage", "script-os-coverage",
                                        "script-do-coverage", "script-package-coverage",
                                        "script-temp-file-errors",
                                        "script-vm-coverage", "script-lstring-coverage",
                                        "script-lapi-coverage", "script-lauxlib-coverage"} else ()


def run(binary, source, *args):
    # Reference file operations use the host, not Lunox's memory workspace.
    with tempfile.TemporaryDirectory() as cwd:
        return subprocess.run(
            [binary.resolve(), *args, "-"],
            cwd=cwd,
            input=source.encode(),
            env={**os.environ, "LC_ALL": "C", "TZ": "UTC", "LUA_INIT": "", "LUA_INIT_5_5": ""},
            capture_output=True,
            timeout=30 if "LLVM_PROFILE_FILE" in os.environ else 5,
            check=False,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=ROOT / "target/reference/lua-5.5.1/src/lua")
    parser.add_argument("--lunox", type=Path, default=ROOT / "target/release/lunox")
    parser.add_argument("--lua-setup", type=Path, help="Lua for the identity check")
    options = parser.parse_args()
    options.lua_setup = options.lua_setup or options.lua
    for name, binary in vars(options).items():
        if not binary.is_file():
            parser.error(f"missing {name} executable")
    if options.lua.samefile(options.lunox):
        parser.error("expected two distinct executables")
    identity = run(options.lua_setup, "print(_VERSION)")
    if identity.returncode != 0 or identity.stdout != b"Lua 5.5\n":
        parser.error("reference does not report Lua 5.5")
    failed = 0
    for name, source in CASES.items():
        try:
            expected = run(options.lua, source)
            actual = run(options.lunox, source, *lunox_args(name))
        except subprocess.TimeoutExpired:
            print(f"FAIL {name}: timed out", file=sys.stderr)
            failed += 1
            continue
        if (
            expected.returncode != 0
            or actual.returncode != 0
            or actual.stdout != expected.stdout
            or actual.stderr != expected.stderr
        ):
            failed += 1
            print(f"FAIL {name}: {source}", file=sys.stderr)
            for label, result in (("lua", expected), ("lunox", actual)):
                print(f"  {label}: exit={result.returncode}, stdout={result.stdout!r}, "
                      f"stderr={result.stderr!r}", file=sys.stderr)
    print(f"Lua differential tests: {len(CASES) - failed}/{len(CASES)} passed")
    return int(failed != 0)


if __name__ == "__main__":
    sys.exit(main())
