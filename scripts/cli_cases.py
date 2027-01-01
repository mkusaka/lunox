"""Compare representative Lua 5.5.1 standalone CLI behaviors without a shell.

The official main.lua drives a shell and real host commands. These fixtures use
only argv, controlled environment variables, pipes and temporary local files.
Check exact status and stdout, excluding executable banners. Compare stderr
byte-for-byte except where a diagnostic fragment replaces platform-specific
usage text, program names and tracebacks.
"""
import argparse
from dataclasses import dataclass, field
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
FILES = {
    "args.lua": b"print(arg[-2], arg[-1], arg[0], #arg, ...)",
    "argv.lua": b"print(arg[0],arg[1],...)",
    "-": b"print('literal dash',...)",
    "bom.lua": b"\xef\xbb\xbf#!/usr/bin/env lua\nprint('bom')",
    "init.lua": b"print('startup',arg[1]); x=41",
    "modules/sample.lua": b"local name=...; return {name=name,n=arg[1]}",
    "fail.lua": b"error('file failure')",
}


@dataclass(frozen=True)
class Case:
    name: str
    args: tuple = ()
    stdin: bytes = b""
    env: dict = field(default_factory=dict)
    files: bool = False
    banner: bool = False
    status: int = 0
    diagnostic: bytes | tuple = b""


EXIT_CLOSERS = """
    local token = {}
    local function guard(name)
        return setmetatable({}, {__close=function(_, ...)
            collectgarbage()
            print(name, select('#', ...), (...) == token)
            if name == "inner" then error(token, 0) end
        end})
    end
    local outer <close> = guard("outer")
    local function exit()
        local middle <close> = guard("middle")
        local inner <close> = guard("inner")
        os.exit(7, true)
    end
    exit()
"""


CASES = [
    # Generic C Lua assumes a terminal when built without isatty support.
    # Select batch or interactive input explicitly for both engines.
    Case("batch-stdin", ("-",), stdin=b"print(10)\nprint(20)"),
    Case("explicit-stdin", ("-", "-h", "--"), b"print(arg[0], arg[1], ...)"),
    Case("literal-dash", ("--", "-", "tail"), b"error('unexpected stdin')"),
    Case("bom-shebang", ("bom.lua",)),
    Case("negative-args", ("-e ", "--", "args.lua", "a b", "-v", "")),
    Case("many-args", ("argv.lua", *map(str, range(30)))),
    Case("modified-arg", ("-e", "arg[1]=100", "-"), b"print(type(...),...)"),
    Case("invalid-arg", ("-e", "arg=1", "-"), status=1, diagnostic=b"'arg' is not a table"),
    Case("eval-order", ("-ex=41", "-e", "print(x+1)", "-eprint(x)")),
    Case("replaced-command-args", ("-e", "arg={}; collectgarbage()", "-ls=string",
                                   "-l", "m=math", "-eprint(s.upper('ok'),m.max(3,8))")),
    Case("startup-replaces-args", ("-eprint('before')", "-e", "print('after')", "argv.lua"),
         env={"LUA_INIT": "arg={[0]='new',[1]='first'}; collectgarbage()"}),
    Case("libraries", ("-l", "s=string", "-lm=math", "-e", "print(s.upper('ok'),m.max(3,8))")),
    Case("preload", ("-e", "package.preload['lib-v2']=function() return 42 end",
                     "-llib-v2", "-e", "print(lib)")),
    Case("module-path", ("-l", "mod=sample", "-e", "print(mod.name,mod.n)", "argv.lua", "data"),
         env={"LUA_PATH": "modules/?.lua;;"}, files=True),
    Case("version", ("-v",), b"error('stdin')", banner=True),
    Case("version-only-flags", ("-W", "-v", "--"), b"error('stdin')", banner=True),
    Case("version-stdin", ("-v", "-"), b"print('stdin')", banner=True),
    Case("version-script", ("-v", "argv.lua", "tail"), banner=True),
    Case("version-interactive", ("-v", "-i"), b"print('repl')\n", banner=True),
    Case("version-startup", ("-v",), env={"LUA_INIT": "print('startup')"}, banner=True),
    Case("version-suppress-startup", ("-v", "-E"), b"error('stdin')",
         env={"LUA_INIT": "error('unexpected init')"}, banner=True),
    Case("version-load-error", ("-v", "-l__lunox_missing__"), banner=True,
         status=1, diagnostic=b"module '__lunox_missing__' not found"),
    Case("version-eval", ("-v", "-eprint(5)"), banner=True),
    Case("interactive", ("-i",), b"x=6\nx*7\n", banner=True),
    Case("continuation", ("-i",), b"function f(x)\nreturn x+1\nend\nf(2)\n", banner=True),
    Case("local-warning", ("-i",), b"local x\n", banner=True),
    Case("local-prefix", ("-i",), b"local1=10\nlocal1+3\n", banner=True),
    Case("interrupted-input", ("-i",), b"a.\n", banner=True, diagnostic=b"near <eof>"),
    Case("long-string", ("-i", "--"), b"x=[[line1\nline2]]\nx\n", banner=True),
    Case("debug-console", ("-e", "debug.debug()"), b"io.stderr:write(1000)\ncont\n", files=True),
    Case("debug-console-syntax", ("-e", "debug.debug()"), b"local =\ncont\n", files=True),
    Case("custom-prompts", ("-e", "_PROMPT='A>' _PROMPT2='B>'", "-i"),
         b"x=\n10\nx\n", banner=True),
    Case("dynamic-prompt", ("-e", "n=0;_PROMPT=setmetatable({},{__tostring=function() "
                            "n=n+1;return 'X'..n end})", "-i"), b"x=1\nx\n", banner=True),
    Case("print-error", ("-e", "print=nil", "-i"), b"10\n", banner=True,
         diagnostic=b"error calling 'print'"),
    Case("warnings-off", ("-",), stdin=b"io.stderr:write('marker');warn('ignored')"),
    Case("warnings-control", ("-W", "-e", "warn('@off','still');warn('@off');warn('hidden');"
                              "warn('@on');warn('one','two')")),
    Case("warnings-order", ("-ewarn('early')", "-W", "-ewarn('late')")),
    Case("unknown-option", ("-Q",), status=1, diagnostic=b"unrecognized option"),
    Case("eval-missing", ("-e", "-W"), status=1,
         diagnostic=(b"'-e' needs argument", b"missing argument for -e")),
    Case("library-missing", ("-l",), status=1,
         diagnostic=(b"'-l' needs argument", b"missing argument for -l")),
    Case("incomplete-bom", ("-",), b"\xef\xbb", status=1, diagnostic=b"near '<\\239>'"),
    Case("syntax-error", ("-e", "print(+1)"), status=1, diagnostic=b"near '+'"),
    Case("table-error", ("-e", "error{}"), status=1, diagnostic=b"error object is a table value"),
    Case("nil-error", ("-e", "error(nil)"), status=1, diagnostic=b"(error object is a nil value)"),
    Case("nil-protected", ("-e", "print(pcall(error,nil));print(xpcall(error,type,nil));"
                           "print(xpcall(error,function() end,nil))")),
    Case("nil-debug", ("-e", "debug.debug()"), b"error(nil)\ncont\n", files=True),
    Case("nil-gc", ("-W", "-e", "do local x=setmetatable({}, {__gc=function() error(nil) end}) "
                    "end;collectgarbage()")),
    Case("file-error", ("fail.lua",), status=1, diagnostic=b"fail.lua:1: file failure"),
    Case("eval-error", ("-e", "error('stop')", "-eprint(1)"), status=1,
         diagnostic=b"(command line):1: stop"),
    Case("exit-close-errors", ("-",), EXIT_CLOSERS.encode(), status=7),
    Case("exit-close-errors-register", ("-",),
         ("assert(load(string.dump(function() " + EXIT_CLOSERS + " end)))()").encode(), status=7),
    Case("exit-false", ("-e", "os.exit(false,true)"), status=1),
    Case("exit-finalize", ("-e", "t=setmetatable({},{__gc=function() print('done') end});"
                           "os.exit(true,true)")),
    Case("exit-close", ("-e", "local function guard(n) return setmetatable({},"
                        "{__close=function(_,e)print(n,e)end}) end;"
                        "local a <close> = guard(1);local b <close> = guard(2);os.exit(true,true)")),
    Case("exit-gc", ("-W", "-e", "collectgarbage('stop');local function mark(n) "
                     "setmetatable({},{__gc=function()print(n)end})end; mark(1);"
                     "setmetatable({},{__gc=function()print(2);mark(3);"
                     "print(collectgarbage() or false);os.exit(37,true)end})"), status=37),
    Case("exit-gc-stop", ("-W", "-e", "a=setmetatable({},{__gc=function()print(1)end});"
                          "b=setmetatable({},{__gc=function()print(2);os.exit(31,false)end})"),
         status=31),
    Case("exit-code", ("-e", "print('done'); os.exit(23)"), status=23),
    Case("env-init", ("argv.lua", "3.2"), env={"LUA_INIT": "print(tonumber(arg[1])+1)"}),
    Case("env-versioned", ("-e", "print(x,package.path,package.cpath)"),
         env={"LUA_INIT": "x=1", "LUA_INIT_5_5": "x=2", "LUA_PATH": "fallback",
              "LUA_PATH_5_5": "preferred", "LUA_CPATH": "old", "LUA_CPATH_5_5": "new"}),
    Case("env-path", ("-e", "print(package.path,package.cpath)"),
         env={"LUA_PATH": "lookup", "LUA_CPATH": "native"}),
    Case("env-default-path", ("-e", "print(package.path:match('^prefix;.+;suffix$')~=nil)"),
         env={"LUA_PATH": "prefix;;suffix"}),
    Case("env-default-prefixless", ("-e", "print(package.path:match('^.+;suffix$')~=nil)"),
         env={"LUA_PATH": ";;suffix"}),
    # On amd64 the local buffer holds 1024 bytes; the default path has 150.
    Case("env-default-buffer-prefix", ("-e", "print(package.path:match('^p+;.+;suffix$')~=nil)"),
         env={"LUA_PATH": "p" * 1024 + ";;suffix"}),
    Case("env-default-buffer-suffix", ("-e", "print(package.path:match('^p+;.+;suffix$')~=nil)"),
         env={"LUA_PATH": "p" * (1024 - 1 - 150) + ";;suffix"}),
    Case("env-file", ("-e", "print(x+1)", "argv.lua", "5"),
         env={"LUA_INIT": "@init.lua"}, files=True),
    Case("env-error", ("-eprint('late')",), env={"LUA_INIT": "error('bad init')"},
         status=1, diagnostic=b"LUA_INIT:1: bad init"),
    Case("ignore-env", ("-E", "-e", "print(package.path=='hidden',package.cpath=='hidden')"),
         env={"LUA_INIT": "error('unexpected init')", "LUA_PATH": "hidden", "LUA_CPATH": "hidden"}),
]


def run(binary, case, lunox, cwd):
    flags = []
    if lunox and case.env:
        flags.append("--allow-env")
    if lunox and case.files:
        flags.append("--allow-files")
    # Avoid inheriting host Lua startup code, module paths or locale settings.
    env = {"LC_ALL": "C", "TZ": "UTC", **case.env}
    if "LLVM_PROFILE_FILE" in os.environ:
        env["LLVM_PROFILE_FILE"] = os.environ["LLVM_PROFILE_FILE"]
    if "SystemRoot" in os.environ:
        env["SystemRoot"] = os.environ["SystemRoot"]
    result = subprocess.run(
        [binary, *flags, *case.args], cwd=cwd, env=env, input=case.stdin,
        capture_output=True, timeout=10, check=False,
    )
    if result.returncode != case.status:
        raise ValueError(f"exit {result.returncode} instead of {case.status}")
    out = result.stdout
    if case.banner:
        line, sep, out = out.partition(b"\n")
        if not sep or not line.startswith(b"Lunox " if lunox else b"Lua 5.5.1 "):
            raise ValueError("missing version banner")
    diagnostic = case.diagnostic
    if isinstance(diagnostic, tuple):
        diagnostic = diagnostic[int(lunox)]
    if diagnostic and diagnostic not in result.stderr:
        raise ValueError("missing expected diagnostic")
    return out, b"" if diagnostic else result.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=ROOT / "target/reference/lua-5.5.1/src/lua")
    parser.add_argument("--lunox", type=Path, default=ROOT / "target/release/lunox")
    args = parser.parse_args()
    if not args.lua.is_file() or not args.lunox.is_file() or args.lua.samefile(args.lunox):
        parser.error("supply two distinct executables")
    failures = 0
    with tempfile.TemporaryDirectory() as temp:
        cwd = Path(temp)
        for path, data in FILES.items():
            fixture = cwd / path
            fixture.parent.mkdir(exist_ok=True)
            fixture.write_bytes(data)
        for case in CASES:
            try:
                engine = "Lua"
                expected = run(args.lua.resolve(), case, False, cwd)
                engine = "Lunox"
                actual = run(args.lunox.resolve(), case, True, cwd)
                if actual != expected:
                    stream = "stdout" if actual[0] != expected[0] else "stderr"
                    raise ValueError(f"{stream} differs from Lua")
            except (ValueError, OSError, subprocess.TimeoutExpired) as error:
                message = str(error) if isinstance(error, ValueError) else type(error).__name__
                print(f"FAIL {case.name} ({engine}): {message}")
                failures += 1
    print(f"Standalone CLI: {len(CASES) - failures}/{len(CASES)} cases passed")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
