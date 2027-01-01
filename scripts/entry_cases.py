"""Compare the C-entered Linux CLI with C Lua and the plain Cargo binary.

Entering from C skips the setup of the Rust runtime. Check what a process
can observe of that: streams, signals, arguments, exits and the stack limit.
Build the candidate with scripts/linux-dynamic.sh.
"""
import argparse
import os
from pathlib import Path
import pty
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
NEST = """
local function deep(n) return 1 + deep(n + 1) end
print(pcall(deep, 1))
local t = setmetatable({}, {__index = function(t, k) return t[k + 1] end})
print(pcall(function() return t[1] end))
local function sub() return string.gsub("a", "a", sub) end
print(pcall(sub))
"""
# Answers the version request after closing the pipe for further ones.
HOST = """#!/bin/sh
head -c 5 >/dev/null
exec <&-
printf '\\007\\000\\000\\000Lua 5.5'
"""
BOTH, LUA, PLAIN = ("lua", "plain"), ("lua",), ("plain",)
# Shell commands with the binary in $1, and the binaries to agree with.
CASES = [
    ("arguments", BOTH, r"""printf 'print(arg[0], #arg, arg[1]:byte(1, -1))' >args.lua
        "$1" args.lua $'\xff\xfe' '' 'a b'"""),
    ("program-name", BOTH, r"""(exec -a $'l\xff' "$1" -e 'print(arg[0]:byte(1, -1))')"""),
    ("stdin-script", BOTH, """printf 'print(...) io.write("tail")' | "$1" - x"""),
    ("exit-status", BOTH, """"$1" -e 'io.write("tail") os.exit(300)'"""),
    ("exit-close", BOTH, """"$1" -e 'io.write("tail") os.exit(false, true)'"""),
    ("script-error", BOTH, """"$1" -e 'io.write("tail") error("x")'"""),
    ("usage", PLAIN, """"$1" --help"""),
    ("limits", PLAIN, """"$1" --limits=1000,9000 -e 'print(1) os.exit(7)'"""),
    ("closed-stdin", BOTH, """"$1" -e 'print(1)' <&-"""),
    ("closed-stdout", BOTH, """"$1" -e 'print(1)' >&-"""),
    ("closed-stderr", BOTH, """"$1" -e 'error(1)' 2>&-"""),
    ("closed-all", BOTH, """"$1" -e 'error(1)' <&- >&- 2>&-"""),
    # The first file opened must not become standard output.
    ("closed-reuse", PLAIN, """echo 'print(1)' >reuse.lua; : >out
        "$1" --allow-files --allow-writes -e 'f = io.open("out", "w") print("lost")' >&-
        cat out"""),
    ("full-stdout", PLAIN, """"$1" -e 'print(1)' >/dev/full"""),
    # eprintln panics here. The unwind has to stop before the C caller.
    ("panic", PLAIN, """"$1" -e 'error(1)' 2>/dev/full; [ $? = 101 ]
        echo "caught $?" """),
    ("broken-pipe", LUA, """"$1" -e 'for i = 1, 1e5 do print(i) end' | head -n 1
        echo "${PIPESTATUS[0]}" """),
    ("native-host-exit", PLAIN,
     """"$1" --allow-files --native-host="$PWD/host" \
        -e 'print(pcall(package.loadlib, "/absent.so", "*"))'"""),
    ("deep-calls", PLAIN, """"$1" -e "$NEST" """),
]


def child_env(**extra):
    env = {"LC_ALL": "C", **extra}
    if "LLVM_PROFILE_FILE" in os.environ:
        env["LLVM_PROFILE_FILE"] = os.environ["LLVM_PROFILE_FILE"]
    return env


def shell(binary, command, cwd):
    env = child_env(PATH=os.environ["PATH"], NEST=NEST)
    run = subprocess.run(["bash", "-c", command, "case", binary], cwd=cwd, env=env,
                         stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
    return run.returncode, run.stdout, run.stderr


def read_until(fd, text, deadline=20):
    out = b""
    end = time.monotonic() + deadline
    while text not in out:
        if time.monotonic() > end:
            raise ValueError(f"no {text!r} in {out!r}")
        out += os.read(fd, 4096)
    return out


def terminal(binary, cwd):
    """Evaluate, interrupt a loop with Ctrl-C and leave with Ctrl-D."""
    pid, fd = pty.fork()
    if pid == 0:
        os.chdir(cwd)
        os.execve(binary, [binary], child_env(TERM="dumb"))
    try:
        read_until(fd, b"> ")
        os.write(fd, b"6*7\n")
        out = [read_until(fd, b"42\r\n> ")]
        os.write(fd, b"print(8*8) while true do end\n")
        out.append(read_until(fd, b"64\r\n"))
        os.write(fd, b"\x03")
        out.append(b"interrupted!" in read_until(fd, b"> "))
        os.write(fd, b"\x04")
    except BaseException:
        os.kill(pid, signal.SIGKILL)
        raise
    finally:
        status = os.waitpid(pid, 0)[1]
        os.close(fd)
    return out, os.waitstatus_to_exitcode(status)


def interrupt(binary, cwd):
    with subprocess.Popen([binary, "-e", "print(1) while true do end"], cwd=cwd,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            line = child.stdout.readline()
            child.send_signal(signal.SIGINT)
            _, err = child.communicate(timeout=20)
        finally:
            child.kill()
    return line, child.returncode, b"interrupted!" in err


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=ROOT / "target/reference/lua-5.5.1/src/lua")
    parser.add_argument("--plain", type=Path)
    parser.add_argument("--entry", type=Path, default=ROOT / "target/release/lunox")
    parser.add_argument("--lua-only", action="store_true", help="Run only comparisons against Lua")
    args = parser.parse_args()
    if args.plain is None and not args.lua_only:
        parser.error("--plain is required unless --lua-only is specified")
    keys = ("lua", "entry") if args.lua_only else ("lua", "plain", "entry")
    binaries = {k: str(getattr(args, k).resolve(strict=True)) for k in keys}
    # A child keeps an ignored SIGPIPE, which Python sets for itself.
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    failures = []
    total = 0

    def check(name, passed, detail):
        if not passed:
            failures.append(name)
            print(f"FAIL {name}: {detail}")

    with tempfile.TemporaryDirectory() as cwd:
        host = Path(cwd, "host")
        host.write_text(HOST)
        host.chmod(0o755)
        for name, peers, command in CASES:
            if args.lua_only:
                if "lua" not in peers:
                    continue
                peers = LUA
            total += 1
            rows = {k: shell(binaries[k], command, cwd) for k in (*peers, "entry")}
            for peer in peers:
                # Diagnostics of C Lua name another program and add tracebacks.
                size = 2 if peer == "lua" else 3
                check(name, rows[peer][:size] == rows["entry"][:size], rows)
        probes = ((terminal, LUA),) if args.lua_only else ((terminal, BOTH), (interrupt, PLAIN))
        for probe, peers in probes:
            total += 1
            rows = {k: probe(binaries[k], cwd) for k in (*peers, "entry")}
            check(probe.__name__, all(rows[k] == rows["entry"] for k in peers), rows)
        if not args.lua_only:
            # Without the Rust handler the guard page still has to stop the process.
            command = 'ulimit -c 0; ulimit -s 64; exec "$1" -e "$NEST"'
            status = shell(binaries["entry"], command, cwd)[0]
            check("stack-guard", status == -signal.SIGSEGV, status)
            total += 1
    print(f"C entry: {total - len(set(failures))}/{total} cases passed")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
