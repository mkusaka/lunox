"""Compare Lua 5.5.1 and Lunox on the unreduced portable all.lua suite.

--complete probes remaining safe non-portable branches in fresh VMs and
fails if any tests still require unavailable capabilities. The default probes never launch
a shell. --native-dir explicitly enables trusted Unix integration tests,
including real child processes and signals. Neither mode runs heavy.lua.
--nonportable includes a labelled files.lua probe on a temporary copy
with the command block disabled. The portable all.lua run uses pristine files.
--individual runs isolated diagnostics, not a substitute for all.lua.
"""
import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from upstream import LUA, RELEASE, SUITE

# Execution order and load modes in Lua 5.5.1 all.lua.
ORDER = ("main gc db calls strings literals tpack attrib gengc locals constructs code "
         "big cstack nextvar pm utf8 api memerr events vararg closure coroutine goto "
         "errors math sort bitwise verybig files").split()
INTERNAL = {"api", "code", "memerr"}
STRIPPED = {"code", "goto", "sort", "verybig"}
SOURCE = {"gc", "strings", "literals"}
EXTRA = ("strings", "attrib", "gc", "math", "files-platform")
COMMAND_GUARD = b"if not _port then\n  local progname"
FINISH = b"final OK !!!"
MARKER = re.compile(rb"\*{5} FILE '([a-z0-9]+)\.lua'\*{5}|testing strings and string library|testing scanner")
DIRECT = {b"testing strings and string library": "strings", b"testing scanner": "literals"}
PRELUDE = "os.execute=nil; io.popen=nil; _soft=false; _port="
CAPABILITY = b"testC unavailable"


@dataclass
class Result:
    status: str
    output: bytes

    @property
    def passed(self):
        return self.status == "pass"


def markers(data):
    return [m[1].decode() if m[1] else DIRECT[m[0]] for m in MARKER.finditer(data)]


def summarize(result, name):
    output = result.stdout
    if result.returncode:
        # Do not expose executable paths, random temporary names or stack dumps.
        location = re.search(rb"\b([a-z0-9]+\.lua:\d+):", result.stderr)
        where = " at " + location[1].decode() if location else ""
        detail = ""
        if b"expected a single virtual filename" in result.stderr:
            detail = " (flat virtual filesystem)"
        elif b"module 'lib2-v2' not found" in result.stderr:
            detail = " (native test library lib2-v2 unavailable)"
        return Result(f"exit {result.returncode}{where}{detail}", output)
    if CAPABILITY in output.splitlines():
        return Result("unavailable (T.testC)", output)
    if FINISH not in output.splitlines():
        return Result("missing final marker", output)
    if name == "all" and markers(output) != ORDER:
        return Result("unexpected file sequence", output)
    if b"skipping file tests" in output:
        return Result("file tests skipped", output)
    return Result("pass", output)


def files_platform(source):
    # The non-blocking pipe test is also guarded by T.nonblock. Set T=nil
    # in the prelude. Leave every line number in the diagnostic copy intact.
    if source.count(COMMAND_GUARD) != 1:
        raise ValueError("unexpected files.lua subprocess guard")
    return source.replace(COMMAND_GUARD, b"if false then\n  local progname")


def internal_references():
    # Static inventory, independent of which branch the interpreter takes.
    for name in ["all", *ORDER]:
        source = (SUITE / f"{name}.lua").read_bytes()
        members = sorted(set(re.findall(rb"\bT\.([a-zA-Z0-9_]+)", source)))
        if members:
            yield name, ", ".join(m.decode() for m in members)


def script(name, portable):
    setup = PRELUDE + ("true;" if portable else "false;")
    if name == "all" and portable:
        return ["-e", setup, "all.lua"]
    if name == "main" or (name in ("files", "all") and not portable):
        raise ValueError("requires unrestricted command execution")
    if name == "files-platform" and not portable:
        setup += "T=nil;"
        name = "files"
    if name not in ORDER:
        raise ValueError("unknown test")
    if name in INTERNAL:
        setup += "if not T or not T.testC then print('testC unavailable'); return end;"
    setup += "debug=nil; function Message(s) print(s) end;"
    setup += f"local f=assert(loadfile('{name}.lua'));"
    if name == "big":
        setup += "f=coroutine.wrap(f); assert(f()=='b'); assert(f()=='a');"
    else:
        if name not in SOURCE:
            strip = "true" if name in STRIPPED else "false"
            setup += f"f=assert(load(string.dump(f,{strip})));"
        expected = {"calls": "deep and deep", "attrib": "27", "locals": "5",
                    "events": "12", "verybig": "10"}.get(name)
        setup += f"assert(f()=={expected});" if expected else "f();"
    return ["-e", setup + "print('final OK !!!')"]


def run(binary, reference, name, portable, timeout, native=None):
    if native and reference and name in INTERNAL:
        binary = native / "testlua"
    if native and name == "attrib" and reference:
        binary = native / "lua"
    args = ["-E"] if reference else ["--allow-files", "--temp-files"]
    if native and name == "attrib" and not reference:
        args += [f"--native-host={native / 'lua'}"]
    args += script(name, portable)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for path in SUITE.glob("*.lua"):
            shutil.copyfile(path, work / path.name)
        if name == "files-platform":
            path = work / "files.lua"
            path.write_bytes(files_platform(path.read_bytes()))
        if native and name == "attrib":
            shutil.copytree(native / "libs", work / "libs")
        (work / "libs/P1").mkdir(parents=True, exist_ok=True)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LUA_")}
        env.update(LC_ALL="C", TZ="UTC")
        try:
            result = subprocess.run([binary, *args], cwd=work, env=env, timeout=timeout,
                                    capture_output=True, input=b"", check=False)
        except subprocess.TimeoutExpired as err:
            return Result("timeout", err.stdout or b"")
        return summarize(result, name)


def coverage(result):
    reached = markers(result.output)
    rows = {}
    for i, name in enumerate(ORDER):
        if reached[:i+1] != ORDER[:i+1]:
            rows[name] = "unconfirmed"
        elif name == "main":
            rows[name] = "skip (shell)"
        elif name in INTERNAL and b"testC not active" in result.output:
            rows[name] = "skip (T)"
        elif i+1 < len(reached) or result.passed:
            rows[name] = "returned"
        else:
            rows[name] = "incomplete"
    return rows


def compare(opts, name, portable):
    results = []
    for engine, binary in [("Lua", opts.lua), ("Lunox", opts.lunox)]:
        if opts.native_dir and name == "code" and engine == "Lunox":
            result = example(opts, "inspect_code", ["code.lua"], b"OK")
        elif opts.native_dir and name in {"api", "memerr"} and engine == "Lunox":
            result = example(opts, "internal", [name + ".lua"], b"OK" if name == "api" else b"Ok")
        else:
            result = run(binary, engine == "Lua", name, portable, opts.timeout, opts.native_dir)
        label = "files.lua (isolated platform checks, command block excluded)" if name == "files-platform" else f"{name}.lua"
        print(f"{label} {engine} {result.status}", flush=True)
        results.append(result)
    if name == "all":
        left, right = map(coverage, results)
        print("File             Lua                Lunox")
        for key in ORDER:
            print(f"{key+'.lua':16} {left[key]:18} {right[key]}")
        print("Returned means the driver advanced. Individual guarded assertions may be skipped.")
        for engine, result in zip(("Lua", "Lunox"), results):
            skips = re.findall(rb">>>\s*([^<>]+?)\s*<<<", result.output)
            for text in skips:
                print(engine, " ".join(text.decode(errors="replace").split()))
    return all(r.passed for r in results)


def example(opts, name, inputs, marker):
    binary = opts.lunox.parent / "examples" / name
    if not binary.is_file():
        return Result(f"unavailable (build example {name})", b"")
    try:
        job = subprocess.run([binary, *(SUITE / p for p in inputs)],
                             cwd=SUITE.parents[1], timeout=opts.timeout,
                             stdin=subprocess.DEVNULL, capture_output=True)
    except subprocess.TimeoutExpired:
        return Result("timeout", b"")
    if job.returncode or marker not in job.stdout.splitlines():
        return Result(f"failed ({name}, exit {job.returncode})", job.stdout)
    return Result("pass", job.stdout)


def host_cases(opts):
    if opts.native_dir is None:
        return blocked_cases()
    from standalone import run as standalone
    try:
        status = standalone(opts.lunox, min(180, opts.timeout), opts.native_dir)
    except subprocess.TimeoutExpired:
        status = "timeout"
    return {
        "main.lua standalone shell and signals": Result(status, b""),
        "files.lua popen, execute and T.nonblock":
            example(opts, "live_files", [], b"live files.lua passed"),
    }


def blocked_cases():
    # These are separate capabilities, not failures of the portable file test.
    # Replace each blocked row with a comparison when a scoped harness exists.
    return {
        "main.lua standalone shell and signals": Result("blocked (shell access disabled)", b""),
        "files.lua popen, execute and T.nonblock": Result("blocked (subprocess access disabled)", b""),
    }


def exit_status(comparisons):
    return int(not comparisons or not all(comparisons))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lua", type=Path, default=LUA)
    parser.add_argument("--lunox", type=Path, default=RELEASE / "lunox")
    parser.add_argument("--timeout", type=int, default=1800, help="seconds per process")
    parser.add_argument("--native-dir", type=Path,
                        help="opt in to native libraries, shell and signal fixtures")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--complete", action="store_true")
    mode.add_argument("--individual", nargs="+", choices=sorted(set(ORDER)-{"main"}))
    mode.add_argument("--nonportable", action="store_true", help="only safe platform-specific probes")
    opts = parser.parse_args()
    if opts.native_dir:
        opts.native_dir = opts.native_dir.resolve()
        if not opts.complete and not opts.nonportable:
            parser.error("--native-dir requires --complete or --nonportable")
        if not all((opts.native_dir / p).is_file() for p in ("lua", "testlua", "libs/lib2-v2.so")):
            parser.error("run bash scripts/native-reference.sh first")
    opts.lua = opts.lua.resolve()
    opts.lunox = opts.lunox.resolve()
    if not all(p.is_file() for p in (opts.lua, opts.lunox, SUITE / "all.lua")):
        parser.error("build the binaries and run scripts/reference.sh first")
    if opts.timeout <= 0 or opts.lua.samefile(opts.lunox):
        parser.error("expected positive timeout and distinct interpreters")
    if opts.individual and len(set(opts.individual)) != len(opts.individual):
        parser.error("duplicate test")
    runs = []
    if not opts.nonportable:
        for name in opts.individual or ["all"]:
            runs.append(compare(opts, name, True))
    if opts.complete or opts.nonportable:
        for name in EXTRA:
            runs.append(compare(opts, name, False))
    if opts.complete:
        for name in sorted(INTERNAL):
            runs.append(compare(opts, name, False))
        print("Internal T member references by file (static inventory, not runtime coverage)")
        for name, members in internal_references():
            print(f"{name}.lua  {members}")
        for name, result in host_cases(opts).items():
            print(name, result.status)
            runs.append(result.passed)
    print(f"Joint successes {sum(runs)}/{len(runs)} requested checks")
    return exit_status(runs)


if __name__ == "__main__":
    raise SystemExit(main())
