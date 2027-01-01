"""Run the Lua 5.5.1 basic suite, or inventory individual parse and compile results."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SUITE = ROOT / "target/reference/lua-5.5.1-tests"
RELEASE = ROOT / "target/release"
LUA = ROOT / "target/reference/lua-5.5.1/src/lua"


def invoke(command, cwd, timeout=120, marker=None):
    try:
        result = subprocess.run(command, cwd=cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return "timeout"
    if result.returncode == 0:
        if marker is not None and marker not in result.stdout.splitlines():
            return "missing completion marker"
        return "pass"
    message = result.stderr.decode(errors="replace").strip().splitlines()
    if message and Path(command[0]).name == "lua":
        # Lua writes a traceback after the diagnostic. Strip the binary
        # path before truncation so even a long checkout path stays private.
        detail = message[0].replace(str(command[0]), "lua")[:160]
        return f"exit {result.returncode}: {detail}"
    detail = message[-1][:160] if message else "no diagnostic"
    return f"exit {result.returncode}: {detail}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compile-inventory", action="store_true",
                      help="Cross-load Lunox and reference chunks without executing them.")
    mode.add_argument("--inventory", action="store_true",
                        help="Run syntax checks only. Do not infer semantic compatibility.")
    mode.add_argument("--large", action="store_true",
                      help="Run big and verybig without the portable suite's reduced limits.")
    mode.add_argument("--individual", nargs="+", metavar="TEST",
                      help="Run named portable tests in fresh VMs. This does not replace all.lua.")
    parser.add_argument("--lua", type=Path, default=LUA)
    args = parser.parse_args()
    lua = args.lua.resolve()
    if not (SUITE / "all.lua").exists():
        parser.error("first run bash scripts/reference.sh")
    with tempfile.TemporaryDirectory() as temp:
        working = Path(temp) / "tests"
        shutil.copytree(SUITE, working)
        if args.large:
            # big.lua expects the caller to resume its coroutine after
            # receiving 'b'. verybig.lua needs a writable scratch file.
            commands = {
                "big": ["--allow-files", "-e",
                        'local f=coroutine.wrap(assert(loadfile("big.lua"))); '
                        'assert(f()=="b"); assert(f()=="a")'],
                "verybig": ["--temp-files", "verybig.lua"],
            }
            passed = 0
            for name, flags in commands.items():
                status = invoke([RELEASE / "lunox", *flags], working, timeout=300)
                print(name, status.replace(temp, "<tmp>"), flush=True)
                passed += status == "pass"
            return int(passed != len(commands))
        if args.individual:
            if len(set(args.individual)) != len(args.individual):
                parser.error("duplicate test")
            prelude = "_U=true;_soft=true;_port=true;_nomsg=true;function Message() end"
            passed = 0
            for name in args.individual:
                if not name.isalnum() or not (working / (name + ".lua")).is_file():
                    parser.error("expected a suite test name without extension")
                capability = "--temp-files" if name == "files" else "--allow-files"
                status = invoke([RELEASE / "lunox", capability, "-e", prelude,
                                 name + ".lua"], working)
                print(name, status.replace(temp, "<tmp>"), flush=True)
                passed += status == "pass"
            print(f"Executed {passed}/{len(args.individual)} selected scripts")
            return int(passed != len(args.individual))
        if args.inventory or args.compile_inventory:
            if args.compile_inventory and not lua.exists():
                parser.error("first build the reference Lua executable")
            paths = sorted(working.glob("*.lua"))
            passed = 0
            for path in paths:
                if args.compile_inventory:
                    status = invoke([RELEASE / "lunoxc", "-o", "inventory.luac", path.name], working)
                    if status == "pass":
                        # Cross-load in both directions. string.dump retains
                        # prototype structure without running any suite code.
                        dump = """
                            assert(loadfile("inventory.luac", "b"))
                            local f = assert(loadfile(arg[1], "t"))
                            for _,strip in ipairs({false, true}) do
                              local out = assert(io.open(tostring(strip)..".luac", "wb"))
                              assert(out:write(string.dump(f, strip)))
                              assert(out:close())
                            end
                        """
                        status = invoke([lua, "-E", "-e", dump, "-", path.name], working)
                    for chunk in ("false.luac", "true.luac"):
                        if status == "pass":
                            status = invoke([RELEASE / "lunoxc", "-p", chunk], working)
                else:
                    status = invoke([RELEASE / "lunoxc", "-p", path.name], working)
                print(path.name, status.replace(temp, "<tmp>"))
                passed += status == "pass"
            action = "Compiled and loaded" if args.compile_inventory else "Parsed"
            print(f"{action} {passed}/{len(paths)} suite files")
            return int(passed != len(paths))
        if not lua.exists():
            parser.error("first build the reference Lua executable")
        reference = Path(temp) / "reference"
        shutil.copytree(SUITE, reference)
        baseline = invoke([lua, "-E", "-e", "_U=true", "all.lua"], reference,
                          timeout=600, marker=b"final OK !!!")
        print("Reference basic suite:", baseline.replace(temp, "<tmp>"), flush=True)
        status = invoke([RELEASE / "lunox", "--allow-files", "--temp-files", "-e",
                         "_U=true", "all.lua"], working, timeout=600, marker=b"final OK !!!")
        print("Lua basic suite:", status.replace(temp, "<tmp>"))
        return int(status != "pass" or baseline != "pass")


if __name__ == "__main__":
    raise SystemExit(main())
