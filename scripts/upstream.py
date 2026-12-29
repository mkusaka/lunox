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


def invoke(command, cwd):
    try:
        result = subprocess.run(command, cwd=cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=120, check=False)
    except subprocess.TimeoutExpired:
        return "timeout"
    if result.returncode == 0:
        return "pass"
    message = result.stderr.decode(errors="replace").strip().splitlines()
    return message[-1][:160] if message else f"exit {result.returncode}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compile-inventory", action="store_true",
                      help="Compile each source and load the binary with Lua without executing it.")
    mode.add_argument("--inventory", action="store_true",
                        help="Run syntax checks only. Do not infer semantic compatibility.")
    args = parser.parse_args()
    if not (SUITE / "all.lua").exists():
        parser.error("first run bash scripts/reference.sh")
    with tempfile.TemporaryDirectory() as temp:
        working = Path(temp) / "tests"
        shutil.copytree(SUITE, working)
        if args.inventory or args.compile_inventory:
            if args.compile_inventory and not LUA.exists():
                parser.error("first build the reference Lua executable")
            paths = sorted(working.glob("*.lua"))
            passed = 0
            for path in paths:
                if args.compile_inventory:
                    status = invoke([RELEASE / "lunoxc", "-o", "inventory.luac", path.name], working)
                    if status == "pass":
                        status = invoke([LUA, "-E", "-e",
                                         'assert(loadfile("inventory.luac", "b"))'], working)
                else:
                    status = invoke([RELEASE / "lunoxc", "-p", path.name], working)
                print(path.name, status.replace(temp, "<tmp>"))
                passed += status == "pass"
            action = "Compiled and loaded" if args.compile_inventory else "Parsed"
            print(f"{action} {passed}/{len(paths)} suite files")
            return int(passed != len(paths))
        status = invoke([RELEASE / "lunox", "--allow-files", "-e", "_U=true", "all.lua"], working)
        print("Lua basic suite:", status.replace(temp, "<tmp>"))
        return int(status != "pass")


if __name__ == "__main__":
    raise SystemExit(main())
