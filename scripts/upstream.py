"""Run the Lua 5.5.1 basic suite, or inventory individual parser results."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SUITE = ROOT / "target/reference/lua-5.5.1-tests"
RELEASE = ROOT / "target/release"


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
    parser.add_argument("--inventory", action="store_true",
                        help="Run syntax checks only. Do not infer semantic compatibility.")
    args = parser.parse_args()
    if not (SUITE / "all.lua").exists():
        parser.error("first run bash scripts/reference.sh")
    with tempfile.TemporaryDirectory() as temp:
        working = Path(temp) / "tests"
        shutil.copytree(SUITE, working)
        if args.inventory:
            paths = sorted(working.glob("*.lua"))
            passed = 0
            for path in paths:
                status = invoke([RELEASE / "lunoxc", "-p", path.name], working)
                print(path.name, status.replace(temp, "<tmp>"))
                passed += status == "pass"
            print(f"Parsed {passed}/{len(paths)} suite files")
            return int(passed != len(paths))
        status = invoke([RELEASE / "lunox", "--allow-files", "-e", "_U=true", "all.lua"], working)
        print("Lua basic suite:", status.replace(temp, "<tmp>"))
        return int(status != "pass")


if __name__ == "__main__":
    raise SystemExit(main())
