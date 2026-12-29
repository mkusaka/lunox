"""Run the pinned heavy.lua table exhaustion case in bounded Linux processes."""
import argparse
from pathlib import Path
import re
import resource
import subprocess
import tempfile

from upstream import LUA, RELEASE, SUITE

LIMIT = 48 << 20


def bound_process():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT))


def check(vm, program):
    result = subprocess.run(
        [vm, "-E", program], capture_output=True, timeout=90,
        preexec_fn=bound_process, check=True,
    )
    # The script prints the error object instead of asserting its type.
    # Reject crashes, unprotected errors, early exits and unrelated errors.
    lines = result.stdout.splitlines()
    size = re.search(rb"^size:\s*([0-9]+)$", result.stdout, re.MULTILINE)
    if (not lines or lines[-1] != b"OK" or not size or int(size[1]) < 1
            or not re.search(rb"^expected error:\s*(?:[^\n]*: )?not enough memory$",
                             result.stdout, re.MULTILINE)):
        raise SystemExit(f"{vm.name} failed to recover from table exhaustion")
    print(f"heavy.lua {vm.name} {program.name} caught allocation failure at {int(size[1])} entries")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=RELEASE)
    parser.add_argument("--lua", type=Path, default=LUA)
    args = parser.parse_args()
    source = SUITE / "heavy.lua"
    with tempfile.TemporaryDirectory() as directory:
        programs = [source]
        for compiler in [args.lua.with_name("luac"), args.bin_dir / "lunoxc"]:
            program = Path(directory) / (compiler.name + ".luac")
            subprocess.run([compiler, "-o", program, source], check=True, timeout=30)
            programs.append(program)
        for vm in [args.lua, args.bin_dir / "lunox"]:
            for program in programs:
                check(vm, program)


if __name__ == "__main__":
    main()
