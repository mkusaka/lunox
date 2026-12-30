"""Partition compiler-discovered library proofs from the clean CI checkout."""
import json
from pathlib import Path
import re
import subprocess
import sys


def inventory(root):
    groups = []
    for path in root.rglob("*.kani-metadata.json"):
        unit = json.loads(path.read_text())
        if unit["crate_name"] == "lunox":
            groups.append([h["pretty_name"] for h in unit["proof_harnesses"]])
    if len(groups) != 1:
        raise ValueError("expected one Lunox library in the fresh Kani target")
    names = groups[0]
    if not all(isinstance(n, str) and n for n in names) or len(names) != len(set(names)):
        raise ValueError("missing or duplicate proof name")
    return sorted(names)


def partition(names, index):
    if index not in range(3) or len(names) < 3:
        raise ValueError("invalid shard or incomplete harness inventory")
    return names[index::3]


def verify_output(log, selected):
    # Kani's status alone cannot detect one miss in several --harness filters.
    started = re.findall(r"Checking harness (.+?)\.\.\.", log)
    if sorted(started) != sorted(selected):
        raise ValueError("executed harnesses differ from compiler inventory")


def main(index):
    base = ["cargo", "kani", "--lib", "--no-default-features"]
    subprocess.run([*base, "--only-codegen"], check=True)
    names = inventory(Path("target"))
    selected = partition(names, index)
    print(f"Shard {index} selected {len(selected)} of {len(names)} proofs", flush=True)
    args = [arg for name in selected for arg in ("--harness", name)]
    cmd = [*base, "--jobs=2", "--output-format=terse", "--exact", *args]
    lines = []
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as run:
        for line in run.stdout:
            print(line, end="", flush=True)
            if "Checking harness " in line:
                lines.append(line)
        if run.wait():
            return 1
    verify_output("".join(lines), selected)
    return 0


if __name__ == "__main__":
    sys.exit(main(int(sys.argv[1])))
