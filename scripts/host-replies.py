"""Keep C dispatch aligned with the worker's typed reply codes."""

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def generate(rust, client):
    body, = re.findall(r"enum Reply \{(.*?)\n\}", rust, re.S)
    entries = [line.strip() for line in body.splitlines() if line.strip()]
    lines = [
        "/* Generated from src/host_reply.rs by scripts/host-replies.py. */",
        "enum LunoxReply {",
    ]
    codes = set()
    names = set()
    for entry in entries:
        if entry == '#[cfg(target_os = "linux")]':
            continue
        match = re.fullmatch(r"(\w+) = (-?\d+),", entry)
        if not match:
            raise ValueError(f"Expected explicit reply number: {entry}")
        variant, value = match.groups()
        name = "LX_" + re.sub(r"([a-z])([A-Z])", r"\1_\2", variant).upper()
        if name in names or int(value) in codes:
            raise ValueError(f"Duplicate reply: {entry}")
        codes.add(int(value))
        names.add(name)
        lines.append(f"    {name} = {value},")
    if not codes or not all(-(2**31) <= code < 2**31 for code in codes):
        raise ValueError("Expected C enum values in signed int range")
    if re.search(r"\bstatus\s*[!=<>]=?\s*\d{3,}\b", client):
        raise ValueError("Use named worker replies in client.c")
    dispatch = set(re.findall(r"\bstatus\s*[!=]=\s*(LX_\w+)", client))
    if names != dispatch:
        raise ValueError(f"Reply mismatch in C dispatch: {sorted(names ^ dispatch)}")
    return "\n".join([*lines, "};", ""])


def check(rust, client, header):
    if header != generate(rust, client):
        raise ValueError("Stale C reply header. Run python3 scripts/host-replies.py")


def check_mutations(rust, client, header):
    # Reproduce the collision between a fixed string literal and a file seek.
    for mutation, source, dispatch, generated in [
        ("collision", rust.replace("FileOperation = 210", "FileOperation = 206"), client, header),
        ("implicit number", rust.replace("FileOperation = 210", "FileOperation"), client, header),
        ("stale header", rust, client, header.replace("LX_FILE_OPERATION = 210", "LX_FILE_OPERATION = 206")),
        ("missing dispatch", rust, client.replace("LX_FILE_OPERATION", "LX_FIXED_LITERAL"), header),
        ("numeric dispatch", rust, client + "\nif (status == 206) abort();", header),
    ]:
        try:
            check(source, dispatch, generated)
        except ValueError:
            continue
        raise ValueError(f"Guard accepted mutation: {mutation}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rust = (ROOT / "src/host_reply.rs").read_text()
    client = (ROOT / "c-host/client.c").read_text()
    path = ROOT / "c-host/replies.inc"
    if args.check:
        header = path.read_text()
        check(rust, client, header)
        check_mutations(rust, client, header)
    else:
        path.write_text(generate(rust, client))


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        raise SystemExit(str(error)) from error
