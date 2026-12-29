"""Check that Verus executable kernels agree with ordinary Rust.

Each kernel is a top-level free function with a one-line signature. Its
Verus counterpart may prefix proof statements, followed by the complete
executable body. Compare the latter verbatim after removing outer indentation.
No mutation test reads this file or the Verus sources.
"""
from pathlib import Path
import re
from textwrap import dedent

ROOT = Path(__file__).resolve().parents[1]
KERNELS = [
    ("ops", "floor", "floor_pair"),
    ("numeric_loop", "loops", "integer_remaining"),
    ("numeric_loop", "loops", "integer_next"),
]


def check(module, model, name):
    rust = (ROOT / "src" / f"{module}.rs").read_text(encoding="utf8")
    verus = (ROOT / "verification" / f"{model}.rs").read_text(encoding="utf8")
    signatures = re.findall(rf"^(fn {name}\([^\n]+\) -> )(.+?) \{{\n(.*?)^\}}$", rust, re.M | re.S)
    if len(signatures) != 1:
        raise ValueError(f"{name} expected exactly one Rust function")
    head, ty, body = signatures[0]
    pattern = (
        rf"^    {re.escape(head)}\(\w+: {re.escape(ty)}\)\n"
        r"(?:(?!^    \}).)*?^        // START RUST\n"
        r"(.*?)^        // END RUST\n    \}$"
    )
    matches = re.findall(pattern, verus, re.S | re.M)
    if len(matches) != 1 or dedent(matches[0]) != dedent(body):
        raise ValueError(f"{name} mismatch between src/{module}.rs and verification/{model}.rs")
    print(f"{name} matches")


if __name__ == "__main__":
    for entry in KERNELS:
        check(*entry)
