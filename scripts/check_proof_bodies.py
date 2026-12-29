"""Check that Verus executable kernels agree with ordinary Rust.

Methods use four spaces of indentation. Signatures may span multiple lines.
Verus counterparts may prefix proof statements, followed by the complete
executable body. Compare the latter verbatim after removing outer indentation.
No mutation test reads this file or the Verus sources.
"""
from pathlib import Path
import re
from textwrap import dedent, indent

ROOT = Path(__file__).resolve().parents[1]
KERNELS = [
    ("table", "unpack", "unpack_offset"),
    ("ops", "floor", "floor_pair"),
    ("gc_edges", "bitmap", "entry_edges"),
    ("gc_edges", "bitmap", "slot"),
    ("gc_edges", "bitmap", "object"),
    ("register_loop", "batch", "batch"),
    ("numeric_loop", "loops", "integer_remaining"),
    ("numeric_loop", "loops", "integer_next"),
]


def check(module, model, name):
    rust = (ROOT / "src" / f"{module}.rs").read_text(encoding="utf8")
    verus = (ROOT / "verification" / f"{model}.rs").read_text(encoding="utf8")
    if model == "bitmap":
        objects = (ROOT / "src/gc.rs").read_text(encoding="utf8")
        enum = r"^pub\(super\) enum Object \{\n.*?^\}$"
        definitions = re.findall(enum, objects, re.M | re.S)
        if len(definitions) != 1 or definitions != re.findall(enum, verus, re.M | re.S):
            raise ValueError("Object variants mismatch")
    if name == "entry_edges":
        enum = r"^pub\(super\) enum Target \{\n.*?^\}$"
        definitions = re.findall(enum, rust, re.M | re.S)
        if len(definitions) != 1 or definitions != re.findall(enum, verus, re.M | re.S):
            raise ValueError("Target variants mismatch")
    if name == "batch":
        enum = r"^enum Update \{\n.*?^\}$"
        definitions = re.findall(enum, rust, re.M | re.S)
        if len(definitions) != 1 or definitions != re.findall(enum, verus, re.M | re.S):
            raise ValueError("Update variants mismatch")
        methods = re.findall(r"^    fn batch\(.*?^    \}$", rust, re.M | re.S)
        if len(methods) != 1:
            raise ValueError("expected exactly one batch method")
        rust = dedent(methods[0])
    signatures = re.findall(rf"^((?:pub\(super\) )?fn {name}\(.*?\) -> )([^\n]+?) \{{\n(.*?)^\}}$", rust, re.M | re.S)
    if len(signatures) != 1:
        raise ValueError(f"{name} expected exactly one Rust function")
    head, ty, body = signatures[0]
    head = indent(head, "    ")
    pattern = (
        rf"^{re.escape(head)}\(\w+: {re.escape(ty)}\)\n"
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
