"""Compile the wire assumptions of the Rust proofs against the pinned C headers."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LAYOUT = {"OP": (0, 7), "A": (7, 8), "B": (16, 8), "C": (24, 8),
          "vB": (16, 6), "vC": (22, 10), "Bx": (15, 17),
          "Ax": (7, 25), "sJ": (7, 25)}


def check(src):
    rust = (ROOT / "src/opcode.rs").read_text(encoding="utf8")
    block, = re.findall(r"^opcodes! \{\n(.*?)^\}", rust, re.S | re.M)
    values = {"NUM_OPCODES": 85, "POS_k": 15, "OFFSET_sC": 127,
              "OFFSET_sBx": 65535, "OFFSET_sJ": 16777215, "sizeof(Instruction)": 4}
    values.update({"sizeof(Table)": 48, "sizeof(Node)": 24, "sizeof(Value)": 8,
                   "sizeof(unsigned)": 4, "sizeof(Node *)": 8,
                   "sizeof(Proto)": 128, "LUA_VPROTO": 10,
                   "offsetof(LClosure, upvals)": 32, "sizeof(UpVal *)": 8, "sizeof(UpVal)": 40,
                   "offsetof(CClosure, upvalue)": 32, "sizeof(TValue)": 16,
                   "offsetof(TString, contents)": 24, "offsetof(TString, falloc)": 32,
                   "LUAI_MAXSHORTLEN": 40, "sizeof(TString)": 48,
                   "offsetof(Udata0, bindata)": 32, "offsetof(Udata, uv)": "(_Alignof(UValue) == 16 ? 48 : 40)",
                   "sizeof(UValue)": 16})
    for field, (start, size) in LAYOUT.items():
        values["POS_" + field] = start
        values["SIZE_" + field] = size
    lines = block.splitlines()
    if len(lines) != values["NUM_OPCODES"]:
        raise ValueError("unexpected Rust opcode count")
    for index, line in enumerate(lines):
        match = re.fullmatch(r'\s*(\w+) => "([A-Z0-9]+)",', line)
        if not match:
            raise ValueError(line)
        variant, name = match.groups()
        if name != ("SELF" if variant == "SelfOp" else variant.upper()) or "OP_" + name in values:
            raise ValueError(line)
        values["OP_" + name] = index
    unit = '#include <stddef.h>\n#include "lobject.h"\n#include "lstring.h"\n#include "lopcodes.h"\n' + "".join(
        f'_Static_assert({field} == {value}, "{field}");\n'
        for field, value in values.items())
    subprocess.run(["cc", "-std=c11", "-I", src, "-x", "c", "-fsyntax-only", "-"],
                   input=unit, text=True, check=True)
    # Compare against the real C macros independently of the CBMC contracts.
    unit += """
#include "bounds.h"
#include <assert.h>
int main(void) {
    for (size_t n = 0; n <= UINT16_MAX; ++n) {
        size_t offset = udatamemoffset(n);
        size_t align = _Alignof(UValue);
        assert(userdata_offset(n, align) == offset);
        assert(userdata_bytes(n, align, 17) == sizeudata(n, 17));
        assert(userdata_bytes(n, align, MAX_SIZE - offset) == MAX_SIZE);
        assert(userdata_bytes(n, align, MAX_SIZE - offset + 1) == 0);
        if (n <= LUAI_MAXSHORTLEN) assert(string_allocation(n) == sizestrshr(n));
        else assert(string_allocation(n) == offsetof(TString, falloc) + n + 1);
    }
    assert(string_allocation(MAX_SIZE - sizeof(TString)) == 0);
    assert(string_allocation(MAX_SIZE - sizeof(TString) - 1) != 0);
    return 0;
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "layout"
        subprocess.run(["cc", "-std=c11", "-I", src, "-I", ROOT / "c-host",
                        "-x", "c", "-", "-o", probe], input=unit, text=True, check=True)
        subprocess.run([probe], check=True)
    print(f"Lua instruction layout and {len(lines)} opcode names match the C headers")


if __name__ == "__main__":
    check(sys.argv[1])

