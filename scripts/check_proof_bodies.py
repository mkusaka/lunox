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
    ("lowering", "fragments/lowering", "emit_register"),
    ("storage", "migration", "migration_slot"),
    ("storage", "migration", "guest_storage"),
    ("host_copies", "copies", "shared_identity"),
    ("host_copies", "copies", "next_copy"),
    ("host_copies", "copies", "owner_alive"),
    ("host_copies", "copies", "retain_copy"),
    ("bytevm", "fragments/constructor", "list_key"),
    ("bytevm", "concat", "concat_pair"),
    ("vm", "selection", "select_offset"),
    ("table_growth", "identity", "slot_key"),
    ("table_growth", "identity", "array_offset"),
    ("storage", "identity", "dense_run"),
    ("numeric_loop", "register", "integer_remaining"),
    ("numeric_loop", "register", "integer_next"),
    ("bytevm", "register", "result_end"),
    ("bytevm", "register", "split_range"),
    ("bytevm", "open_results", "adopt_prefix"),
    ("bytevm", "open_results", "return_len"),
    ("bytevm", "open_results", "split_holes"),
    ("validate", "register", "branch_target"),
    ("validate", "flow", "top_flow"),
    ("validate", "flow", "advance_top"),
    ("validate", "flow", "check_entry"),
    ("bytevm", "flow", "open_top"),
    ("bytevm", "flow", "result_end"),
    ("validate", "flow", "branch_target"),
    ("validate", "flow", "loop_matches"),
    ("bytevm", "flow", "fetch_word"),
    ("bytevm", "flow", "fetch_extra"),
    ("bytevm", "flow", "fetch_arithmetic"),
    ("bytevm", "flow", "jump_pc"),
    ("bytevm", "flow", "paired_jump"),
    ("validate", "frame", "register_span"),
    ("bytevm", "register", "primitive_integer"),
    ("bytevm", "fragments/fallback", "arithmetic_operands"),
    ("ops", "register", "shift"),
    ("string_call", "string_batch", "transform_batch"),
    ("string_call", "string_batch", "transform_needed"),
    ("table", "unpack", "unpack_offset"),
    ("ops", "floor", "floor_pair"),
    ("gc", "finalization", "pend_finalizer"),
    ("gc", "finalization", "begin_finalization"),
    ("bytevm", "finalization", "pop_from"),
    ("gc_edges", "bitmap", "entry_edges"),
    ("gc_edges", "bitmap", "endpoint_live"),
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
    if name in ("batch", "pop_from"):
        methods = re.findall(rf"^    fn {name}\(.*?^    \}}$", rust, re.M | re.S)
        if len(methods) != 1:
            raise ValueError(f"expected exactly one {name} method")
        rust = dedent(methods[0])
    # The last return arrow on the signature line belongs to the kernel.
    # A callback parameter such as FnOnce(Object) -> bool also has one.
    signatures = re.findall(rf"^((?:pub\((?:super|crate)\) )?fn {name}\(.*?\) -> )((?:(?!\) -> )[^\n])+?) \{{\n(.*?)^\}}$", rust, re.M | re.S)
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


def check_register_fragment():
    source = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
    opcode = (ROOT / "src/opcode.rs").read_text(encoding="utf8")
    model = (ROOT / "verification/register.rs").read_text(encoding="utf8")
    # The model uses only a subset of the opcode enum and omits const
    # evaluation. Compare the discriminants and operand method bodies.
    names = re.findall(r'^    (\w+) => "[A-Z0-9]+",$', opcode, re.M)
    tags = re.findall(r"^            (\d+) => Ok\(Opcode::(\w+)\),$", model, re.M)
    if (len(names) != 85 or names[46:49] != ["Mmbin", "Mmbini", "Mmbink"]
            or names[84] != "Extraarg"):
        raise ValueError("opcode list changed")
    # Each variant must occur exactly once in the decoder contract and
    # once in its executable body, at the same wire discriminant.
    variants = re.findall(r"enum Opcode \{([^}]+)\}", model)
    if len(variants) != 1:
        raise ValueError("expected one register proof opcode enum")
    expected = [name.strip() for name in variants[0].split(",") if name.strip()]
    if sorted(name for _, name in tags) != sorted(expected * 2):
        raise ValueError("register proof wire tag coverage mismatch")
    bindings = ["Getupval", "Setupval", "Gettabup", "Gettable", "Geti",
                "Getfield", "Settabup", "Settable", "Seti", "Setfield"]
    if names[9:19] != bindings or names[20] != "SelfOp":
        raise ValueError("binding model wire numbers changed")
    if names[68:73] != ["Call", "Tailcall", "Return", "Return0", "Return1"]:
        raise ValueError("call model wire numbers changed")
    if names[26:28] != ["Powk", "Divk"] or names[38:40] != ["Pow", "Div"]:
        raise ValueError("numeric model wire numbers changed")
    if names[53] != "Concat" or names[76] != "Tforcall":
        raise ValueError("string or iterator model wire number changed")
    if names[79:84] != ["Closure", "Vararg", "Getvarg", "Errnnil", "Varargprep"]:
        raise ValueError("closure or variadic wire numbers changed")
    # The fallback model produces an index into the runtime event list.
    helpers = re.findall(r"fn arithmetic_helper\(.*?^    \}", source, re.M | re.S)
    if len(helpers) != 1:
        raise ValueError("expected one arithmetic helper")
    order = re.findall(r"let original = \[(.*?)\];", helpers[0], re.S)
    events = ["+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>"]
    codegen = (ROOT / "src/codegen.rs").read_text(encoding="utf8")
    mapping = re.findall(r"^    fn arithmetic\(.*?^    \}", codegen, re.M | re.S)
    expected = [f'            "{op}" => {event},' for event, op in enumerate(events, 6)]
    if (len(mapping) != 1 or mapping[0].splitlines()[2:-3] != expected
            or names[34:46] != ["Add", "Sub", "Mul", "Mod", "Pow", "Div",
                                "Idiv", "Band", "Bor", "Bxor", "Shl", "Shr"]):
        raise ValueError("compiler arithmetic event order changed")
    if (len(order) != 1 or re.findall(r'"([^"]+)"', order[0]) != events
            or helpers[0].count(".checked_sub(6)") != 1):
        raise ValueError("arithmetic fallback event order changed")
    meta = (ROOT / "src/meta.rs").read_text(encoding="utf8")
    fallback = re.findall(r"fn prepare_binary_fallback\(.*?^    \}", meta, re.M | re.S)
    methods = ("add", "sub", "mul", "mod", "pow", "div", "idiv",
               "band", "bor", "bxor", "shl", "shr")
    if len(fallback) != 1:
        raise ValueError("expected one binary fallback")
    for op, method in zip(events, methods, strict=True):
        if fallback[0].splitlines().count(f'            "{op}" => "__{method}",') != 1:
            raise ValueError(f"binary method changed for {op}")
    priority = """let Some(f) = self
            .metamethod(&a, event)
            .or_else(|| self.metamethod(&b, event))"""
    if fallback[0].count(priority) != 1:
        raise ValueError("binary metamethod priority changed")
    if names[19] != "Newtable" or names[78] != "Setlist":
        raise ValueError("constructor wire numbers changed")
    for tag, name in tags:
        if names[int(tag)] != name:
            raise ValueError(f"wrong wire tag for {name}")
    ops = (ROOT / "src/ops.rs").read_text(encoding="utf8")
    for text in (ops, model):
        if text.count("    !matches!(v, Nil | Bool(false))\n") != 1:
            raise ValueError("register proof truth test mismatch")
    flow = (ROOT / "verification/flow.rs").read_text(encoding="utf8")
    projected = re.findall(r"^            (\d+) => Ok\(Opcode::(\w+)\),$", flow, re.M)
    expected_flow = ("Jmp", "Mmbin", "Mmbini", "Mmbink", "Call", "Tailcall", "Return",
                     "Tforloop", "Setlist", "Vararg", "Varargprep", "Extraarg")
    if (sorted(name for _, name in projected) != sorted(expected_flow * 2)
            or any(names[int(tag)] != name for tag, name in projected)):
        raise ValueError("open-list proof wire projection changed")
    for field in ("a", "b", "c", "vb", "vc", "bx", "ax", "sbx", "sj", "sc", "sb", "k"):
        rust = re.findall(rf"^    pub const fn {field}\(self\) -> (\w+) \{{\n(.*?)^    \}}$", opcode, re.M | re.S)
        proof = re.findall(rf"^    fn {field}\(self\) -> \(\w+:(\w+)\)\n.*?^    \{{\n(.*?)^    \}}$", model, re.M | re.S)
        if len(rust) != 1 or rust != proof:
            raise ValueError(f"register proof: {field} mismatch")
        if field in ("a", "b", "c", "vb", "bx", "ax", "sj"):
            accessor = re.findall(rf"^    fn {field}\(self\) -> \(\w+:(\w+)\)\n.*?^    \{{\n(.*?)^    \}}$", flow, re.M | re.S)
            if rust != accessor:
                raise ValueError(f"flow proof: {field} mismatch")

    # Compare full selected match arms after removing common indentation.
    # The proof supplies simplified frame accessors, not the Rc/RefCell heap.
    for name in ("Move", "Loadi", "Loadk", "Loadkx", "Loadfalse", "Jmp", "Test", "Tforloop"):
        def arm(text, spaces):
            pad = " " * spaces
            pattern = rf"^{pad}Opcode::{name}\b[^\n]*?=> (?:\{{\n.*?^{pad}\}}|[^\n]+,)$"
            matches = re.findall(pattern, text, re.M | re.S)
            if len(matches) != 1:
                raise ValueError(f"expected one {name} dispatch arm")
            return dedent(matches[0])

        if arm(source, 16) != arm(model, 8):
            raise ValueError(f"register proof: {name} dispatch mismatch")
    print("register wire tags, operand methods and selected dispatch arms match")


if __name__ == "__main__":
    check_register_fragment()
    for entry in KERNELS:
        check(*entry)
