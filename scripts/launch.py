"""Linux startup diagnostics, separate from the paired qualification timings."""
import json
import os
from pathlib import Path
import re
import statistics
import subprocess


def protected_relocations(output, page_size):
    """Check the effective GNU/Linux RELRO range for the measured CLI."""
    segments = [line.split() for line in output.splitlines()
                if line.lstrip().startswith("GNU_RELRO ")]
    if len(segments) != 1:
        return False
    # glibc rounds both addresses down. A partial trailing page can
    # contain GOT entries even when the segment advertises full coverage.
    address = int(segments[0][2], 16)
    size = int(segments[0][5], 16)
    start = address // page_size * page_size
    end = (address + size) // page_size * page_size
    required = {".got", ".dynamic"}
    protected = required | {".got.plt", ".data.rel.ro", ".data.rel.ro.local",
                            ".preinit_array", ".init_array", ".fini_array"}
    for line in output.splitlines():
        if not line.lstrip().startswith("[") or "]" not in line:
            continue
        row = line.split("]", 1)[1].split()
        if not row or row[0] not in protected:
            continue
        address = int(row[2], 16)
        size = int(row[4], 16)
        if size:
            if not (start <= address and address + size <= end):
                return False
            required.discard(row[0])
    return not required


def image_layout(output):
    """Size the protected region and major executable data sections in bytes."""
    sizes = {}
    for line in output.splitlines():
        if line.lstrip().startswith("GNU_RELRO "):
            sizes["relro"] = int(line.split()[5], 16)
        elif line.lstrip().startswith("[") and "]" in line:
            row = line.split("]", 1)[1].split()
            if row and row[0] in (".data.rel.ro", ".got", ".got.plt", ".rodata",
                                  ".eh_frame", ".eh_frame_hdr", ".text", ".text.hot",
                                  ".text.unlikely", ".text.startup", ".text.exit", ".text.unknown"):
                sizes[row[0]] = int(row[4], 16)
    return sizes


def elf(path):
    output = subprocess.check_output(
        ["readelf", "-W", "-S", "-l", "-d", str(path)], text=True, env=dict(os.environ, LC_ALL="C")
    )
    loads = [row.split() for row in output.splitlines() if row.lstrip().startswith("LOAD ")]
    sizes = {tag: int(n) for tag, n in re.findall(r"\((RELASZ|RELRSZ|PLTRELSZ)\)\s+(\d+)", output)}
    return {
        "file_bytes": path.stat().st_size,
        "layout_bytes": image_layout(output),
        "load_bytes": sum(int(row[5], 16) for row in loads),
        "exec_bytes": sum(int(row[5], 16) for row in loads if "E" in "".join(row[6:-1])),
        "relocation_bytes": sizes,
        "bind_now": "BIND_NOW" in output or bool(re.search(r"\(FLAGS_1\).*\bNOW\b", output)),
        "relro": "GNU_RELRO" in output,
        "protected_relocations": protected_relocations(output, os.sysconf("SC_PAGE_SIZE")),
    }


def loader(stderr):
    fields = {
        "loader_cycles": "total startup time in dynamic loader",
        "relocation_cycles": "time needed for relocation",
        "load_cycles": "time needed to load objects",
        "relocations": "number of relocations",
        "relative_relocations": "number of relative relocations",
    }
    return {key: int(m[1]) for key, label in fields.items()
            if (m := re.search(r":\s*" + label + r":\s*(\d+)", stderr))}


def sample(path, source, trace):
    import resource
    env = dict(os.environ, LC_ALL="C")
    if trace:
        env["LD_DEBUG"] = "statistics"
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    run = subprocess.run([path, "-"], input=source, capture_output=True, check=True,
                         timeout=10, env=env)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if trace:
        return loader(run.stderr.decode("ascii", errors="replace"))
    return {
        "minor_faults": after.ru_minflt - before.ru_minflt,
        "major_faults": after.ru_majflt - before.ru_majflt,
        "user_us": round((after.ru_utime - before.ru_utime) * 1e6),
        "system_us": round((after.ru_stime - before.ru_stime) * 1e6),
    }


def resident_kib(smaps, executable):
    """Classify resident pages without logging addresses or other paths."""
    groups = {}
    group = None
    for line in smaps.splitlines():
        if re.match(r"^[0-9a-f]+-[0-9a-f]+ ", line):
            row = line.split(None, 5)
            path = row[5] if len(row) == 6 else ""
            if path == executable:
                group = "code" if "x" in row[1] else "writable" if "w" in row[1] else "readonly"
            elif path in ("[heap]", "[stack]"):
                group = path[1:-1]
            else:
                group = "libraries" if path.startswith("/") else "other"
            # A newly linked executable can still have dirty file-backed
            # pages. Anonymous in a file mapping distinguishes private copies.
            groups.setdefault(group, {"rss": 0, "private_dirty": 0, "anonymous": 0})
        elif group and line.startswith(("Rss:", "Private_Dirty:", "Anonymous:")):
            key, number, unit = line.split()
            if unit != "kB":
                raise ValueError("unknown smaps unit")
            groups[group][key[:-1].lower()] += int(number)
    return groups if "code" in groups else None


def present_code(smaps, executable, pagemap, page_size):
    """File page indices present in our own child's executable mappings."""
    import struct
    pages = set()
    for line in smaps.splitlines():
        if not re.match(r"^[0-9a-f]+-[0-9a-f]+ ", line):
            continue
        row = line.split(None, 5)
        if len(row) != 6 or row[5] != executable or "x" not in row[1]:
            continue
        start, end = (int(value, 16) for value in row[0].split("-"))
        offset = int(row[2], 16) // page_size
        pagemap.seek(8 * (start // page_size))
        size = 8 * ((end - start) // page_size)
        data = pagemap.read(size)
        if len(data) != size:
            raise ValueError("incomplete pagemap")
        for i, (entry,) in enumerate(struct.iter_unpack("=Q", data)):
            if entry >> 63:
                pages.add(offset + i)
    return pages


def symbol_group(name):
    # Publish only module names, never addresses, hashes, paths or raw symbols.
    module = re.search(r"\blunox::(?:vm::)?([a-z_][a-z0-9_]*)::", name)
    if module:
        return module[0].removesuffix("::")
    for prefix in ("lunox", "std", "core", "alloc", "signal_hook", "signal_hook_registry", "cli_entry"):
        if name.startswith(prefix + "::"):
            return prefix
    return "other"


def text_coverage(headers, symbols, pages, page_size):
    """Resident symbol bytes including fault-around, not an execution trace."""
    segments = []
    for line in headers.splitlines():
        row = line.split()
        if row and row[0] == "LOAD" and "E" in row[6:-1]:
            segments.append(tuple(int(row[i], 16) for i in (1, 2, 5)))
    groups = {}
    # nm -n returns increasing virtual addresses. Clip aliases (including
    # identical code folding) so one byte never contributes twice.
    covered = 0
    for line in symbols.splitlines():
        row = line.split(None, 3)
        if len(row) != 4 or row[2] not in ("t", "T", "w", "W"):
            continue
        address, size = (int(word, 16) for word in row[:2])
        for offset, base, length in segments:
            start = max(address, covered, base)
            end = min(address + size, base + length)
            if start >= end:
                continue
            covered = end
            group = groups.setdefault(symbol_group(row[3]), {"total": 0, "resident": 0})
            group["total"] += end - start
            while start < end:
                page, within = divmod(offset + start - base, page_size)
                count = min(page_size - within, end - start)
                if page in pages:
                    group["resident"] += count
                start += count
    return groups


def resident_symbols(path, smaps, proc):
    try:
        size = os.sysconf("SC_PAGE_SIZE")
        with (proc / "pagemap").open("rb", buffering=0) as stream:
            pages = present_code(smaps, str(path.resolve()), stream, size)
        if not pages:
            return None
        opts = dict(text=True, errors="replace", stderr=subprocess.DEVNULL,
                    env=dict(os.environ, LC_ALL="C"), timeout=10)
        headers = subprocess.check_output(["readelf", "-Wl", path], **opts)
        symbols = subprocess.check_output(["nm", "-nSC", "--defined-only", path], **opts)
        return text_coverage(headers, symbols, pages, size) or None
    except (OSError, ValueError, subprocess.SubprocessError):
        # Keep ordinary RSS totals if symbols or the presence bits are unavailable.
        return None


def snapshot(path, evaluate):
    """Hold a child at stdin, optionally after one completed -e chunk."""
    import select
    import time
    args = [path, "-e", "print(1)", "-"] if evaluate else [path, "-"]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL, env=dict(os.environ, LC_ALL="C")) as child:
        try:
            # A partial or unflushed line must not stall the profile run.
            if evaluate and (not select.select([child.stdout], [], [], 2)[0]
                             or os.read(child.stdout.fileno(), 2) != b"1\n"):
                return None
            proc = Path("/proc") / str(child.pid)
            deadline = time.monotonic() + 2
            while time.monotonic() < deadline and child.poll() is None:
                if re.search(r"^State:\s+S\b", (proc / "status").read_text(), re.M):
                    data = (proc / "smaps").read_text(errors="replace")
                    groups = resident_kib(data, str(path.resolve()))
                    if groups:
                        groups["code"]["symbol_bytes"] = resident_symbols(path, data, proc)
                    return groups
                time.sleep(0.002)
            return None
        finally:
            try:
                child.communicate(timeout=2)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()


def footprint(path):
    import sys
    if sys.platform != "linux":
        return None
    try:
        return {"stdin": snapshot(path, False), "after_eval": snapshot(path, True)}
    except (OSError, ValueError):
        # Hardened runners can deny access even for our own child.
        return None


def report():
    programs = [("lua", Path("target/reference/lua-5.5.1/src/lua")),
                ("lunox", Path("target/release/lunox"))]
    results = {name: elf(path) for name, path in programs}
    # glibc tracing perturbs execution. Never mix it into page fault or CPU medians.
    for label, source, trace in [("empty", b"", False), ("print", b"print(1)", False),
                                 ("glibc", b"", True)]:
        rounds = {name: [] for name, _ in programs}
        for i in range(11):
            for name, path in (programs if i % 2 else reversed(programs)):
                rounds[name].append(sample(path, source, trace))
        for name, rows in rounds.items():
            results[name][label] = {
                key: statistics.median(row[key] for row in rows)
                for key in set.intersection(*(set(row) for row in rows))
            }
    print("Launch diagnostics " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    report()
