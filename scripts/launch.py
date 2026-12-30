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


def elf(path):
    output = subprocess.check_output(
        ["readelf", "-W", "-S", "-l", "-d", str(path)], text=True, env=dict(os.environ, LC_ALL="C")
    )
    loads = [row.split() for row in output.splitlines() if row.lstrip().startswith("LOAD ")]
    sizes = {tag: int(n) for tag, n in re.findall(r"\((RELASZ|RELRSZ|PLTRELSZ)\)\s+(\d+)", output)}
    return {
        "file_bytes": path.stat().st_size,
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
