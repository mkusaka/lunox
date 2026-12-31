"""Compare Linux CLI profiles in separate target directories after scored rounds."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import bench
import launch

BUILD = ("bash", "scripts/linux-dynamic.sh")


def dependencies(path):
    info = subprocess.check_output(["readelf", "-Wd", path], text=True,
                                   env=dict(os.environ, LC_ALL="C"))
    return sorted(re.findall(r"\(NEEDED\).*?\[(.+?)\]", info))


def verify(path, needed):
    env = dict(os.environ, LC_ALL="C")
    headers = subprocess.check_output(["readelf", "-Whl", path], text=True, env=env)
    if not re.search(r"Type:\s+DYN\b", headers) or "INTERP" not in headers:
        raise SystemExit("candidate is not a dynamically linked PIE")
    if not needed or dependencies(path) != needed:
        raise SystemExit("dynamic dependencies differ from reference")
    image = launch.elf(path)
    if not (image["protected_relocations"] and image["bind_now"]):
        raise SystemExit("candidate lacks full RELRO")
    if "RELRSZ" not in image["relocation_bytes"]:
        raise SystemExit("candidate is missing packed relative relocations")
    return image


def train(tool, env, candidate, directory):
    profdata = os.environ.get("LLVM_PROFDATA")
    if not profdata:
        sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
        info = subprocess.check_output(["rustc", "-vV"], text=True)
        host = next(s.split()[1] for s in info.splitlines() if s.startswith("host:"))
        profdata = Path(sysroot) / "lib" / "rustlib" / host / "bin/llvm-profdata"
    subprocess.run([profdata, "--version"], check=True)
    flags = "-C link-arg=-fuse-ld=mold"
    generate = dict(env, RUSTFLAGS=f"{flags} -C profile-generate={directory}")
    # rustc links the profiler runtime into executables but not static libraries.
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    runtime = next(Path(sysroot).glob("lib/rustlib/*/lib/libprofiler_builtins-*.rlib"))
    subprocess.run([*BUILD, tool, runtime, "-u__llvm_profile_runtime"], env=generate, check=True)
    # Only the compatibility corpus contributes to training. Exclude
    # profiles of dependency build scripts and previous invocations.
    run = dict(env, LLVM_PROFILE_FILE=str(directory / "guest-%m.profraw"))
    subprocess.run([sys.executable, "scripts/compat.py", "--lunox", candidate], env=run, check=True)
    inputs = sorted(directory.glob("guest-*.profraw"))
    if not inputs:
        raise SystemExit("training generated no guest profile")
    merged = directory / "guest.profdata"
    subprocess.run([profdata, "merge", "-o", merged, *inputs], check=True)
    use = dict(env, RUSTFLAGS=f"{flags} -C profile-use={merged} -C llvm-args=-split-machine-functions")
    subprocess.run([*BUILD, tool], env=use, check=True)


def launch_sample(path, option, source):
    import resource
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    result = subprocess.run([path, option], input=source, capture_output=True,
                            timeout=30, check=True)
    elapsed = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if option == "-" and result.stdout != (b"1\n" if source else b""):
        raise SystemExit("unexpected output from launch probe")
    # The user/system split is noisy for sub-millisecond processes.
    cpu = (after.ru_utime - before.ru_utime) + (after.ru_stime - before.ru_stime)
    return [round(elapsed / 1000), round(cpu * 1e6), after.ru_minflt - before.ru_minflt,
            after.ru_majflt - before.ru_majflt, after.ru_nvcsw - before.ru_nvcsw,
            after.ru_nivcsw - before.ru_nivcsw]


def launch_rows(reference, candidate):
    """Raw, unfiltered observations outside the scored run, including first launches."""
    paths = (reference, candidate)
    order = [0, 1, 1, 0] * 4
    columns = ["wall_us", "cpu_us", "minor", "major", "voluntary", "involuntary"]
    rows = {"programs": ["lua", "lunox"], "columns": columns, "order": order}
    # Banners and initialization policies differ. In Lunox a plain -v
    # returns before VM creation. Never use this row to score speedups.
    for label, option, source in [
        ("version", "-v", b""),
        ("stdin", "-", b""),
        ("source", "-", b"print(1)"),
        ("registers", "-", b"assert(load(string.dump(function() print(1) end)))()"),
    ]:
        rows[label] = [launch_sample(paths[i], option, source) for i in order]
    return rows


def launch_boundaries(candidate):
    """Single-binary probes only. Output and work differ by construction."""
    # --help returns before signal setup, -v after signal setup, and -
    # initializes the VM and executes an empty script. Include both orders.
    options = ["--help", "-v", "-"]
    order = [0, 1, 2, 2, 1, 0] * 4
    samples = [launch_sample(candidate, options[i], b"") for i in order]
    return {"options": options, "order": order, "samples": samples}


def profile(tool, name, settings, extra=(), *, pgo=False):
    root = Path("target") / ("diagnostic-" + name)
    candidate = root / "release/lunox"
    env = dict(os.environ, CARGO_TARGET_DIR=str(root.resolve()))
    env.update({"CARGO_PROFILE_RELEASE_" + k: v for k, v in settings.items()})
    if pgo:
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root.resolve()) as tmp:
            train(tool, env, candidate, Path(tmp))
    else:
        subprocess.run([*BUILD, tool, *extra], env=env, check=True)
    reference = Path("target/reference/lua-5.5.1/src/lua")
    image = verify(candidate, dependencies(reference))
    subprocess.run([sys.executable, "scripts/compat.py", "--lunox", candidate], check=True)
    print("Diagnostic profile " + name + " " + json.dumps(image, sort_keys=True))
    args = ["--lunox", str(candidate), "--samples", "21", "--cpu"]
    results = {"source": [], "registers": []}
    for _ in range(3):
        results["source"].append(bench.main(args))
        results["registers"].append(bench.main([*args, "--registers"]))
    print("Diagnostic timings " + name + " " + json.dumps(results, allow_nan=False))
    # Never probe /proc during a timed sample or in the qualification path.
    memory = {"lua": launch.footprint(reference), "lunox": launch.footprint(candidate)}
    print("Diagnostic footprint KiB " + name + " " + json.dumps(memory, sort_keys=True))
    print("Diagnostic launches " + name + " " + json.dumps(launch_rows(reference, candidate)))
    print("Diagnostic boundaries " + name + " " + json.dumps(launch_boundaries(candidate)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", choices=["ohm", "cargo"], default="ohm")
    parser.add_argument("--pgo", action="store_true", help="only the isolated PGO experiment")
    options = parser.parse_args()
    tool = options.tool
    if options.pgo:
        profile(tool, "pgo-unwind", {"PANIC": "unwind", "LTO": "fat"}, pgo=True)
        sys.exit(0)
    profile(tool, "control", {})
    # Change only the linker grouping of LLVM's function sections. Older
    # mold releases do not advertise this flag, so omit only this probe.
    help_text = subprocess.check_output(["mold", "--help"], text=True)
    if "keep-text-section-prefix" in help_text:
        profile(tool, "split-text", {}, ("-Wl,-z,keep-text-section-prefix",))
    else:
        print("Diagnostic split-text unavailable on this mold version")
    profile(tool, "full-lto", {"LTO": "fat"})
    profile(tool, "compact", {"OPT_LEVEL": "s", "LTO": "fat"})
    profile(tool, "compact-icf", {"OPT_LEVEL": "s", "LTO": "fat"},
            ("-Wl,--icf=safe",))
    # This comparison is confined to the standalone executable. The C
    # host relies on catch_unwind and must retain unwinding. Compare to
    # compact above to isolate the cost of unwind landing pads on launch.
    profile(tool, "compact-abort", {"OPT_LEVEL": "s", "LTO": "fat", "PANIC": "abort"})
