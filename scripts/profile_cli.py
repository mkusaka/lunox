"""Compare Linux CLI profiles in separate target directories after scored rounds."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import bench
import launch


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
    if not (image["relro"] and image["bind_now"]):
        raise SystemExit("candidate lacks full RELRO")
    if "RELRSZ" not in image["relocation_bytes"]:
        raise SystemExit("candidate is missing packed relative relocations")
    return image


def profile(tool, name, settings, extra=()):
    root = Path("target") / ("diagnostic-" + name)
    candidate = root / "release/lunox"
    env = dict(os.environ, CARGO_TARGET_DIR=str(root.resolve()))
    env.update({"CARGO_PROFILE_RELEASE_" + k: v for k, v in settings.items()})
    subprocess.run([tool, "linux-dynamic", *extra], env=env, check=True)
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", choices=["ohm", "cargo"], default="ohm")
    tool = parser.parse_args().tool
    profile(tool, "control", {})
    profile(tool, "full-lto", {"LTO": "fat"})
    profile(tool, "compact", {"OPT_LEVEL": "s", "LTO": "fat"})
    profile(tool, "compact-icf", {"OPT_LEVEL": "s", "LTO": "fat"},
            ("-C", "link-arg=-Wl,--icf=safe"))
