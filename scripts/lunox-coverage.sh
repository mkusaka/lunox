#!/usr/bin/env bash
# Compare with the pinned reference on amd64 Linux, without profiling Rust tests.
# Requires cargo-llvm-cov and the matching llvm-tools-preview tools.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'run on amd64 Linux' >&2; exit 2; }
export LC_ALL=C TZ=UTC
unset LUA_PATH LUA_PATH_5_5 LUA_CPATH LUA_CPATH_5_5 LLVM_PROFILE_FILE
lua=$PWD/target/reference/lua-5.5.1/src/lua
test -x "$lua" && test -x "${lua}c" || { echo 'run scripts/reference.sh first' >&2; exit 2; }
out=$PWD/target/lunox-coverage
mkdir -p "$out"
build=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT

# Compiler output used only to prepare execution is not a compared counter.
export CARGO_TARGET_DIR=$PWD/target
cargo build --locked --release --bin lunoxc
compiler=$CARGO_TARGET_DIR/release/lunoxc
export CARGO_TARGET_DIR=$build
coverage_env=$(cargo llvm-cov show-env --sh)
eval "$coverage_env"
# A C entry does not get rustc's profile runtime or its initialization.
profiler=("$(rustc --print target-libdir)"/libprofiler_builtins-*.rlib)
test -f "${profiler[0]}" || { echo 'missing Rust profiler runtime' >&2; exit 2; }
printf '%s\n' \
    'void __llvm_profile_initialize_file(void);' \
    'int __llvm_profile_register_write_file_atexit(void);' \
    '__attribute__((constructor)) static void init_profile(void) {' \
    '    __llvm_profile_initialize_file();' \
    '    __llvm_profile_register_write_file_atexit();' \
    '}' >"$build/profile-init.c"
bash scripts/linux-dynamic.sh cargo "$build/profile-init.c" "${profiler[0]}" \
    -Wl,-u,__llvm_profile_initialize_file,-u,__llvm_profile_register_write_file_atexit
bin=$build/release
candidate=$bin/lunox
codec=$bin/examples/roundtrip
LLVM_PROFILE_FILE="$build/smoke.profraw" "$candidate" -v >/dev/null
test -s "$build/smoke.profraw" || { echo 'C entry did not flush coverage' >&2; exit 2; }
cargo build --locked --release --example roundtrip
find "$build" -maxdepth 1 -name '*.profraw' -delete
# Merge on exit per instrumented executable, rather than storing a file per case.
export LLVM_PROFILE_FILE="$build/$(basename "$PWD")-%m.profraw"

failed=0
printf 'comparison\texit\n' >"$out/status.tsv"
run() {
    local name=$1 rc=0
    shift
    python3 "scripts/${name%-binary}.py" --lua "$lua" "$@" >"$out/$name.log" 2>&1 || rc=$?
    printf '%s\t%s\n' "$name" "$rc" >>"$out/status.tsv"
    echo "$name: exit $rc"
    if ((rc)); then failed=1; fi
}
for name in compat hooks cli_cases api_surface; do run "$name" --lunox "$candidate"; done
for name in generated opcode_cases; do run "$name" --lunox "$candidate" --lunoxc "$compiler"; done
run bytecode --codec "$codec" --lunoxc "$compiler"
run properties --bin-dir "$bin" --lunoxc "$compiler"
run entry_cases --lua-only --entry "$candidate"
run edge_cases --lunox "$candidate"
run edge_cases-binary --lunox "$candidate" --binary

cargo llvm-cov report --release --include-examples --object "$candidate" --object "$codec" \
    --json --output-path "$out/coverage.json"
python3 - "$out" <<'PY'
from pathlib import Path
import json
import sys

out = Path(sys.argv[1])
root = Path.cwd()

def tracked(filename):
    path = Path(filename).resolve()
    if not path.is_relative_to(root):
        return None
    rel = path.relative_to(root).as_posix()
    return rel if rel.startswith('src/') or rel == 'examples/cli_entry.rs' else None

files = {}
regions = {}
for report in json.loads((out / 'coverage.json').read_text())['data']:
    for info in report['files']:
        if file := tracked(info['filename']):
            files[file] = info['summary']
    for function in report['functions']:
        names = [tracked(name) for name in function['filenames']]
        for line, col, end, tail, count, index, _, kind in function['regions']:
            if kind == 0 and (name := names[index]):
                key = (name, line, col, end, tail)
                regions[key] = regions.get(key, False) or count > 0

assert files['examples/cli_entry.rs']['regions']['covered'] > 0 and regions
with (out / 'summary.tsv').open('w') as report:
    print('file\tlines\tregions', file=report)
    for name, summary in sorted(files.items()):
        counts = [f"{summary[k]['covered']}/{summary[k]['count']}" for k in ('lines', 'regions')]
        print(name, *counts, sep='\t', file=report)
with (out / 'uncovered.tsv').open('w') as report:
    print('file\tregion', file=report)
    for (name, line, col, end, tail), reached in sorted(regions.items()):
        if not reached:
            print(f'{name}\t{line}:{col}-{end}:{tail}', file=report)
PY
exit "$failed"
