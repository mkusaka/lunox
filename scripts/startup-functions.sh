#!/usr/bin/env bash
# Regenerate startup-functions.txt with valgrind on the qualified platform,
# x86-64 GNU/Linux. The list only affects placement. A stale name is ignored.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT

# Compare instruction costs without changing the startup placement list.
# Both executables must agree on stdout. Set LUNOX_COST_MAX_PCT to the
# maximum candidate cost as a percentage of the baseline (e.g. 105).
if [[ ${1:-} == --cost ]]; then
    if (( $# < 4 )); then
        echo 'usage: startup-functions.sh --cost BASELINE CANDIDATE SOURCE...' >&2
        exit 2
    fi
    cost() {
        valgrind --quiet --tool=callgrind --callgrind-out-file="$tmp/$1.trace" \
            "$2" - <"$3" >"$tmp/$1.out" || return
        awk '/^summary: [0-9]+$/ {print $2; found=1} END {if (!found) exit 1}' "$tmp/$1.trace"
    }
    baseline=$2 candidate=$3 cap=${LUNOX_COST_MAX_PCT:-} status=0
    if [[ -n $cap && ! $cap =~ ^[1-9][0-9]*$ ]]; then
        echo 'LUNOX_COST_MAX_PCT must be a positive integer' >&2
        exit 2
    fi
    shift 3
    echo 'case,baseline_instructions,candidate_instructions'
    for source in "$@"; do
        base_cost=$(cost baseline "$baseline" "$source")
        candidate_cost=$(cost candidate "$candidate" "$source")
        diff -u "$tmp/baseline.out" "$tmp/candidate.out" >&2
        printf '%s,%s,%s\n' "${source##*/}" "$base_cost" "$candidate_cost"
        if [[ -n $cap ]] && ! awk -v b="$base_cost" -v c="$candidate_cost" -v cap="$cap" \
            'BEGIN { exit !(100*c <= cap*b) }'; then
            printf '%s exceeds %s%% of baseline instructions\n' "$source" "$cap" >&2
            status=1
        fi
    done
    exit "$status"
fi

bash scripts/linux-dynamic.sh "${1:-cargo}"
trace() {
    valgrind --quiet --tool=callgrind --demangle=no --callgrind-out-file="$tmp/$1.trace" \
        target/release/lunox "$2"
}
echo 'print(1)' >"$tmp/file.lua"
trace file "$tmp/file.lua"
trace source - <"$tmp/file.lua"
trace registers - <<<'assert(load(string.dump(function() print(1) end)))()'
# Callgrind names a function once, as "(id) name", with an optional 'cycle.
grep -ohE "^c?fn=\([0-9]+\) [^ ']+" "$tmp"/*.trace | sed 's/.* //' | sort -u >"$tmp/called"
paste <(nm -p --defined-only target/release/lunox) \
    <(nm -pC --defined-only target/release/lunox) |
    awk -F '\t' 'FILENAME != "-" { called[$0]; next }
        { split($1, symbol, " "); sub(/^[0-9a-f]+ . /, "", $2) }
        symbol[3] in called && symbol[2] ~ /[tT]/ { print $2 }
    ' "$tmp/called" - | LC_ALL=C sort -u >scripts/startup-functions.txt
wc -l scripts/startup-functions.txt
