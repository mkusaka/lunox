#!/usr/bin/env bash
# Regenerate startup-functions.txt with valgrind on the qualified platform,
# x86-64 GNU/Linux. The list only affects placement. A stale name is ignored.
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/linux-dynamic.sh "${1:-cargo}"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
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
