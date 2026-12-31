#!/usr/bin/env bash
# Regenerate startup-functions.txt with valgrind on the qualified platform,
# x86-64 GNU/Linux. The list only affects placement. A stale name is ignored.
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/linux-dynamic.sh "${1:-cargo}"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
i=0
for source in 'print(1)' 'assert(load(string.dump(function() print(1) end)))()'; do
    valgrind --quiet --tool=callgrind --demangle=no --callgrind-out-file="$tmp/$((i += 1))" \
        target/release/lunox - <<<"$source"
done
# Callgrind names a function once, as "(id) name", with an optional 'cycle.
grep -ohE "^c?fn=\([0-9]+\) [^ ']+" "$tmp"/[0-9]* | sed 's/.* //' | sort -u >"$tmp/called"
paste <(nm -p --defined-only target/release/lunox) \
    <(nm -pC --defined-only target/release/lunox) |
    awk -F '\t' 'FILENAME != "-" { called[$0]; next }
        { split($1, symbol, " "); sub(/^[0-9a-f]+ . /, "", $2) }
        symbol[3] in called && symbol[2] ~ /[tT]/ { print $2 }
    ' "$tmp/called" - | LC_ALL=C sort -u >scripts/startup-functions.txt
wc -l scripts/startup-functions.txt
