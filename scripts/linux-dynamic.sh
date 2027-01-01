#!/usr/bin/env bash
# Build the release CLI with a C main and the dynamic dependencies of C Lua.
# GNU/Linux with glibc 2.36 or later. Usage: linux-dynamic.sh [cargo|ohm] [cc flags]
set -euo pipefail
cd "$(dirname "$0")/.."
tool=${1:-cargo}
shift || true
out=${CARGO_TARGET_DIR:-target}/release
# Compile the CLI and its dependencies for an executable, not a shared
# object: local references need fewer GOT entries and no dynamic TLS lookup.
if [[ ${CARGO_ENCODED_RUSTFLAGS+x} ]]; then
    export CARGO_ENCODED_RUSTFLAGS="${CARGO_ENCODED_RUSTFLAGS:+$CARGO_ENCODED_RUSTFLAGS$'\x1f'}-Crelocation-model=pie"
else
    export RUSTFLAGS="${RUSTFLAGS--Clink-arg=-fuse-ld=mold} -Crelocation-model=pie"
fi
"$tool" rustc --locked --release --example cli_entry -- -C symbol-mangling-version=v0
archive=$out/libcli_entry.a
cp "$out/examples/libcli_entry.a" "$archive"
# ThinLTO makes the entry local. Read its actual v0 name and fail on
# ambiguous input, as in build-host.sh.
entry=$(nm --defined-only "$archive" 2>/dev/null |
    awk 'tolower($2) == "t" && $3 ~ /^_R.*15lunox_cli_entry$/ { print $3 }')
[[ $entry =~ ^_R[a-zA-Z_0-9]+$ ]] || {
    echo 'Expected one lunox_cli_entry in the static library' >&2
    exit 1
}
# Startup touches a few functions in every part of the code. Placing them
# together maps fewer pages. Compare demangled names, which omit crate hashes.
paste <(nm -p --defined-only "$archive" 2>/dev/null) \
    <(nm -pC --defined-only "$archive" 2>/dev/null) |
    awk -F '\t' 'FILENAME != "-" { startup[$0]; next }
        { split($1, symbol, " "); sub(/^[0-9a-f]+ . /, "", $2) }
        $2 in startup { print symbol[3] }
    ' scripts/startup-functions.txt - >"$archive.hot"
# Merged functions share one section, named after only one of them. Rename the
# section by every name it has, whichever of them the list holds.
readelf -sW "$archive" 2>/dev/null |
    awk 'FILENAME != "-" { startup[$1]; next }
        $1 == "File:" { member = $2 }
        $4 == "FUNC" && $7 ~ /^[0-9]+$/ {
            section = member " " $7
            names[section] = names[section] " " $8
            if ($8 in startup) found[section]
        }
        END {
            for (section in found) {
                n = split(names[section], name, " ")
                for (i = 1; i <= n; i++) print name[i]
            }
        }
    ' "$archive.hot" - | sort -u |
    awk '{
        hot = "=.text.hot." $1
        print "--rename-section .text." $1 hot
        print "--rename-section .text.unlikely." $1 hot
    }' >"$archive.sections"
echo "Grouping $(($(wc -l <"$archive.sections") / 2)) startup functions"
objcopy --globalize-symbol="$entry" "@$archive.sections" "$archive"
# A page-aligned .data stays on one page that a start writes. Keep this instead
# of -z separate-loadable-segments, with which mold 2.30 leaves the end of the
# GOT outside the pages RELRO protects.
# Search libc first: most dynamic imports come from it, not libm.
# Cargo hard links its own executable to this path.
rm -f "$out/lunox"
cc -std=c11 -O2 -Wall -Wextra -Werror -D_GNU_SOURCE "-DLUNOX_ENTRY=\"$entry\"" \
    -fPIE -pie c-host/cli.c "$archive" -fuse-ld=mold -static-libgcc \
    -Wl,--as-needed,--gc-sections,--strip-debug,-O1 \
    -Wl,-z,relro,-z,now,-z,noexecstack,-z,pack-relative-relocs,-z,separate-code \
    -Wl,-z,keep-text-section-prefix,--section-align,.data=4096 \
    "$@" -lc -lm -o "$out/lunox"
rm "$archive" "$archive.sections" "$archive.hot"
