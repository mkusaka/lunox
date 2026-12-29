#!/usr/bin/env bash
# Link the C facade and the Rust static library into one Linux shared library.
set -euo pipefail
cd "$(dirname "$0")/.."
src=${LUA_SRC:-target/reference/lua-5.5.1/src}
archive=${LUNOX_ARCHIVE:-target/debug/liblunox.a}
out=target/c-host
mkdir -p "$out"
flags=(-std=c11 -O2 -Wall -Wextra -Werror -I"$src" -fuse-ld=mold -pthread)
if [[ ${LUNOX_UBSAN:-0} == 1 ]]; then
    flags+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
# Read the actual v0 name, including the crate disambiguator. Avoid exporting
# any Rust symbol under a hand-picked global name. Fail on ambiguous input.
nm -g --defined-only "$archive" >"$out/rust-symbols"
entry=$(awk '$2 == "T" && $3 ~ /^_R.*16lunox_host_entry$/ { print $3 }' "$out/rust-symbols")
[[ $entry =~ ^_R[a-zA-Z_0-9]+$ ]] || {
    echo 'Expected one lunox_host_entry in the matching static library' >&2
    exit 1
}
cc "${flags[@]}" "-DLUNOX_ENTRY=\"$entry\"" -fPIC -shared -Wl,-z,defs \
    -Wl,--exclude-libs,ALL -Wl,-soname,liblua.so.5.5 c-host/client.c "$archive" \
    -lm -ldl -o "$out/liblua.so.5.5"
ln -sf liblua.so.5.5 "$out/liblua.so"
ln -sf liblua.so.5.5 "$out/liblunox-host.so"
