#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
src=${LUA_SRC:-target/reference/lua-5.5.1/src}
out=target/c-host
mkdir -p "$out"
flags=(-std=c11 -O2 -Wall -Wextra -Werror -I"$src" -fuse-ld=mold)
cc "${flags[@]}" -fPIC -shared -Wl,-z,defs c-host/client.c -o "$out/liblunox-host.so"
cc "${flags[@]}" -c c-host/compare.c -o "$out/compare.o"
cc "${flags[@]}" "$out/compare.o" "$src/liblua.a" -lm -ldl -o "$out/reference"
cc "${flags[@]}" "$out/compare.o" -L"$out" -llunox-host -Wl,-rpath,'$ORIGIN' -o "$out/candidate"
export LUNOX_WORKER=${LUNOX_WORKER:-"$PWD/target/debug/examples/c_host"}
timeout 30 "$out/reference" >"$out/expected"
timeout 30 "$out/candidate" >"$out/actual"
diff -u "$out/expected" "$out/actual"
cat "$out/actual"
