#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
src=${LUA_SRC:-target/reference/lua-5.5.1/src}
out=target/c-host
mkdir -p "$out"
flags=(-std=c11 -O2 -Wall -Wextra -Werror -I"$src" -fuse-ld=mold)
if [[ ${LUNOX_UBSAN:-0} == 1 ]]; then
    flags+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
cc "${flags[@]}" -fPIC -shared -Wl,-z,defs c-host/client.c -o "$out/liblunox-host.so"
export LUNOX_WORKER=${LUNOX_WORKER:-"$PWD/target/debug/examples/c_host"}
for name in compare extra threads; do
    cc "${flags[@]}" -c "c-host/$name.c" -o "$out/$name.o"
    cc "${flags[@]}" "$out/$name.o" "$src/liblua.a" -lm -ldl -o "$out/reference"
    cc "${flags[@]}" "$out/$name.o" -L"$out" -llunox-host -Wl,-rpath,'$ORIGIN' -o "$out/candidate"
    timeout 30 "$out/reference" >"$out/$name.expected"
    timeout 30 "$out/candidate" >"$out/$name.actual"
    diff -u "$out/$name.expected" "$out/$name.actual"
    cat "$out/$name.actual"
done

# Expand the same Lua headers used by both binaries. Mark API declarations
# before expansion so that macros, typedefs and system functions do not count.
export LC_ALL=C
cc -std=c11 -I"$src" -E -P -x c - >"$out/public.i" <<'EOF_HEADERS'
#include <luaconf.h>
#undef LUA_API
#define LUA_API LUNOX_PUBLIC
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>
EOF_HEADERS
awk -v RS=';' '
    /LUNOX_PUBLIC/ {
        if (!match($0, /\(lua[[:alnum:]_]+\)/)) {
            print "unrecognized Lua declaration", $0 > "/dev/stderr"
            exit 1
        }
        print substr($0, RSTART+1, RLENGTH-2)
    }
    /extern const char lua_ident\[\]/ { print "lua_ident" }
' "$out/public.i" | sort -u >"$out/declared"
nm -D --defined-only "$out/liblunox-host.so" | awk '{print $NF}' | sort -u >"$out/exported"
nm -u "$out"/{compare,extra,threads}.o |
    awk '$1 == "U" && $2 ~ /^lua/ {print $2}' | sort -u >"$out/imported"
diff -u "$out/declared" "$out/exported"
diff -u "$out/declared" "$out/imported"
grep -qx lua_ident "$out/declared"
printf 'Lua C API declarations, exports and test imports match (%d functions + lua_ident)\n' \
    "$(grep -vcx lua_ident "$out/declared")"
