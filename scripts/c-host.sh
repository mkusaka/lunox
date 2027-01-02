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
python3 scripts/host-replies.py --check
bash scripts/build-host.sh
cc "${flags[@]}" -pthread c-host/rejection.c -o "$out/rejection"
timeout 15 "$out/rejection"
printf '! 25 0x1.8p+2%%tail\n%02048d\nvia lines\n%01026da\0b' 0 1 >"$out/input"
for name in compare extra threads streams loader_matrix boundaries; do
    cc "${flags[@]}" -c "c-host/$name.c" -o "$out/$name.o"
    cc "${flags[@]}" "$out/$name.o" "$src/liblua.a" -lm -ldl -o "$out/reference"
    cc "${flags[@]}" "$out/$name.o" -L"$out" -llunox-host -Wl,-rpath,'$ORIGIN' -o "$out/candidate"
    if [[ $name == compare ]]; then
        for fallback in fallback-limit fallback-limit-small; do
            timeout 15 "$out/reference" "$fallback" >"$out/$fallback.expected"
            timeout 15 "$out/candidate" "$fallback" >"$out/$fallback.actual"
            diff -u "$out/$fallback.expected" "$out/$fallback.actual"
        done
        # Compare every refused request and its retry in allocation order.
        # Lua exposes two inactive library slots in the pre-collection
        # hook, so omit only those slots. The post-collection row is exact.
        for exe in reference candidate; do
            timeout 60 "$out/$exe" alloc-callbacks >"$out/alloc-callbacks.$exe"
            trace="$out/alloc-callbacks.$exe"
            test "$(grep -c '^api-reader source #' "$trace")" = 25
            test "$(grep -c '^api-reader binary #' "$trace")" = 25
            test "$(grep -c '^load-reader source #' "$trace")" = 32
            test "$(grep -c '^load-reader binary #' "$trace")" = 32
            # Guest _ENV descriptor shrink must be refused in both modes.
            test "$(grep -Ec '^load-reader (source|binary) .*denied=2 \(64,16\)' "$trace")" = 2
            sed -E '/^api-hook /s/(enter|leave)\[(table,table|nil,nil),?/\1[/g' \
                "$trace" >"$out/alloc-outcomes.$exe"
        done
        diff -u "$out/alloc-outcomes.reference" "$out/alloc-outcomes.candidate"
    fi
    if [[ $name == streams ]]; then
        timeout 30 "$out/reference" <"$out/input" >"$out/$name.expected" 2>"$out/err.expected"
        timeout 30 "$out/candidate" <"$out/input" >"$out/$name.actual" 2>"$out/err.actual"
        diff -u "$out/err.expected" "$out/err.actual"
        timeout 15 "$out/candidate" limits
    else
        timeout 30 "$out/reference" >"$out/$name.expected"
        timeout 30 "$out/candidate" >"$out/$name.actual"
    fi
    diff -u "$out/$name.expected" "$out/$name.actual"
    if [[ $name == loader_matrix ]]; then
        for exe in reference candidate; do
            timeout 15 "$out/$exe" guest-retry-gc >"$out/guest-retry-gc.$exe"
            timeout 15 "$out/$exe" parser-cells >"$out/parser-cells.$exe"
            timeout 15 "$out/$exe" runtime-cells >"$out/runtime-cells.$exe"
            timeout 15 "$out/$exe" guest-finish-vectors >"$out/guest-finish-vectors.$exe"
            timeout 15 "$out/$exe" child-code
            timeout 15 "$out/$exe" child-finish-vectors
            timeout 15 "$out/$exe" child-code-growth >"$out/child-code-growth.$exe"
            timeout 15 "$out/$exe" main-code-growth >"$out/main-code-growth.$exe"
        done
        diff -u "$out/guest-retry-gc.reference" "$out/guest-retry-gc.candidate"
        diff -u "$out/parser-cells.reference" "$out/parser-cells.candidate"
        diff -u "$out/runtime-cells.reference" "$out/runtime-cells.candidate"
        diff -u "$out/guest-finish-vectors.reference" "$out/guest-finish-vectors.candidate"
        diff -u "$out/child-code-growth.reference" "$out/child-code-growth.candidate"
        diff -u "$out/main-code-growth.reference" "$out/main-code-growth.candidate"
        tail -n 1 "$out/$name.actual"
    else
        cat "$out/$name.actual"
    fi
    if [[ $name == extra ]]; then
        for exe in reference candidate; do
            env -u LUA_CPATH_5_5 LUA_PATH=ignored LUA_PATH_5_5=';;versioned;;later' \
                LUA_CPATH='fallback;;' timeout 10 "$out/$exe" package-paths
            env LUA_PATH_5_5='' LUA_CPATH_5_5=native timeout 10 "$out/$exe" package-plain
            env LUA_PATH_5_5="$(printf '%01600d;;%02000d' 0 0)" LUA_CPATH_5_5='' \
                timeout 10 "$out/$exe" package-quota
        done
        for mode in exit exit-close; do
            for exe in reference candidate; do
                status=0
                timeout 10 "$out/$exe" "$mode" >"$out/$mode.$exe" || status=$?
                test "$status" = 7
            done
            diff -u "$out/$mode.reference" "$out/$mode.candidate"
        done
    fi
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
nm -u "$out"/{compare,extra,threads,streams}.o |
    awk '$1 == "U" && $2 ~ /^lua/ {print $2}' | sort -u >"$out/imported"
diff -u "$out/declared" "$out/exported"
diff -u "$out/declared" "$out/imported"
grep -qx lua_ident "$out/declared"
printf 'Lua C API declarations, exports and test imports match (%d functions + lua_ident)\n' \
    "$(grep -vcx lua_ident "$out/declared")"

# Compile an independent official DSO without linking the reference into
# Lunox. Reuse the *same* executable and plugin under both dynamic loaders.
ref="$out/official"
mkdir -p "$ref"
sources=()
while read -r object; do
    sources+=("$src/${object%.o}.c")
done < <(ar t "$src/liblua.a")
cc -O2 -fPIC -shared -fuse-ld=mold -Wl,-soname,liblua.so.5.5 \
    "${sources[@]}" -lm -ldl -o "$ref/liblua.so.5.5"
ln -sf liblua.so.5.5 "$ref/liblua.so"
cc "${flags[@]}" -fPIC -shared c-host/module.c -L"$ref" -llua -o "$out/module.so"
cc "${flags[@]}" -pthread c-host/replace.c -L"$ref" -llua -ldl -o "$out/replace"
for lib in "$ref" "$out"; do
    LD_LIBRARY_PATH="$PWD/$lib:${LD_LIBRARY_PATH:-}" \
        timeout 45 "$out/replace" "$out/module.so" "/$lib/liblua.so.5.5"
done

# A call hook raises Lua's physical stack top before the next collection.
# Compare active roots during the hook and inactive slots cleared by GC.
cc "${flags[@]}" -c c-host/hook_window.c -o "$out/hook_window.o"
cc "${flags[@]}" "$out/hook_window.o" "$src/liblua.a" -lm -ldl -o "$out/reference"
cc "${flags[@]}" "$out/hook_window.o" -L"$out" -llunox-host -Wl,-rpath,'$ORIGIN' -o "$out/candidate"
for exe in reference candidate; do
    timeout 15 "$out/$exe" >"$out/hook-window.$exe"
    grep '^source ' "$out/hook-window.$exe" | cut -d ' ' -f 2- >"$out/hook-window-source.$exe"
    grep '^binary ' "$out/hook-window.$exe" | cut -d ' ' -f 2- >"$out/hook-window-binary.$exe"
    diff -u "$out/hook-window-source.$exe" "$out/hook-window-binary.$exe"
done
diff -u "$out/hook-window.reference" "$out/hook-window.candidate"
diff -u "$out/hook-window-source.reference" "$out/hook-window-source.candidate"
diff -u - "$out/hook-window-source.reference" <<'EOF'
pcall precollect=0 enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=1 enter=0,0/3 collect=0,0/3 return=3 exit=3
pcall precollect=0 edit enter=101,1/0 collect=101,0/3 return=3 exit=3
pcall precollect=0 lua_rawlen enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=0 lua_rawequal enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=0 lua_iscfunction enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=0 lua_tocfunction enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=0 lua_topointer enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=0 lua_rawget hit=1 enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=0 lua_rawget hit=0 enter=0,1/0 collect=0,1/2 return=2 exit=3
pcall precollect=0 lua_rawgeti hit=1 enter=101,1/0 collect=101,1/2 return=2 exit=3
pcall precollect=0 lua_rawgeti hit=0 enter=0,1/0 collect=0,1/2 return=2 exit=3
resume precollect=0 enter=102,2/0 collect=102,2/1 return=1 exit=3
resume precollect=1 enter=0,0/3 collect=0,0/3 return=3 exit=3
resume precollect=0 edit enter=102,2/0 collect=102,0/3 return=3 exit=3
resume precollect=0 lua_rawlen enter=102,2/0 collect=102,2/1 return=1 exit=3
resume precollect=0 lua_rawequal enter=102,2/0 collect=102,2/1 return=1 exit=3
resume precollect=0 lua_iscfunction enter=102,2/0 collect=102,2/1 return=1 exit=3
resume precollect=0 lua_tocfunction enter=102,2/0 collect=102,2/1 return=1 exit=3
resume precollect=0 lua_topointer enter=102,2/0 collect=102,2/1 return=1 exit=3
resume precollect=0 lua_rawget hit=1 enter=101,2/0 collect=101,2/1 return=1 exit=3
resume precollect=0 lua_rawget hit=0 enter=0,2/0 collect=0,2/1 return=1 exit=3
resume precollect=0 lua_rawgeti hit=1 enter=101,2/0 collect=101,2/1 return=1 exit=3
resume precollect=0 lua_rawgeti hit=0 enter=0,2/0 collect=0,2/1 return=1 exit=3
EOF
