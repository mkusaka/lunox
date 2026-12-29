#!/usr/bin/env bash
# Linux-only trusted test host. No C code is linked into Lunox.
set -euo pipefail
cd "$(dirname "$0")/../target/reference"
src="$PWD/lua-5.5.1/src"
test -f "$src/lua.c"
work=$(mktemp -d ./native-build.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
rev=7579fc9d7ed90240487251dfb69168f8e64e9294
fetch_native() {
    local path=$1 digest=$2 dest="$work/${1##*/}"
    curl -fsSL --proto '=https' --proto-redir '=https' --retry 3 \
        "https://raw.githubusercontent.com/lua/lua/$rev/$path" -o "$dest"
    printf '%s  %s\n' "$digest" "$dest" | sha256sum --check -
}
fetch_native testes/libs/lib1.c 9c33618ee10c5415a1ba3472dda923c10d3e3a1fcff82da596ab0d0502c0e13a
fetch_native testes/libs/lib11.c dde226889405638e8c71da9c1d156c473f179dbab99fc5cd3ea38609756d6545
fetch_native testes/libs/lib22.c 841412145e4d6150e2323a95f78c1833595a8e0e315daf21777ae42351ea3e02
fetch_native ltests.c 62a7015b036d366addd131e4f046f38557d66b8f48aae120e8aad992f3d90199
fetch_native ltests.h 6d2e3db39c58bdadc3a0aaf3ded12873e0b56ad898ce11a872717da72efb4829
mkdir -p "$work/libs/P1"
for file in lib1 lib11 lib22; do
    name=$file
    if [[ $file == lib22 ]]; then name=lib2-v2; fi
    cc -fuse-ld=mold -O2 -fPIC -shared -I"$src" "$work/$file.c" -o "$work/libs/$name.so"
done
sources=()
for file in "$src"/*.c; do
    case "${file##*/}" in luac.c|ltests.c|onelua.c) continue ;; esac
    sources+=("$file")
done
cc -fuse-ld=mold -O2 -DLUA_USE_LINUX -Wl,-E "${sources[@]}" -lm -ldl -o "$work/lua"
# ltests.h reduces the debug line interval from 128 to 3. Restore the
# published wire format before loading external, non-stripped chunks.
printf '%s\n' '#include "ltests.h"' '#undef MAXIWTHABS' >"$work/native_debug.h"
cc -fuse-ld=mold -O1 -I"$work" -I"$src" -DLUA_USE_LINUX -DLUA_USER_H='"native_debug.h"' \
    -Wl,-E "${sources[@]}" "$work/ltests.c" -lm -ldl -o "$work/testlua"
"$work/testlua" -E -e 'assert(T.testC("pushint 42; return 1")==42)'
rm -rf native
mv "$work" native
