#!/usr/bin/env bash
# Fetch the upstream source and matching tests; no reference code is linked into Lunox.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target/reference
cd target/reference
scratch=$(mktemp -d ./build.XXXXXXXX)
trap 'rm -rf "$scratch"' EXIT

fetch() {
    local path=$1 digest=$2 file="$scratch/archive.tar.gz"
    curl --proto '=https' --proto-redir '=https' --fail --silent --show-error \
        --location --retry 3 --output "$file" "https://www.lua.org/$path"
    printf '%s  %s\n' "$digest" "$file" | sha256sum --check -
    local archive=${path##*/}
    local dest="$scratch/${archive%.tar.gz}"
    mkdir "$dest"
    tar -xzf "$file" -C "$dest" --strip-components=1
}

fetch ftp/lua-5.5.1.tar.gz \
    1c4b4068d67061f2a2231ad2b5422e77acea1487ea9890f6320af614f4373dce
fetch tests/lua-5.5.1-tests.tar.gz \
    da07b543872dc0bb2ff12aabd0c248578d78df3eb6b67efdc537a46d455c7f31

python3 ../../scripts/check_wire.py "$scratch/lua-5.5.1/src"
make -C "$scratch/lua-5.5.1" -j2 generic
"$scratch/lua-5.5.1/src/lua" -v
test -f "$scratch/lua-5.5.1-tests/all.lua"
for name in lua-5.5.1 lua-5.5.1-tests; do
    rm -rf "$name"
    mv "$scratch/$name" "$name"
done
