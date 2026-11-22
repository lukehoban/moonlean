#!/usr/bin/env bash
# Regenerates basic.ndjson from Basic.lean.
# Requires `lean` on PATH and a built lean4export (https://github.com/leanprover/lean4export);
# set LEAN4EXPORT to its binary (default: lean4export on PATH).
set -euo pipefail
cd "$(dirname "$0")"
LEAN4EXPORT=${LEAN4EXPORT:-lean4export}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean -o "$out/Basic.olean" Basic.lean
LEAN_PATH="$(lean --print-libdir):$out" "$LEAN4EXPORT" Basic -- \
  test01 test02 test03 test04 test05 test06 test07 test08 test09 test10 > basic.ndjson
echo "wrote $(wc -l < basic.ndjson) lines to basic.ndjson"
