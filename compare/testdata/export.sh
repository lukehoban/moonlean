#!/usr/bin/env bash
# Regenerates the *.ndjson exports from the Lean files in this directory.
# Requires `lean` on PATH and a built lean4export (https://github.com/leanprover/lean4export);
# set LEAN4EXPORT to its binary (default: lean4export on PATH).
set -euo pipefail
cd "$(dirname "$0")"
LEAN4EXPORT=${LEAN4EXPORT:-lean4export}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# Export the same targets from every module, as comparator does. For small
# fixtures the theorems and allowed axioms are enough: the primitives the
# solutions reach (Nat, Eq, Quot, ...) are then in every export. A real
# comparison should use `nael-compare --export-targets`, which adds them all.
targets="target1 target2 propext Classical.choice Quot.sound"

for mod in Challenge Solution BadStatement BadDef Sorry CustomAxiom; do
  file=$(echo "$mod" | sed -E 's/([a-z])([A-Z])/\1_\2/g' | tr '[:upper:]' '[:lower:]').ndjson
  lean -o "$out/$mod.olean" "$mod.lean"
  LEAN_PATH="$(lean --print-libdir):$out" "$LEAN4EXPORT" "$mod" -- $targets > "$file"
  echo "wrote $(wc -l < "$file") lines to $file"
done
