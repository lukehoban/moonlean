#!/usr/bin/env bash
# Regenerates the *.ndjson exports from the Lean files in this directory.
# Requires `lean` on PATH and a built lean4export (https://github.com/leanprover/lean4export);
# set LEAN4EXPORT to its binary (default: lean4export on PATH).
set -euo pipefail
cd "$(dirname "$0")"
LEAN4EXPORT=${LEAN4EXPORT:-lean4export}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# Export the same targets from every module, as comparator does: the theorems,
# the allowed axioms and the kernel's primitives (see `nael-compare --export-targets`).
targets="target1 target2 propext Classical.choice Quot.sound
  Nat Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight Nat.log2 String String.mk String.ofList Char Char.ofNat
  List Bool Eq eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind"

for mod in Challenge Solution BadStatement BadDef Sorry CustomAxiom; do
  file=$(echo "$mod" | sed -E 's/([a-z])([A-Z])/\1_\2/g' | tr '[:upper:]' '[:lower:]').ndjson
  lean -o "$out/$mod.olean" "$mod.lean"
  LEAN_PATH="$(lean --print-libdir):$out" "$LEAN4EXPORT" "$mod" -- $targets > "$file"
  echo "wrote $(wc -l < "$file") lines to $file"
done
