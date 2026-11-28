#!/usr/bin/env bash
# Regenerates the *.ndjson exports from the Lean files in this directory.
# Requires `lean` on PATH and a built lean4export (https://github.com/leanprover/lean4export);
# set LEAN4EXPORT to its binary (default: lean4export on PATH).
set -euo pipefail
cd "$(dirname "$0")"
LEAN4EXPORT=${LEAN4EXPORT:-lean4export}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# export Module output.ndjson declarations...
export_module() {
  local mod=$1 file=$2
  shift 2
  lean -o "$out/$mod.olean" "$mod.lean"
  LEAN_PATH="$(lean --print-libdir):$out" "$LEAN4EXPORT" "$mod" -- "$@" > "$file"
  echo "wrote $(wc -l < "$file") lines to $file"
}

export_module Basic basic.ndjson test01 test02 test03 test04 test05 test06 test07 test08 test09 test10
export_module Funext funext.ndjson funextTarget
export_module StrDecide strdecide.ndjson strDecideTarget
export_module Mutual mutual.ndjson even4 mutualSize ordDepth
export_module Nested nested.ndjson treeSize roseRec exprRec syntaxRec UsesTwo
export_module Probes probes.ndjson pcertDepth loopy eagerT bigPow bvAdd bvMul charToNat intDiv intDivNeg
export_module Soundness reject/soundness.ndjson IsProp.boom DefEq.Gate NonTrans.a NonTrans.b NonTrans.c NonTrans.ac Proj.wrongProj Proj.rightProj Proj.H Proj.V Proj.Id1 Proj.K Proj.T Proj.L2 "Proj.L'" Proj.Ignore Proj.C Proj.W
export_module RecStruct recstruct.ndjson recStructProj recStructDep
export_module AbbrevArgs abbrevargs.ndjson abbrevArgsTarget
export_module QuotProj quotproj.ndjson quotProj
export_module ProjLazy projlazy.ndjson projLazyTarget
