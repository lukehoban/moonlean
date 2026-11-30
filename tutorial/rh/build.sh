#!/bin/sh
# Builds tutorial/web/rh.ndjson.gz for the Finale lesson.
#
# It extracts the spine of the compact Riemann Hypothesis proof
# (github.com/lsernau/grh-lean @ 72fead10, Lean v4.35.0; https://math.mit.edu/~drew/shortgrh/):
#   - riemannHypothesis, riemannZeta_eq_zero_re, LFunction_ne_zero_of_half_lt_re, LFunction_eq_zero_re
#   - New.zeta_zeros_on_line, New.zeros_on_line
#   - New.grh
#   - eventually_primeError_le_rpow
#   - star_inequality
# keeping the real kernel proof terms (`thm` declarations + auxiliary `_proof_`/`_simp_` lemmas)
# of all 9 spine theorems (31 theorems total) while omitting deeper Mathlib/analytic lemma proofs
# into `meta.moonlean.trusted` axioms so the entire spine checks live in the browser in ~6 seconds.
#
# Reading the 5.17 GB uncompressed compact-solution export is a heavy job: on a shared machine,
# run via `/tmp/nael-heavy.sh rh-build tutorial/rh/build.sh`.
set -e
cd "$(dirname "$0")"
cache=${CACHE:-/tmp/shortgrh}
zst=$cache/compact-solution.ndjson.zst
if [ ! -f "$zst" ]; then
  cache=${HOME}/.cache/moonlean
  zst=$cache/compact-solution.ndjson.zst
  mkdir -p "$cache"
  if [ ! -f "$zst" ]; then
    curl -fL -o "$zst.part" https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst
    mv "$zst.part" "$zst"
  fi
fi
cc -O3 extract_spine.c -o /tmp/extract_spine.$$
trap 'rm -f /tmp/extract_spine.$$' EXIT
SPINE="riemannHypothesis,riemannZeta_eq_zero_re,LFunction_ne_zero_of_half_lt_re,LFunction_eq_zero_re,New.zeta_zeros_on_line,New.zeros_on_line,New.grh,eventually_primeError_le_rpow,star_inequality"
/tmp/extract_spine.$$ "$zst" --roots "$SPINE" --proof-prefixes "$SPINE" |
  gzip -9 > ../web/rh.ndjson.gz
ls -lh ../web/rh.ndjson.gz
