#!/bin/sh
# Builds tutorial/web/rh.ndjson.gz for lesson 9. It holds the statement of the Riemann
# hypothesis, everything that statement mentions, and the two statements the proof's last line
# uses. It is cut out of the Comparator challenge export of the shorter formalisation
# (github.com/lsernau/grh-lean @ 72fead10, Lean v4.35.0; https://math.mit.edu/~drew/shortgrh/),
# and Mathlib's proofs are left out (see extract.py).
#
# This reads a 355 MB export. On a shared machine, run it as a heavy job.
set -e
cd "$(dirname "$0")"
cache=${CACHE:-$HOME/.cache/moonlean}
zst=$cache/challenge.ndjson.zst
mkdir -p "$cache"
if [ ! -f "$zst" ]; then
  curl -fL -o "$zst.part" https://math.mit.edu/~drew/shortgrh/challenge.ndjson.zst
  mv "$zst.part" "$zst"
fi
zstd -dc "$zst" |
  python3 extract.py RiemannHypothesis RiemannZetaZerosOnLine DirichletLNonvanishingRightOfHalf |
  gzip -9 > ../web/rh.ndjson.gz
ls -l ../web/rh.ndjson.gz
