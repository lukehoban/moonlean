#!/usr/bin/env bash
# Measures nael on a ladder of real lean4export exports, toward checking the
# Riemann Hypothesis proof export. For each rung it exports a module, runs
# `nael -k`, and prints one markdown table row: declarations, export size,
# failures, time and peak RSS. Failures are grouped by error message, with
# declaration names stripped, into $OUT/<rung>.failures.
#
#   scripts/rh-ladder.sh NAME MODULE [CONSTANT...]   # one rung
#   scripts/rh-ladder.sh                             # default ladder: Init, Std, Lean
#
# Environment:
#   LEAN4EXPORT  lean4export binary built for the same Lean version as `lean`
#                (default: lean4export on PATH)
#   LEAN_PATH    search path for the module's .olean files; the toolchain's own
#                library is appended. For Mathlib, run inside the project with
#                `lake env scripts/rh-ladder.sh ...`.
#   OUT          artifact directory (default /tmp/nael-ladder)
#   KEEP=1       keep the export after measuring (default: delete it, since
#                large exports do not fit on disk side by side)
#   EXPORT=file  measure an existing export instead of running lean4export
#   NAEL_FLAGS   extra nael flags, e.g. "-j 8"
# A kernel crash (e.g. a stack overflow, exit 139) aborts nael's run; it is
# reported in the notes column.
# Requires lean, moon and python3.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${OUT:-/tmp/nael-ladder}
mkdir -p "$out"

moon build --target native --release >/dev/null 2>&1
nael=$PWD/_build/native/release/build/cmd/nael/nael.exe

if /usr/bin/time -l true 2>/dev/null; then timeflag=-l; else timeflag=-v; fi

human() {
  python3 -c "import sys; b=int(sys.argv[1]); print(f'{b/2**30:.2f} GiB' if b >= 2**30 else f'{b/2**20:.0f} MiB')" "$1"
}

# Peak RSS from `time` output; macOS reports bytes, GNU time KiB.
rss() {
  local b
  b=$(grep -iE 'maximum resident set size' "$1" | grep -oE '[0-9]+' | head -1 || true)
  [ -n "$b" ] || { echo -; return; }
  [ $timeflag = -v ] && b=$((b * 1024))
  human "$b"
}

rung() {
  local name=$1 module=$2
  shift 2
  local file=${EXPORT:-$out/$name.ndjson} export_s=- export_rss=- t0
  if [ -z "${EXPORT:-}" ]; then
    t0=$SECONDS
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$(lean --print-libdir)" /usr/bin/time $timeflag \
      "${LEAN4EXPORT:-lean4export}" "$module" ${1:+--} "$@" >"$file" 2>"$out/$name.export.time"
    export_s=$((SECONDS - t0))
    export_rss=$(rss "$out/$name.export.time")
  fi
  local bytes decls status=0
  bytes=$(wc -c <"$file" | tr -d ' ')
  decls=$(grep -cE '^\{"(axiom|def|thm|opaque|quot|inductive)"' "$file" || true)
  t0=$SECONDS
  /usr/bin/time $timeflag "$nael" -k ${NAEL_FLAGS:-} "$file" >"$out/$name.out" 2>"$out/$name.err" || status=$?
  local check_s=$((SECONDS - t0)) failed note=""
  failed=$(grep -c '^error' "$out/$name.err" || true)
  # "error: Some.decl: message" -> counts of "message" with names replaced.
  { grep '^error' "$out/$name.err" || true; } | cut -c1-300 |
    sed -E 's/^error: [^ ]+: //; s/[A-Za-z_0-9«»]+(\.[A-Za-z_0-9«»]+)+/<name>/g' |
    sort | uniq -c | sort -rn >"$out/$name.failures"
  if grep -q '^parse error' "$out/$name.err"; then
    note="parse error: $(grep -m1 '^parse error' "$out/$name.err" | cut -c1-120)"
  elif [ $status -gt 1 ]; then
    note="exit $status: $(grep -v '^error' "$out/$name.err" | grep -viE '^ +[0-9]' | head -1 | cut -c1-120)"
  fi
  printf '| %s | %s | %s | %s | %s s | %s | %s s | %s | %s |\n' \
    "$name" "$decls" "$(human "$bytes")" "$failed" "$export_s" "$export_rss" \
    "$check_s" "$(rss "$out/$name.err")" "$note"
  [ -n "${KEEP:-}" ] || [ -n "${EXPORT:-}" ] || rm -f "$file"
}

echo "| rung | decls | export size | failed | export time | export RSS | check time | check RSS | notes |"
echo "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |"
if [ $# -gt 0 ]; then
  rung "$@"
else
  rung init Init
  rung std Std
  rung lean Lean
fi
