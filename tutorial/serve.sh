#!/bin/sh
# Builds the playground (MoonLean compiled to wasm-gc, with a JavaScript build as
# fallback for browsers without the js-string builtins), packages both standalone
# static sites:
#   - tutorial/web/  (interactive tutorial, e.g. lukehoban.com/moonlean/leankernel/)
#   - site/          (MoonLean drop-in verifier & benchmarks, e.g. lukehoban.com/moonlean/)
# and serves http://localhost:${PORT:-8123}/.
set -e
cd "$(dirname "$0")/.."
moon build --target js --release
moon build --target wasm-gc --release
cp _build/js/release/build/tutorial/playground/playground.js tutorial/web/playground.js
cp _build/wasm-gc/release/build/tutorial/playground/playground.wasm tutorial/web/playground.wasm
mkdir -p site/samples
cp _build/js/release/build/tutorial/playground/playground.js site/playground.js
cp _build/wasm-gc/release/build/tutorial/playground/playground.wasm site/playground.wasm
cp tutorial/web/rh.ndjson.gz site/rh.ndjson.gz
python3 -c '
import gzip, pathlib
files = ["basic", "funext", "quotproj", "abbrevargs", "mutual", "recstruct", "strdecide", "nested"]
sep = "\n===MOONLEAN_PRELUDE_SPLIT===\n"
chunks = [(pathlib.Path("tests/lean") / f"{f}.ndjson").read_text("utf-8") for f in files]
with gzip.open("tutorial/web/prelude.ndjson.gz", "wb", compresslevel=9) as gz:
    gz.write(sep.join(chunks).encode("utf-8"))

samples = [
    ("tests/lean/strdecide.ndjson", "site/samples/strdecide.ndjson.gz"),
    ("tests/lean/nested.ndjson", "site/samples/nested.ndjson.gz"),
    ("tests/lean/probes.ndjson", "site/samples/probes.ndjson.gz"),
    ("tests/lean/reject/soundness.ndjson", "site/samples/soundness.ndjson.gz"),
]
for src, dst in samples:
    with gzip.open(dst, "wb", compresslevel=9) as gz:
        gz.write(pathlib.Path(src).read_bytes())
'
if [ "${1:-}" = "--build-only" ]; then
  exit 0
fi
if [ "${1:-}" = "--build-pages" ]; then
  OUT="${2:-_pages}"
  rm -rf "$OUT"
  mkdir -p "$OUT/samples" "$OUT/leankernel" "$OUT/tutorial"
  cp site/index.html site/style.css site/app.js site/playground.js site/playground.wasm site/rh.ndjson.gz "$OUT/"
  cp site/samples/*.ndjson.gz "$OUT/samples/"
  cp -R tutorial/web/* "$OUT/leankernel/"
  cat > "$OUT/tutorial/index.html" <<'EOF'
<!doctype html>
<meta charset="utf-8">
<meta http-equiv="refresh" content="0; url=../leankernel/">
<link rel="canonical" href="../leankernel/">
<title>Redirecting to Lean, as the kernel sees it…</title>
<a href="../leankernel/">Continue to tutorial →</a>
EOF
  : > "$OUT/.nojekyll"
  exit 0
fi
echo "serving tutorial:  http://localhost:${PORT:-8123}/tutorial/web/"
echo "serving moonlean:  http://localhost:${PORT:-8123}/site/"
exec python3 -m http.server "${PORT:-8123}"
