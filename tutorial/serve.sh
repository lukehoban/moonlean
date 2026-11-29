#!/bin/sh
# Builds the playground (MoonLean compiled to wasm-gc, with a JavaScript build as
# fallback for browsers without the js-string builtins), bundles the prelude
# exports into tutorial/web/prelude.ndjson.gz so tutorial/web/ is completely
# standalone for static hosting, and serves http://localhost:${PORT:-8123}/tutorial/web/.
set -e
cd "$(dirname "$0")/.."
moon build --target js --release
moon build --target wasm-gc --release
cp _build/js/release/build/tutorial/playground/playground.js tutorial/web/playground.js
cp _build/wasm-gc/release/build/tutorial/playground/playground.wasm tutorial/web/playground.wasm
python3 -c '
import gzip, pathlib
files = ["basic", "funext", "quotproj", "abbrevargs", "mutual", "recstruct", "strdecide", "nested"]
sep = "\n===MOONLEAN_PRELUDE_SPLIT===\n"
chunks = [(pathlib.Path("tests/lean") / f"{f}.ndjson").read_text("utf-8") for f in files]
with gzip.open("tutorial/web/prelude.ndjson.gz", "wb", compresslevel=9) as gz:
    gz.write(sep.join(chunks).encode("utf-8"))
'
if [ "${1:-}" = "--build-only" ]; then
  exit 0
fi
echo "serving http://localhost:${PORT:-8123}/tutorial/web/"
exec python3 -m http.server "${PORT:-8123}" --bind 127.0.0.1
