#!/bin/sh
# Builds the playground (MoonLean compiled to wasm-gc, with a JavaScript build as
# fallback for browsers without the js-string builtins) and serves the tutorial
# at http://localhost:${PORT:-8123}/tutorial/web/ (from the repository root,
# so the lessons can load the exports in tests/lean).
set -e
cd "$(dirname "$0")/.."
moon build --target js --release
moon build --target wasm-gc --release
cp _build/js/release/build/tutorial/playground/playground.js tutorial/web/playground.js
cp _build/wasm-gc/release/build/tutorial/playground/playground.wasm tutorial/web/playground.wasm
echo "serving http://localhost:${PORT:-8123}/tutorial/web/"
exec python3 -m http.server "${PORT:-8123}" --bind 127.0.0.1
