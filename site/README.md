# MoonLean Web Verifier & Benchmark Showcase (`site/`)

A standalone static web app (designed for `lukehoban.com/moonlean`) powered by MoonLean compiled to `wasm-gc` (`264 KB`).

## Features
- **Drop-in WebAssembly Verifier**: Drag and drop any `.ndjson` or `.ndjson.gz` (`lean4export` 3.x) file to stream-parse and kernel-check every declaration locally in the browser.
- **1-Click Presets**: Verify the 15,119-declaration Riemann Hypothesis proof spine, `by decide` + structure η, nested & mutual inductives, `2 ^ 70000` bignum probes, or the Lean 4 soundness exploit test suite (`-k` root-cause vs cascade triage).
- **Interactive Post-Check Inspector**: Search verified constants and run `#anatomy`, `#print axioms`, `#print`, `#check`, `#reduce`, and `#defeq` against the checked environment.
- **Benchmarks & Architecture**: Compares MoonLean (`wasm-gc` & native) across `Init`, `Mathlib`, and `grh-lean`, and links directly to the interactive kernel tutorial (`./leankernel/` on GitHub Pages or `../tutorial/web/` locally).

## Build & Serve

From the repository root:

```sh
./tutorial/serve.sh --build-only   # populates site/playground.{wasm,js}, site/rh.ndjson.gz, site/samples/*.ndjson.gz
./tutorial/serve.sh                # builds and serves http://localhost:8123/site/ and http://localhost:8123/tutorial/web/
```

Once built, the `site/` directory is completely self-contained and can be deployed directly to any static host (e.g., `lukehoban.com/moonlean/`).
