# Lean, as the kernel sees it

An interactive tutorial on the Lean 4 kernel, running MoonLean directly in the browser. Each
lesson explains one piece of what the kernel actually checks, paired with live editors,
exercises, and quizzes. Code runs on MoonLean compiled to `wasm-gc` (with a JavaScript
build as fallback).

| # | Lesson |
| --- | --- |
| 0 | How Lean checks a proof: propositions as types, Lean's architecture, and the trusted kernel |
| 1 | Expressions & de Bruijn indices: the 10 `Expr` constructors, binding without names, `instantiate`/`abstract` |
| 2 | Universes: `Sort u`, impredicative `Prop` (`Sort 0`), `max`/`imax`, universe polymorphism |
| 3 | Typing & `infer`: Pi types, dependent application, and why type checking is not unification |
| 4 | Definitional equality: `whnf`, β/δ/ζ/ι/η, proof irrelevance, and lazy δ reducibility hints |
| 5 | Inductive types: type formers, constructors, generated recursors & ι, strict positivity, structures & projections |
| 6 | Propositions as types: tactics to kernel proof terms, `And`/`Or`/`Exists`, `Eq` and `Eq.rec` |
| 7 | Quotients & axioms: `Quot` + `Quot.lift` ι-reduction, `propext`/`Classical.choice`, and `#print axioms` |
| 8 | From Lean to the kernel: elaboration (`pp.all`), typeclasses, equation compilation, `brecOn`, and `lean4export` NDJSON |
| 9 | Finale — Inside the RH proof: live kernel check and 5-layer proof anatomy of Alpöge's 2026 Riemann Hypothesis formalization |

## Running locally & building for static hosting

```sh
tutorial/serve.sh              # builds playground.{js,wasm} + prelude.ndjson.gz, serves on :8123
open http://localhost:8123/tutorial/web/
```

To build `tutorial/web/` as a completely self-contained static directory (or `./tutorial/serve.sh --build-pages _pages`
for the combined GitHub Pages bundle deployed to `lukehoban.com/moonlean/` and `lukehoban.com/moonlean/leankernel/`):

```sh
tutorial/serve.sh --build-only
# tutorial/web/ now contains index.html, app.js, lessons.js, style.css,
# surface.json, playground.wasm, playground.js, prelude.ndjson.gz, and rh.ndjson.gz
```

The browser uses `wasm-gc` when `js-string` builtins are supported (Chrome 130+, Firefox 134+,
Safari 18.2+), and falls back to `playground.js` otherwise. Append `?backend=js` or `?backend=wasm`
to force a backend.

## The Riemann Hypothesis proof spine (`web/rh.ndjson.gz`)

Lesson 9 streams and checks `web/rh.ndjson.gz` (7.4 MB, 15,119 declarations) into a separate
in-browser kernel environment in ~6 seconds (`wasm-gc`). It is committed and reproducible via:

```sh
tutorial/rh/build.sh   # downloads the full grh-lean export (~129 MB zst), compiles extract_spine.c, writes web/rh.ndjson.gz
```

`tutorial/rh/extract_spine.c` extracts the 5-layer proof spine of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) from the full `lean4export` 3.x dump:

1. `riemannHypothesis` (`Main.lean` — applies `New.zeta_zeros_on_line` to `New.grh`)
2. `New.zeta_zeros_on_line` (`New/Main.lean` — functional equation reflection `s ↦ 1 - s`)
3. `New.grh` (`New/Main.lean` — Landau's oscillation contradiction via `eventually_primeError_le_rpow`)
4. `eventually_primeError_le_rpow` (`New/Main.lean` — analytic prime-counting error bound $O(x^{\sigma_0})$)
5. `star_inequality` (`New/StarInequality.lean` — Alpöge's quadratic positivity inequality)

Every theorem in `Main.lean` and `New.Main` (plus `star_inequality` and their hoisted `_proof_*`
auxiliaries—31 proved theorems in total) is exported with its **complete kernel proof term** and
type-checked from scratch in the browser. Supporting Mathlib/analytic lemmas outside the spine
are exported as statement-only declarations recorded in `meta.moonlean.trusted`, which
`#print axioms` and `#anatomy` report distinctly from Lean's three foundational axioms.

## Layout

```mermaid
flowchart LR
  L[lessons.js] --> A[app.js]
  A -->|run / anatomy / search| P["playground (MoonBit)<br/>wasm-gc or JS"]
  G1[prelude.ndjson.gz] -->|boot| P
  G2[rh.ndjson.gz] -->|Lesson 9 stream| P
  P --> K[MoonLean kernel]
  S["Surface.lean"] -->|gen-surface.py runs lean| J[surface.json]
  J --> A
```

- [`playground/`](playground): MoonBit package on top of [`kernel`](../kernel) and
  [`export`](../export). Implements a kernel-level surface syntax (`fun`/`∀`/`let`, explicit
  `.{u}` universes, `proj S i e`, `axiom`/`def`/`theorem`/`inductive`/`mutual`) and interactive
  inspection commands (`#check`, `#steps`, `#tree`, `#anatomy`, `#print axioms`).
- [`web/`](web): Standalone static web app (`index.html`, `app.js`, `lessons.js`, `style.css`,
  `surface.json`, `rh.ndjson.gz`, plus generated `playground.{js,wasm}` and `prelude.ndjson.gz`).
- [`lean/`](lean): `Surface.lean` and `gen-surface.py`, regenerating `web/surface.json` with a
  local `lean` toolchain.
- [`rh/`](rh): `extract_spine.c` (fast streaming C extractor for `lean4export` NDJSON),
  `extract.py`, and `build.sh`.
- [`test.mjs`](test.mjs): Verifies every runnable code block, RH spine query, exercise starter
  (must fail), exercise solution (must pass), surface sample, and quiz across both JS and `wasm-gc`.

## Commands

| Command | Shows |
| --- | --- |
| `#check e` | `e` and its inferred type |
| `#whnf e`, `#whnf_core e` | weak head normal form, with and without δ |
| `#steps e` | each reduction step, labelled β/δ/ζ/ι/proj/nat… |
| `#tree e` | the expression tree with explicit de Bruijn `#i` indices |
| `#anatomy c` | hash-consed DAG node count vs unshared tree size, node-kind breakdown, hoisted `_proof_*` auxiliaries, and dependencies |
| `#defeq a ≡ b` | whether `a` and `b` are definitionally equal |
| `#level l ≤ m`, `#level l ≡ m` | whether a universe level relation holds for all parameter assignments |
| `#print c`, `#print axioms c` | a constant's declaration; the foundational axioms and external lemmas it depends on |
| `#guard e : t`, `#guard_defeq a ≡ b`, `#guard_not_defeq a ≡ b` | assertions used by exercise checks |
| `#fails cmd` | expects `cmd` to be rejected by the kernel, displaying the exact kernel error |
