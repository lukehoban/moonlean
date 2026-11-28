# Lean, as the kernel sees it

An interactive tutorial on the Lean 4 kernel, running MoonLean in the browser. Each lesson
explains part of what the kernel checks and has editors, exercises and quizzes. Code runs
on MoonLean, compiled to wasm-gc, with a JavaScript build as the fallback.

| # | Lesson |
| --- | --- |
| – | Welcome: what Lean is, the 2026 Riemann hypothesis formalisation, proofs as types, and what you must trust |
| 0 | The kernel's view: declarations, the trusted core, what lean4export emits |
| 1 | Expressions: `bvar`/`fvar`/`const`/`app`/`lam`/`forallE`/`let`/`lit`/`proj`/`sort`, de Bruijn indices, instantiate/abstract |
| 2 | Universes: `Sort u`, `Prop` vs `Type`, `max`/`imax`, universe polymorphism |
| 3 | Typing and `infer` |
| 4 | Definitional equality: β, δ, ζ, η, proof irrelevance, reducibility hints and lazy δ |
| 5 | Inductive types: type formers, constructors, recursors and ι, positivity, structures and η, nested and mutual types |
| 6 | Propositions as types: `pp.all` proof terms, `Eq` and `Eq.rec`, tactics to terms |
| 7 | Quotients and the three axioms |
| 8 | From elaboration to the kernel: implicits, instances, `match_` auxiliaries, `brecOn`, NDJSON |
| 9 | Finale: checks the last line of the Riemann hypothesis proof against Mathlib's real statement, then why `#print axioms` and the statement matter |

## Running

```sh
tutorial/serve.sh    # builds the playground for js and wasm-gc, serves on :8123
open http://localhost:8123/tutorial/web/
```

The page is served from the repository root, so the prelude can be loaded from the
exports in [`tests/lean`](../tests/lean). The page uses wasm-gc when the browser supports
the js-string builtins (Chrome 130+, Firefox 134+), and the JS build otherwise. Use
`?backend=js` or `?backend=wasm` to choose one.

Lesson 9 also loads `web/rh.ndjson.gz` (1.8 MB). It is committed, and is rebuilt with:

```sh
tutorial/rh/build.sh   # downloads a 47 MB export, writes web/rh.ndjson.gz
```

That downloads the Comparator challenge export of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (theorem statements with their
proofs replaced by `sorry`, 355 MB uncompressed) from
<https://math.mit.edu/~drew/shortgrh/>, and [`rh/extract.py`](rh/extract.py) cuts out
`RiemannHypothesis`, the two statements the proof's last line uses, and everything they
mention. Theorems in that closure are kept as axioms of the same type, with their names listed
in the export's `meta.moonlean.trusted`, and `#print axioms` reports them separately. That
leaves 4,875 declarations (12 MB, 1.8 MB gzipped), which the page streams into their own
environment and checks, in a second or two.

## Layout

```mermaid
flowchart LR
  L[lessons.js] --> A[app.js]
  A -->|run / search / describe| P["playground (MoonBit)<br/>wasm-gc or JS"]
  T[tests/lean/*.ndjson] -->|load_export: prelude| P
  P --> K[MoonLean kernel]
  S["Surface.lean"] -->|gen-surface.py runs lean| J[surface.json]
  J --> A
```

- [`playground/`](playground): a MoonBit package on top of [`kernel`](../kernel) and
  [`export`](../export). It provides a small kernel-level surface syntax: explicit
  universes, `fun`/`∀`/`let`, `proj S i e` projections, `axiom`/`def`/`theorem`/`inductive`/`mutual`
  declarations, and commands. `run` checks a buffer against the prelude and returns JSON.
- [`web/`](web): the static UI. `lessons.js` holds the lessons, `prelude.js` lists the
  exports to load, and `surface.json` pairs surface Lean with its `pp.all` output.
- [`lean/`](lean): `Surface.lean`, and `gen-surface.py`, which regenerates `web/surface.json`
  with a local `lean` (Init only, a few seconds).
- [`rh/`](rh): `extract.py`, which cuts the closure of some declarations out of an export,
  and `build.sh`, which uses it to build `web/rh.ndjson.gz` for lesson 9.
- [`test.mjs`](test.mjs): checks that every lesson example and exercise solution succeeds
  and that every exercise starter does not. Run `node tutorial/test.mjs` after
  `moon build --target js --release`, or `node tutorial/test.mjs --wasm` (Node 24+) after
  `moon build --target wasm-gc --release`. It also checks `web/rh.ndjson.gz`
  and runs lesson 9's blocks against it.

## Commands

| Command | Shows |
| --- | --- |
| `#check e` | `e` and its inferred type |
| `#whnf e`, `#whnf_core e` | weak head normal form, with and without δ |
| `#steps e` | each reduction step, labelled β/δ/ζ/ι/proj/nat… |
| `#tree e` | the expression tree with de Bruijn indices |
| `#defeq a ≡ b` | whether `a` and `b` are definitionally equal |
| `#level l ≤ m` | whether a level inequality holds for every assignment |
| `#print c`, `#print axioms c` | a constant's declaration; the axioms it depends on |
| `#guard e : t`, `#guard_defeq a ≡ b`, `#guard_not_defeq a ≡ b` | assertions, used by the exercise checks |
| `#fails cmd` | expects `cmd` to be rejected, and shows the kernel's error |
