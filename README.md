# MoonLean 🧮

_Formerly nael: Lean backwards._

[![CI](https://github.com/lukehoban/moonlean/actions/workflows/ci.yml/badge.svg)](https://github.com/lukehoban/moonlean/actions/workflows/ci.yml)

A small, readable Lean 4 kernel (type checker) written in [MoonBit](https://www.moonbitlang.com).

It reads declarations exported by [lean4export](https://github.com/leanprover/lean4export)
(NDJSON format 3.x) and re-checks them from scratch. There is no elaborator/front end:
Lean produces the terms, MoonLean checks them.

## 🚀 Usage

Install MoonBit (`curl -fsSL https://cli.moonbitlang.com/install/unix.sh | bash`), then:

```sh
moon test --target native            # also: --target wasm-gc, --target js
moon build --target native --release
_build/native/release/build/cmd/moonlean/moonlean.exe -v tests/lean/basic.ndjson
```

`-v` prints each declaration's name to stderr before checking it, and `✓ name` once it passes;
`-k` reports failing declarations and keeps going.
With `-k`, a declaration that fails only because it uses a constant of an earlier failed
declaration is a *cascade*: only the root causes are reported as errors (cascades are listed with
`-v`), and the run ends with the root causes and how many cascades each caused:

```
root cause: Nat (244 cascades)
checked 168 declarations, 245 failed (1 root cause, 244 cascades)
```

Unsafe declarations, and declarations of an unknown kind, are not supported: without `-k` they
stop the run with a parse error; with `-k` each is reported as `skipped (unsupported)` and counted
like a root cause, its dependents fail as its cascades, and the exit status is 1.

Terms in error messages are cut off with `…` after 2,000 characters; in a type mismatch, both
sides are shown from shortly before where they first differ.
`-j N` (native only) checks definitions, theorems and opaques in up to N worker processes: one
process reads the export, checking axioms, inductives and quotients and adding the rest unchecked,
then forks workers that check batches of those, each against only the constants that precede it
in the export. Workers share the environment with the parent copy-on-write, so memory grows only
by what they touch, not by N environments. With `-k`, a definition, theorem or opaque that fails is
reported, but declarations using it are checked as if it were valid (so they may be reported as
root causes rather than cascades).
The export is streamed, so it can be any size, and need not be on disk uncompressed (native only):
`-` reads it from stdin, and a `.zst` file is decompressed through `zstd -dc`:

```sh
lean4export Mathlib | moonlean.exe -k -          # check while exporting, nothing stored
moonlean.exe -k -j 8 mathlib.ndjson.zst          # about 6x smaller than the NDJSON
```
`moon run --target native cmd/moonlean -- -v tests/lean/basic.ndjson` works too. MoonLean builds and
passes its tests on the native, wasm-gc and JS backends (moon 0.1.20261119, moonc v0.10.22).
The native build streams the export with `moonbitlang/core/async/fs`; the other backends read it
whole with [`moonbitlang/x/fs`](https://mooncakes.io/docs/moonbitlang/x/fs) and feed it to the
same streaming parser.

[`tests/lean/Basic.lean`](tests/lean/Basic.lean) contains the first milestone — lambdas and Pi,
de Bruijn indices, universe polymorphism, `let`/zeta, `Eq.refl`, `▸` (via `Eq.rec`)
and `n + 0 = n` by computation. Its export (plus dependencies such as `Nat`, `Nat.add`,
`HAdd`, `OfNat`) is checked in as [`basic.ndjson`](tests/lean/basic.ndjson); regenerate it with
[`tests/lean/export.sh`](tests/lean/export.sh).

Larger targets are checked together with all their `Init` dependencies:

| Target | Export | Needs |
| --- | --- | --- |
| [`Funext.lean`](tests/lean/Funext.lean): `(fun n : Nat => n + 0) = id := funext Nat.add_zero` | [`funext.ndjson`](tests/lean/funext.ndjson) (33 decls) | quotients (`funext` is proved with `Quot.sound`) |
| [`StrDecide.lean`](tests/lean/StrDecide.lean): `"ab" ++ "c" = "abc" := by decide` | [`strdecide.ndjson`](tests/lean/strdecide.ndjson) (413 decls) | `String`/`Char`/`UInt32`/`BitVec`/`Fin`, `Decidable`, structure η, string literal expansion |
| [`Mutual.lean`](tests/lean/Mutual.lean): `Even`/`Odd`, `Tm`/`Spine` with mutual structural recursion, a reflexive `Ord'` | [`mutual.ndjson`](tests/lean/mutual.ndjson) (48 decls) | mutual inductive types |
| [`Nested.lean`](tests/lean/Nested.lean): `Tree` (`List Tree`) with `size … = 4 := by decide`, `Rose` (`Array (Rose α)`), `Expr'`/`Stmt` (`Option (Expr' × Stmt)`), `Lean.Syntax` | [`nested.ndjson`](tests/lean/nested.ndjson) (310 decls) | nested inductive types (`Tree.rec_1`, …) |
| [`Probes.lean`](tests/lean/Probes.lean): features of the Riemann Hypothesis proof — the mutual reflexive `PCert`/`OCert` (its `PrincipalizationCertificate` shape), a `partial` def, `eagerReduce`, `decide +kernel` on `2 ^ 70000`, `BitVec`/`Char`/`Int` division | [`probes.ndjson`](tests/lean/probes.ndjson) (337 decls) | reflexive mutual types, big `Nat` literals |
| [`Soundness.lean`](tests/lean/Soundness.lean): the cases behind Lean's kernel fixes lean4#14576, #14582, #14806 and #14807, some added with `debug.skipKernelTC` so MoonLean must reject them | [`soundness.ndjson`](tests/lean/reject/soundness.ndjson) (133 decls) | see [`export/soundness_test.mbt`](export/soundness_test.mbt) |
| [`AbbrevArgs.lean`](tests/lean/AbbrevArgs.lean): `(mk 1000000000).a = (mk 3600000000000).a := rfl`, where `mk k` has a field `fun m => m - k` | [`abbrevargs.ndjson`](tests/lean/abbrevargs.ndjson) (30 decls) | lazy delta reduction compares arguments only for regular definitions, not abbreviations such as projections (#11) |

🏔️ **All of `Init`** (Lean 4.36.0): `lean4export Init` produces 58,547 declarations (347 MB NDJSON;
not checked in), and MoonLean checks all of them in ~30 s (0.5 GB peak memory) on an Apple M-series
laptop, or ~8 s with `-j 8` (about 1 GB in total: the workers share the parent's memory):

```sh
LEAN_PATH="$(lean --print-libdir)" lean4export Init > /tmp/init.ndjson
_build/native/release/build/cmd/moonlean/moonlean.exe /tmp/init.ndjson
```

> `test06` is a `def`: Lean rejects it as a `theorem` since `(α : Sort u) → α → α` is not a `Prop`.

## 🧱 Layout

| File | What it does |
| --- | --- |
| [`kernel/level.mbt`](kernel/level.mbt) | Universe levels; `≤`/`=` decided by case-splitting on `imax` |
| [`kernel/expr.mbt`](kernel/expr.mbt) | Hash-consed expressions (intern table), instantiate/abstract (locally nameless), printing |
| [`kernel/env.mbt`](kernel/env.mbt) | Environment, declarations, checking axioms/defs/theorems |
| [`kernel/typechecker.mbt`](kernel/typechecker.mbt) | Type inference |
| [`kernel/whnf.mbt`](kernel/whnf.mbt) | Reduction: β, ζ, δ, ι (recursors, incl. K and struct eta; `Quot.lift`/`Quot.ind`), projections, `Nat` literal arithmetic, string literal → `String.ofList` expansion |
| [`kernel/defeq.mbt`](kernel/defeq.mbt) | Definitional equality: lazy δ, proof irrelevance, η, struct η, string literal expansion, unit-like types |
| [`kernel/inductive.mbt`](kernel/inductive.mbt) | (Mutual) inductive types: positivity, universe checks, constructors |
| [`kernel/recursor.mbt`](kernel/recursor.mbt) | **Recursor generation** for inductive types |
| [`kernel/inductive_claimed.mbt`](kernel/inductive_claimed.mbt) | Compares the exported inductive types and recursors with the generated ones |
| [`kernel/nested.mbt`](kernel/nested.mbt) | Nested inductive types: translated to auxiliary mutual types and back |
| [`kernel/quot.mbt`](kernel/quot.mbt) | Quotients: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` with kernel-built types, and their reduction |
| [`export/export.mbt`](export/export.mbt) | Streaming NDJSON parser |
| [`cmd/moonlean`](cmd/moonlean/main.mbt) | Command-line checker |
| [`cmd/bench`](cmd/bench/main.mbt) | Times reading, parsing and checking an export |

Tests sit next to the code: [`export/export_test.mbt`](export/export_test.mbt) checks the exports
in [`tests/lean`](tests/lean) and the declarations MoonLean must accept or reject (bad proofs, non-positive
inductives, a tampered `Nat.rec` or `Quot.ind`, tampered mutual/nested recursors, invalid nested
occurrences, wrong `Quot.lift` results and string equalities).
[`export/soundness_test.mbt`](export/soundness_test.mbt) audits MoonLean against Lean's kernel soundness
fixes around v4.33.1: `is_prop` must require a sort (lean4#14807), `is_def_eq` must not depend on
earlier queries (lean4#14806), and occurrences of the types being declared must be uniform and
well typed, also in the parameters of nested occurrences (lean4#14576, lean4#14582).
Exports in [`tests/lean/reject`](tests/lean/reject) contain declarations MoonLean must reject, so CI
does not require them to check cleanly; the test asserts the exact set of rejections.
The `*_wbtest.mbt` files test kernel internals.

## ⚡ Design notes

- **Hash-consing** 🔗: every expression is interned in an open-addressing table, so structurally
  equal terms (up to binder names and info) are the same object. Equality is an O(1) id
  comparison, and the id-keyed caches (`whnf`, inference, defeq successes *and* failures) hit
  for any equal term.
- **Generational interning** ♻️: terms created while checking a declaration go to a scratch
  table that is dropped when `Env::add` returns, except for the terms of the constants it
  added, which are promoted to the permanent table. Memory stays proportional to the
  environment instead of to all the work done checking it.
- **Parsing** 📄: the export is read as bytes. Name, level and expression lines (nearly all
  of them) are tokenized into reused buffers; other lines go through `@json.parse`.
- **Recursion limit** 🪜: `whnf`, `is_def_eq` and type inference count their nesting, and a
  declaration that nests more than `Env`'s `max_depth` fails with `deep recursion` (reported
  like any other failure under `-k`) instead of overflowing the stack. Init and Std nest at most
  about 6,200 deep. The native `moonlean` checks on a thread with a 1 GiB stack and a limit of
  200,000; elsewhere the default limit (10,000 native, 400 wasm-gc, 200 JS) fits the default
  stack of an optimized build.
- **Streaming** 🌊: `@export.Parser` is fed the export in chunks (16 MB in the native build) and
  hands on each declaration as soon as its line is read; `moonlean` checks it right away and drops
  it. Neither the input nor the declarations are held in memory, so exports of any size (over
  2 GiB, e.g. all of Mathlib) can be checked.
- **Dropping proofs** 🗑️: most of an export is theorem values, which nothing needs once they are
  checked (Lean's kernel may unfold a theorem, but rarely does). `moonlean` parses with
  `Parser::new(drop_proofs=true)`: compound expressions are only recorded, as their kind and the
  ids of their parts (12 bytes per id), and a declaration's terms are built when its line is read,
  in a scratch generation. The environment keeps theorems without their values
  (`Env::drop_theorem_values`), so a value's terms are freed after checking, and those that are
  still needed (types, definitions) are kept by id. A dropped value, or a dropped term a later
  line refers to, is built again from the records when needed.
- **Locally nameless** 📛: binders are opened with free variables. Runs of binders are
  opened and closed with one substitution (`instantiate_rev` / `abstract_fvars`) rather
  than one per binder.
- **Sum types** 🧩: levels, expression nodes and declarations are enums handled by pattern matching.
- **Errors** 💥: checking code raises `KernelError`; `Env::add` reports the first one.

The exporter's recursors are not trusted: MoonLean generates each recursor and its
reduction rules itself and rejects the declaration if the exported ones differ.
For nested types (`inductive Tree | node : List Tree → Tree`), MoonLean follows Lean's kernel: each
nested occurrence `List Tree` is replaced by an auxiliary type `_nested.List_1` with copies of
`List`'s constructors, the resulting mutual declaration is checked and its recursors generated,
and then everything is translated back (`_nested.List_1.rec` becomes `Tree.rec_1` on `List Tree`).
Likewise the types of the four quotient constants are built by MoonLean (after checking that `Eq`
has the expected shape) and the exported ones must match them.

## ⏱️ Benchmark

[`bench.sh`](bench.sh) builds the native release binaries and times them (best of 5) on the test
exports plus `init.ndjson`: 1,200 declarations exported from Lean 4.36's `Init` for 49
`Nat`/`Int`/`BitVec`/`List` theorems. Generating that export needs `lean` and `lean4export`
(set `LEAN4EXPORT`). On an Apple-silicon Mac:

| export | decls | parse | check | end to end |
| --- | ---: | ---: | ---: | ---: |
| basic | 31 | 0 ms | 0 ms | 7 ms |
| funext | 33 | 0 ms | 0 ms | 7 ms |
| mutual | 48 | 1 ms | 1 ms | 8 ms |
| nested | 310 | 4 ms | 11 ms | 24 ms |
| strdecide | 413 | 5 ms | 17 ms | 26 ms |
| init | 1,200 | 19 ms | 71 ms | 97 ms |

Profiles are dominated by interning, substitution (`instantiate`) and freeing each declaration's
scratch terms.

## 🚧 Not yet supported

- Unsafe declarations (rejected)
- `eagerReduce` hints (Lean evaluates `Nat` terms with free variables eagerly inside them)
- Bounds on numeral size (`LEAN_NAT_MAX_SIZE`); MoonLean instead refuses huge exponents and shifts

## 📜 History

MoonLean started as a Go implementation, which was ported line for line to MoonBit and then
removed once the MoonBit version matched it in features, tests and speed.
