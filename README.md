# nael 🧮

[![CI](https://github.com/lukehoban/nael/actions/workflows/ci.yml/badge.svg)](https://github.com/lukehoban/nael/actions/workflows/ci.yml)

A small, readable Lean 4 kernel (type checker) written in [MoonBit](https://www.moonbitlang.com).

It reads declarations exported by [lean4export](https://github.com/leanprover/lean4export)
(NDJSON format 3.x) and re-checks them from scratch. There is no elaborator/front end:
Lean produces the terms, nael checks them.

## 🚀 Usage

Install MoonBit (`curl -fsSL https://cli.moonbitlang.com/install/unix.sh | bash`), then:

```sh
moon test --target native            # also: --target wasm-gc, --target js
moon build --target native --release
_build/native/release/build/cmd/nael/nael.exe -v tests/lean/basic.ndjson
```

`-v` prints each declaration as it is checked; `-k` reports failing declarations and keeps going.
`moon run --target native cmd/nael -- -v tests/lean/basic.ndjson` works too. nael builds and
passes its tests on the native, wasm-gc and JS backends (moon 0.1.20261119, moonc v0.10.22).
File IO uses [`moonbitlang/x/fs`](https://mooncakes.io/docs/moonbitlang/x/fs), so the same
code runs on every backend.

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

🏔️ **All of `Init`** (Lean 4.36.0): `lean4export Init` produces 58,547 declarations (347 MB NDJSON;
not checked in), and nael checks all of them in ~41 s (6.1 GB peak memory) on an Apple M-series laptop:

```sh
LEAN_PATH="$(lean --print-libdir)" lean4export Init > /tmp/init.ndjson
_build/native/release/build/cmd/nael/nael.exe /tmp/init.ndjson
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
| [`export/export.mbt`](export/export.mbt) | NDJSON parser |
| [`cmd/nael`](cmd/nael/main.mbt) | Command-line checker |
| [`cmd/bench`](cmd/bench/main.mbt) | Times reading, parsing and checking an export |

Tests sit next to the code: [`export/export_test.mbt`](export/export_test.mbt) checks the exports
in [`tests/lean`](tests/lean) and the declarations nael must accept or reject (bad proofs, non-positive
inductives, a tampered `Nat.rec` or `Quot.ind`, tampered mutual/nested recursors, invalid nested
occurrences, wrong `Quot.lift` results and string equalities).
The `*_wbtest.mbt` files test kernel internals.

## ⚡ Design notes

- **Hash-consing** 🔗: every expression is interned in a `@hashmap.HashMap`, so structurally
  equal terms (up to binder names and info) are the same object. Equality is an O(1) id
  comparison, and the id-keyed caches (`whnf`, inference, defeq successes *and* failures) hit
  for any equal term.
- **Locally nameless** 📛: binders are opened with free variables. Runs of binders are
  opened and closed with one substitution (`instantiate_rev` / `abstract_fvars`) rather
  than one per binder.
- **Sum types** 🧩: levels, expression nodes and declarations are enums handled by pattern matching.
- **Errors** 💥: checking code raises `KernelError`; `Env::add` reports the first one.

The exporter's recursors are not trusted: nael generates each recursor and its
reduction rules itself and rejects the declaration if the exported ones differ.
For nested types (`inductive Tree | node : List Tree → Tree`), nael follows Lean's kernel: each
nested occurrence `List Tree` is replaced by an auxiliary type `_nested.List_1` with copies of
`List`'s constructors, the resulting mutual declaration is checked and its recursors generated,
and then everything is translated back (`_nested.List_1.rec` becomes `Tree.rec_1` on `List Tree`).
Likewise the types of the four quotient constants are built by nael (after checking that `Eq`
has the expected shape) and the exported ones must match them.

## ⏱️ Benchmark

[`bench.sh`](bench.sh) builds the native release binaries and times them (best of 5) on the test
exports plus `init.ndjson`: 1,200 declarations exported from Lean 4.36's `Init` for 49
`Nat`/`Int`/`BitVec`/`List` theorems. Generating that export needs `lean` and `lean4export`
(set `LEAN4EXPORT`). On an Apple-silicon Mac:

| export | decls | parse | check | end to end |
| --- | ---: | ---: | ---: | ---: |
| basic | 31 | 0 ms | 1 ms | 6 ms |
| funext | 33 | 0 ms | 0 ms | 5 ms |
| mutual | 48 | 1 ms | 2 ms | 7 ms |
| nested | 310 | 7 ms | 16 ms | 27 ms |
| strdecide | 413 | 9 ms | 25 ms | 38 ms |
| init | 1,200 | 37 ms | 125 ms | 166 ms |

Profiles are dominated by the intern table and memory management.

## 🚧 Not yet supported

- Unsafe declarations (rejected)
- `eagerReduce` hints (Lean evaluates `Nat` terms with free variables eagerly inside them)
- Bounds on numeral size (`LEAN_NAT_MAX_SIZE`); nael instead refuses huge exponents and shifts

## 📜 History

nael started as a Go implementation, which was ported line for line to MoonBit and then
removed once the MoonBit version matched it in features, tests and speed.
