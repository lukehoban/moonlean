# nael 🧮

[![CI](https://github.com/lukehoban/nael/actions/workflows/ci.yml/badge.svg)](https://github.com/lukehoban/nael/actions/workflows/ci.yml)

A small, readable Lean 4 kernel (type checker) written in Go.

It reads declarations exported by [lean4export](https://github.com/leanprover/lean4export)
(NDJSON format 3.x) and re-checks them from scratch. There is no elaborator/front end:
Lean produces the terms, nael checks them.

## 🚀 Usage

```sh
go run ./cmd/nael -v tests/lean/basic.ndjson
go test ./...
```

`-v` prints each declaration as it is checked; `-k` reports failing declarations and keeps going.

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
not checked in), and nael checks all of them in ~60 s (8.7 GB peak memory) on an Apple M-series laptop:

```sh
LEAN_PATH="$(lean --print-libdir)" lean4export Init > /tmp/init.ndjson
go run ./cmd/nael /tmp/init.ndjson
```

> `test06` is a `def`: Lean rejects it as a `theorem` since `(α : Sort u) → α → α` is not a `Prop`.

## 🧱 Layout

| File | What it does |
| --- | --- |
| [`kernel/level.go`](kernel/level.go) | Universe levels; `≤`/`=` decided by case-splitting on `imax` |
| [`kernel/expr.go`](kernel/expr.go) | Hash-consed expressions, instantiate/abstract (locally nameless) |
| [`kernel/intern.go`](kernel/intern.go) | Generic hash-consing table |
| [`kernel/env.go`](kernel/env.go) | Environment, declarations, checking axioms/defs/theorems |
| [`kernel/typechecker.go`](kernel/typechecker.go) | Type inference |
| [`kernel/whnf.go`](kernel/whnf.go) | Reduction: β, ζ, δ, ι (recursors, incl. K and struct eta; `Quot.lift`/`Quot.ind`), projections, `Nat` literal arithmetic, string literal → `String.ofList` expansion |
| [`kernel/defeq.go`](kernel/defeq.go) | Definitional equality: lazy δ, proof irrelevance, η, struct η, string literal expansion, unit-like types |
| [`kernel/inductive.go`](kernel/inductive.go) | (Mutual) inductive types: positivity, universe checks, **recursor generation** |
| [`kernel/nested.go`](kernel/nested.go) | Nested inductive types: translated to auxiliary mutual types and back |
| [`kernel/quot.go`](kernel/quot.go) | Quotients: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` with kernel-built types, and their reduction |
| [`export/export.go`](export/export.go) | NDJSON parser |

## ⚡ Design notes

- **Hash-consing** 🔗: every expression and level is interned, so structurally equal terms
  are the same pointer. `t == s` is an O(1) equality check, and the pointer-keyed caches
  (`whnf`, inference, defeq successes *and* failures) hit for any equal term.
- **Locally nameless** 📛: binders are opened with free variables. Runs of binders are
  opened and closed with one substitution (`instantiateRev` / `abstractFVars`) rather
  than one per binder.
- **Panics for errors** 💥: checking code calls `fail(...)`; `Environment.Add` turns it into an error.

The exporter's recursors are not trusted: nael generates each recursor and its
reduction rules itself and rejects the declaration if the exported ones differ.
For nested types (`inductive Tree | node : List Tree → Tree`), nael follows Lean's kernel: each
nested occurrence `List Tree` is replaced by an auxiliary type `_nested.List_1` with copies of
`List`'s constructors, the resulting mutual declaration is checked and its recursors generated,
and then everything is translated back (`_nested.List_1.rec` becomes `Tree.rec_1` on `List Tree`).
Likewise the types of the four quotient constants are built by nael (after checking that `Eq`
has the expected shape) and the exported ones must match them.

## 🌙 MoonBit port

[`moonbit/`](moonbit) is a line-for-line port to [MoonBit](https://www.moonbitlang.com) with the same
algorithms (hash-consing, batched substitution, the same caches) and the same tests. Errors use
`raise`, and the kernel's node kinds are a sum type with pattern matching.

```sh
cd moonbit
moon test --target native   # also: --target wasm-gc, --target js
moon build --target native --release
_build/native/release/build/cmd/nael/nael.exe -v ../tests/lean/basic.ndjson
```

It builds and passes its tests on the native, wasm-gc and JS backends (moon 0.1.20261119,
moonc v0.10.22). File IO uses [`moonbitlang/x/fs`](https://mooncakes.io/docs/moonbitlang/x/fs),
so the same code runs on every backend.

📏 **Size** (non-blank, non-comment lines; `moon fmt` vs `gofmt`):

| | Go | MoonBit |
| --- | ---: | ---: |
| level | 239 | 160 |
| expr (+ intern) | 430 | 384 |
| env | 240 | 178 |
| typechecker | 234 | 248 |
| whnf | 285 | 251 |
| defeq | 245 | 259 |
| inductive | 330 | 365 |
| quot | 108 | 121 |
| export | 341 | 309 |
| main | 38 | 33 |
| **total** | **2,490** | **2,308 (−7%)** |
| characters (non-whitespace) | 53.2k | 46.7k (−12%) |

Sum types and `match` shrink levels, the environment and the parser. `moon fmt` puts each
parameter of multi-argument methods on its own line, so typechecker, defeq and inductive
come out longer.

⏱️ **Speed** (best of 5 on an Apple-silicon Mac; `init.ndjson` is 1,200 declarations
exported from Lean 4.36's `Init` for 49 `Nat`/`Int`/`BitVec`/`List` theorems):

| export | decls | | Go | MoonBit native |
| --- | ---: | --- | ---: | ---: |
| basic | 31 | end to end | 6 ms | 7 ms |
| strdecide | 413 | parse | 13 ms | 10 ms |
| | | check | 25 ms | 22 ms |
| | | end to end | 46 ms | 39 ms |
| init | 1,200 | parse | 48 ms | 40 ms |
| | | check | 120 ms | 120 ms |
| | | end to end | 174 ms | 170 ms |

Native MoonBit is on par with Go. Go's wall-clock time relies on its concurrent garbage
collector: with `GOMAXPROCS=1` its check takes ~175 ms (+45%), while MoonBit's reference
counting runs on one core. On `init`, MoonBit's JS backend (Node 26) takes ~85 ms to parse
and ~240 ms to check, and wasm-gc (`moon run`) ~60 ms and ~145 ms, though reading the file
through `moon run`'s wasm host takes another second.

Two changes brought native MoonBit to parity, both closer to what the Go code does:
`@hashmap.HashMap` (an unordered hash table like Go's `map`) instead of the insertion-ordered
`Map` for the intern table and caches, and a hand-written `Eq`/`Hash` for `Node` that ignores
binder names and info, so hash-consing no longer allocates a normalized key per lookup. Both
profiles are dominated by the intern table (~20%) and memory management.

[`moonbit/bench.sh`](moonbit/bench.sh) regenerates `init.ndjson` (needs `lean` and
`lean4export`) and reproduces the table; [`moonbit/cmd/bench`](moonbit/cmd/bench) times the
MoonBit phases.

## 🚧 Not yet supported

- Mutual and nested inductive types in the MoonBit port (Go only for now)
- Unsafe declarations (rejected; `Init`'s export contains none)
- `eagerReduce` hints (Lean evaluates `Nat` terms with free variables eagerly inside them)
- Bounds on numeral size (`LEAN_NAT_MAX_SIZE`); nael instead refuses huge exponents and shifts
