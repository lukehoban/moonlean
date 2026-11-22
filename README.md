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

[`tests/lean/Basic.lean`](tests/lean/Basic.lean) contains the first milestone — lambdas and Pi,
de Bruijn indices, universe polymorphism, `let`/zeta, `Eq.refl`, `▸` (via `Eq.rec`)
and `n + 0 = n` by computation. Its export (plus dependencies such as `Nat`, `Nat.add`,
`HAdd`, `OfNat`) is checked in as [`basic.ndjson`](tests/lean/basic.ndjson); regenerate it with
[`tests/lean/export.sh`](tests/lean/export.sh).

Two larger targets are checked together with all their `Init` dependencies:

| Target | Export | Needs |
| --- | --- | --- |
| [`Funext.lean`](tests/lean/Funext.lean): `(fun n : Nat => n + 0) = id := funext Nat.add_zero` | [`funext.ndjson`](tests/lean/funext.ndjson) (33 decls) | quotients (`funext` is proved with `Quot.sound`) |
| [`StrDecide.lean`](tests/lean/StrDecide.lean): `"ab" ++ "c" = "abc" := by decide` | [`strdecide.ndjson`](tests/lean/strdecide.ndjson) (413 decls) | `String`/`Char`/`UInt32`/`BitVec`/`Fin`, `Decidable`, structure η, string literal expansion |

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
| [`kernel/inductive.go`](kernel/inductive.go) | Inductive types: positivity, universe checks, **recursor generation** |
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
Likewise the types of the four quotient constants are built by nael (after checking that `Eq`
has the expected shape) and the exported ones must match them.

## 🌙 MoonBit port

[`moonbit/`](moonbit) is a line-for-line port to [MoonBit](https://www.moonbitlang.com) with the same
algorithms (hash-consing, batched substitution, the same caches) and the same tests. Errors use
`raise`, and the kernel's node kinds are a sum type with pattern matching.

```sh
cd moonbit
moon test --target js
moon build --target js --release && node _build/js/release/build/cmd/nael/nael.js -v ../tests/lean/basic.ndjson
```

📏 **Size** (non-blank, non-comment lines; `moon fmt` vs `gofmt`):

| | Go | MoonBit |
| --- | ---: | ---: |
| level | 239 | 159 |
| expr (+ intern) | 430 | 358 |
| env | 236 | 176 |
| typechecker | 234 | 248 |
| whnf | 266 | 233 |
| defeq | 234 | 245 |
| inductive | 330 | 365 |
| export | 332 | 301 |
| main | 38 | 37 |
| **total** | **2,339** | **2,122 (−9%)** |
| characters (non-whitespace) | 48.3k | 41.5k (−14%) |

Sum types and `match` shrink levels, the environment and the parser. `moon fmt` puts each
parameter of multi-argument methods on its own line, so typechecker, defeq and inductive
come out longer.

⏱️ **Speed** (`/tmp/init.ndjson`, 414 declarations from Lean's `Init` prelude, best of 5):

| | Go (native) | MoonBit (JS backend, Node 26) |
| --- | ---: | ---: |
| parse | ~22 ms | ~100 ms |
| check | ~63 ms | ~160 ms |
| end to end | ~0.09 s | ~0.31 s |

> ⚠️ Only MoonBit's JS backend could be measured: the native and C backends are not in the
> open-source toolchain build available here, and the wasm-gc build miscompiles string
> interpolation. The JS profile is spread out (GC ≈ 15%, hash maps, the JSON parser) with no
> single hotspot, so native MoonBit would likely be closer to Go (untested).

## 🚧 Not yet supported

- Mutual and nested inductive types
- Quotients and string literal expansion in the MoonBit port (Go only for now)
- Unsafe declarations (rejected)
