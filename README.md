# nael 🧮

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

> `test06` is a `def`: Lean rejects it as a `theorem` since `(α : Sort u) → α → α` is not a `Prop`.

## 🧱 Layout

| File | What it does |
| --- | --- |
| [`kernel/level.go`](kernel/level.go) | Universe levels; `≤`/`=` decided by case-splitting on `imax` |
| [`kernel/expr.go`](kernel/expr.go) | Hash-consed expressions, instantiate/abstract (locally nameless) |
| [`kernel/intern.go`](kernel/intern.go) | Generic hash-consing table |
| [`kernel/env.go`](kernel/env.go) | Environment, declarations, checking axioms/defs/theorems |
| [`kernel/typechecker.go`](kernel/typechecker.go) | Type inference |
| [`kernel/whnf.go`](kernel/whnf.go) | Reduction: β, ζ, δ, ι (recursors, incl. K and struct eta), projections, `Nat` literal arithmetic |
| [`kernel/defeq.go`](kernel/defeq.go) | Definitional equality: lazy δ, proof irrelevance, η, struct η, unit-like types |
| [`kernel/inductive.go`](kernel/inductive.go) | Inductive types: positivity, universe checks, **recursor generation** |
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

## 🚧 Not yet supported

- Mutual and nested inductive types
- Quotients (`Quot`)
- String literal ↔ `String.mk` conversion
- Unsafe declarations (rejected)
