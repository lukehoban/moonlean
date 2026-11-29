# MoonLean 🧮

[![CI](https://github.com/lukehoban/moonlean/actions/workflows/ci.yml/badge.svg)](https://github.com/lukehoban/moonlean/actions/workflows/ci.yml)

A small Lean 4 kernel written in [MoonBit](https://www.moonbitlang.com). It re-checks, from
scratch, the declarations that [lean4export](https://github.com/leanprover/lean4export) writes
out (NDJSON format 3.x). Lean produces the terms and MoonLean checks them.

## ✨ What's different

- **Small.** About 4,700 lines (kernel 3,200, export parser 1,150, CLI 300), against about
  7,200 for [nanoda](https://github.com/ammkrn/nanoda_lib) and 6,300 for Lean's C++ kernel.
- **Checks all of Mathlib.** It checks 691,128 declarations in about 22 minutes with a 13 GB peak,
  and a 204,583-declaration proof of the Riemann Hypothesis in about 33 minutes with 20 GB.
- **Runs anywhere MoonBit does.** The same kernel builds for native, wasm-gc and JavaScript, so it
  can check exports in a browser.
- **Trusts no recursor.** MoonLean generates every recursor and its reduction rules itself, and
  builds the quotient types itself. It rejects a declaration if the exported ones differ.
  Nested inductives are translated to auxiliary mutual types and back, as in Lean's kernel.
- **Memory follows the environment, not the work.** Terms are hash-consed, so equality is an id
  comparison and every cache hits on structurally equal terms. Terms created while checking a
  declaration go to a scratch generation. When the declaration is added, the terms its constants
  keep are promoted and the rest are freed.
- **Streams and drops proofs.** The export is read in chunks, from a file, a `.zst` file or stdin,
  and each declaration is checked as soon as it is read. Compound terms are kept only as compact
  records (12 bytes each). Theorem values are freed after checking and rebuilt from the records
  if they are ever unfolded.
- **Fails one declaration, not the whole run.** Reduction, inference and defeq count their
  nesting, so a term that is too deep fails its declaration with `deep recursion` instead of
  overflowing the stack. With `-k`, failures are sorted into root causes and the cascades they
  cause.

## 🚀 Examples

```sh
moon test --target native            # also --target wasm-gc, --target js
moon build --target native --release
alias moonlean=_build/native/release/build/cmd/moonlean/moonlean.exe

moonlean -v tests/lean/basic.ndjson          # ✓ each declaration as it passes
moonlean -k mathlib.ndjson.zst               # decompressed through zstd -dc
lean4export Mathlib | moonlean -k -          # check while exporting; nothing stored
```

`-v` prints each declaration's name before checking it. `-k` keeps going after a failure and
reports only the root causes; `-v` also lists the cascades:

```
$ moonlean -k tests/lean/reject/soundness.ndjson
error: IsProp.observe: type expected, got (NonTrans.gate NonTrans.witness)
error: Proj.wrongProj: projection of non-structure value: (Proj.W.mk Bool.true).1
root cause: IsProp.observe (1 cascade)
root cause: Proj.wrongProj
checked 131 declarations, 3 failed (2 root causes, 1 cascade)
```

The checked-in exports in [`tests/lean`](tests/lean) each exercise a feature. They are checked
together with their `Init` dependencies, and can be regenerated with
[`export.sh`](tests/lean/export.sh).

| Source | Exercises |
| --- | --- |
| [`Basic.lean`](tests/lean/Basic.lean) | Pi, universes, `let`, `Eq.rec`, `n + 0 = n` by computation |
| [`Funext.lean`](tests/lean/Funext.lean) | Quotients (`funext` via `Quot.sound`) |
| [`StrDecide.lean`](tests/lean/StrDecide.lean) | `"ab" ++ "c" = "abc" := by decide`: string literals, structure η |
| [`Mutual.lean`](tests/lean/Mutual.lean) | Mutual and reflexive inductives |
| [`Nested.lean`](tests/lean/Nested.lean) | Nested inductives (`List Tree`, `Array (Rose α)`, `Lean.Syntax`) |
| [`Probes.lean`](tests/lean/Probes.lean) | Features used by the RH proof: `decide +kernel` on `2 ^ 70000`, `partial`, mutual reflexive types |
| [`AbbrevArgs.lean`](tests/lean/AbbrevArgs.lean) | Lazy δ compares arguments only for regular definitions |
| [`RecStruct.lean`](tests/lean/RecStruct.lean) | Projections out of recursive structures |
| [`QuotProj.lean`](tests/lean/QuotProj.lean) | Projection of a partial `Quot.lift` applied to `Quot.mk` |
| [`ProjLazy.lean`](tests/lean/ProjLazy.lean) | Lazy unfolding under projections, before whnf to a constructor |
| [`Soundness.lean`](tests/lean/Soundness.lean) | The cases behind Lean kernel fixes lean4#14576, #14582, #14806 and #14807, which must be rejected ([`reject/`](tests/lean/reject)) |

All of `Init` (58,547 declarations) checks in about 30 s with a 0.5 GB peak:

```sh
LEAN_PATH="$(lean --print-libdir)" lean4export Init > /tmp/init.ndjson
moonlean /tmp/init.ndjson
```

## 🌐 Browser Apps (`wasm-gc`)

Run `./tutorial/serve.sh` to build the 264 KB `wasm-gc` bundle and serve both static web apps locally (or `./tutorial/serve.sh --build-pages _pages` to assemble the combined GitHub Pages bundle deployed by [`.github/workflows/pages.yml`](.github/workflows/pages.yml)):

- **[`site/`](site)** ([`lukehoban.com/moonlean`](https://lukehoban.com/moonlean/) · local `http://localhost:8123/site/`): Drop any `.ndjson` / `.ndjson.gz` `lean4export` file into your browser to kernel-check it in WebAssembly with `-k` root-cause triage, post-verification `#anatomy` / `#print axioms` inspection, and benchmark comparisons across `Init`, `Mathlib`, and `grh-lean`.
- **[`tutorial/web/`](tutorial)** ([`lukehoban.com/leankernel`](https://lukehoban.com/leankernel/) / [`lukehoban.com/moonlean/leankernel`](https://lukehoban.com/moonlean/leankernel/) · local `http://localhost:8123/tutorial/web/`): *"Lean, as the kernel sees it"* — a 10-lesson interactive tutorial on Lean 4's trusted type checker with exercises, quizzes, and a live 5-layer check of the Riemann Hypothesis proof spine.

## 🧱 Layout

- [`kernel/`](kernel): levels, hash-consed expressions, type inference, whnf, defeq, inductives,
  recursors, nested inductives, quotients and interactive queries (`query.mbt`).
- [`export/`](export): the streaming NDJSON tokenizer and parser.
- [`cmd/moonlean`](cmd/moonlean): the command-line checker.
- [`site/`](site): the drop-in WebAssembly `.ndjson` / `.ndjson.gz` verifier and benchmark showcase.
- [`tutorial/`](tutorial): the interactive browser tutorial and `wasm-gc` playground.

## 🚧 Not supported

- Unsafe declarations. They are rejected, or skipped and reported under `-k`.
- `eagerReduce` hints.
- `LEAN_NAT_MAX_SIZE`. Instead, MoonLean refuses huge exponents and shifts.
