#!/usr/bin/env bash
# Compares Go and native MoonBit nael on the test exports plus a large Init export
# (best of 5). Requires go, moon, python3; for the Init export also lean and lean4export
# (set LEAN4EXPORT to its binary; default: lean4export on PATH).
set -euo pipefail
cd "$(dirname "$0")"
root=$(cd .. && pwd)
out=${BENCH_DIR:-/tmp/nael-bench}
mkdir -p "$out/gobench"

# Init-heavy theorems whose dependencies avoid mutual/nested inductives (~1,200 declarations).
init_names="Nat.gcd_mul_lcm Nat.lcm_comm Int.emod_emod_of_dvd Int.ediv_emod_unique Nat.log2_lt
BitVec.add_comm BitVec.mul_comm Int.natAbs_mul List.length_reverse List.filter_append Nat.min_comm
Nat.max_comm Int.sub_sub Nat.shiftLeft_eq UInt64.toNat_add Nat.mod_mod_of_dvd Nat.dvd_antisymm
Nat.Coprime List.zip_map Int.toNat_sub Nat.div_add_mod List.mem_append Nat.sub_add_cancel
Int.mul_comm Array.size_push Int.mul_ediv_cancel Int.natAbs_dvd Int.gcd_comm Int.lcm_comm
Nat.gcd_assoc Nat.lcm_assoc BitVec.add_assoc BitVec.sub_self BitVec.toNat_mul BitVec.mul_assoc
UInt32.toNat_add UInt8.toNat_add Fin.val_add Int.pow_succ Nat.pow_le_pow_left Nat.mul_div_cancel
Nat.div_div_eq_div_mul Nat.mod_two_eq_zero_or_one Int.sign_mul Int.neg_mul Int.add_assoc
Int.sub_add_cancel Nat.lt_pow_self Nat.one_lt_two_pow"
if [ ! -s "$out/init.ndjson" ]; then
  echo 'theorem benchAnchor : True := trivial' > "$out/Bench.lean"
  (cd "$out" && lean -o Bench.olean Bench.lean)
  # shellcheck disable=SC2086
  LEAN_PATH="$(lean --print-libdir):$out" "${LEAN4EXPORT:-lean4export}" Bench -- $init_names \
    > "$out/init.ndjson"
fi

# Go has no phase timing in cmd/nael, so build a small harness against the module.
cat > "$out/gobench/go.mod" <<MOD
module gobench
$(grep "^go " "$root/go.mod")
require github.com/lukehoban/nael v0.0.0
replace github.com/lukehoban/nael => $root
MOD
cat > "$out/gobench/main.go" <<'GO'
package main

import (
	"fmt"
	"os"
	"time"

	"github.com/lukehoban/nael/export"
	"github.com/lukehoban/nael/kernel"
)

func main() {
	start := time.Now()
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	decls, err := export.Parse(f)
	if err != nil {
		panic(err)
	}
	parsed := time.Now()
	env := kernel.NewEnvironment()
	for _, d := range decls {
		if err := env.Add(d); err != nil {
			panic(err)
		}
	}
	checked := time.Now()
	fmt.Printf("parse %d ms, check %d ms, %d declarations\n",
		parsed.Sub(start).Milliseconds(), checked.Sub(parsed).Milliseconds(), len(decls))
}
GO
(cd "$out/gobench" && go build -o ../go-bench . && cd "$root" && go build -o "$out/go-nael" ./cmd/nael)
moon build --target native --release >/dev/null 2>&1
mb=_build/native/release/build/cmd

python3 - "$out" "$mb" "$root/tests/lean/basic.ndjson" "$root/tests/lean/strdecide.ndjson" \
  "$out/init.ndjson" <<'PY'
import re, subprocess, sys, time
out, mb, files = sys.argv[1], sys.argv[2], sys.argv[3:]
impls = {"Go": (f"{out}/go-bench", f"{out}/go-nael"),
         "MoonBit native": (f"{mb}/bench/bench.exe", f"{mb}/nael/nael.exe")}
print("| file | decls | impl | parse | check | end to end |")
print("| --- | ---: | --- | ---: | ---: | ---: |")
for f in files:
    for name, (bench, nael) in impls.items():
        parse = check = wall = float("inf")
        for _ in range(5):
            # Go's parser streams the file, so its parse time includes reading it.
            line = subprocess.check_output([bench, f], text=True)
            m = re.search(r"parse (\d+) ms, check (\d+) ms, (\d+)", line)
            read = re.match(r"read (\d+) ms", line)
            p = int(m[1]) + (int(read[1]) if read else 0)
            parse, check = min(parse, p), min(check, int(m[2]))
            t = time.perf_counter()
            subprocess.run([nael, f], check=True, stdout=subprocess.DEVNULL)
            wall = min(wall, time.perf_counter() - t)
        print(f"| {f.rsplit('/', 1)[1]} | {m[3]} | {name} | {parse} ms | {check} ms | {wall*1000:.0f} ms |")
PY
