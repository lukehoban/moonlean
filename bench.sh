#!/usr/bin/env bash
# Times native MoonLean on the test exports plus a large Init export (best of 5).
# Requires moon and python3; for the Init export also lean and lean4export
# (set LEAN4EXPORT to its binary; default: lean4export on PATH).
set -euo pipefail
cd "$(dirname "$0")"
out=${BENCH_DIR:-/tmp/moonlean-bench}
mkdir -p "$out"

# Init-heavy theorems (~1,200 declarations).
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

moon build --target native --release >/dev/null 2>&1
mb=_build/native/release/build/cmd

python3 - "$mb" tests/lean/basic.ndjson tests/lean/funext.ndjson tests/lean/mutual.ndjson \
  tests/lean/nested.ndjson tests/lean/strdecide.ndjson \
  "$out/init.ndjson" <<'PY2'
import re, subprocess, sys, time
mb, files = sys.argv[1], sys.argv[2:]
print("| file | decls | read | parse | check | end to end |")
print("| --- | ---: | ---: | ---: | ---: | ---: |")
for f in files:
    read = parse = check = wall = float("inf")
    for _ in range(5):
        line = subprocess.check_output([f"{mb}/bench/bench.exe", f], text=True)
        m = re.search(r"read (\d+) ms, parse (\d+) ms, check (\d+) ms, (\d+)", line)
        read, parse, check = min(read, int(m[1])), min(parse, int(m[2])), min(check, int(m[3]))
        t = time.perf_counter()
        subprocess.run([f"{mb}/moonlean/moonlean.exe", f], check=True, stdout=subprocess.DEVNULL)
        wall = min(wall, time.perf_counter() - t)
    print(f"| {f.rsplit('/', 1)[1]} | {m[4]} | {read} ms | {parse} ms | {check} ms | {wall*1000:.0f} ms |")
PY2
