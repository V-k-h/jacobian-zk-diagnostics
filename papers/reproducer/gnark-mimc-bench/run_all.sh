#!/usr/bin/env bash
# Regenerate every row of the paper's scale tables (Tables scale, topo, planted) on this machine.
# Usage: run_all.sh <outdir>      (exports are large; keep them out of the repo)
# Needs Go (go.mod's version), python3; each measurement is its own process.
set -euo pipefail
OUT=${1:?outdir}; mkdir -p "$OUT"
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
BIN="$OUT/zksm-gnark"
(cd "$ROOT/frontends/gnark" && GOWORK=off go build -o "$BIN" .)
cap() { systemd-run --user --scope -q -p MemoryMax=8G "$@" 2>/dev/null || "$@"; }

export_pair() {  # name env... : clean r1cs + honest witness
  local tag=$1 circ=$2; shift 2
  env "$@" "$BIN" "$circ" "$OUT/$tag.r1cs.json" 2>/dev/null
  env "$@" "$BIN" witness "$circ" "$OUT/$tag.wit.json" 2>/dev/null
}
export_plant() { # planted r1cs + witness at delta 0 + witness at delta 7 (may not solve)
  local tag=$1 circ=$2; shift 2
  env GNARK_PLANT=1 "$@" "$BIN" "$circ" "$OUT/$tag.r1cs.json" 2>/dev/null
  env GNARK_PLANT=1 GNARK_PLANT_DELTA=0 "$@" "$BIN" witness "$circ" "$OUT/$tag.wit.json" 2>/dev/null
  if env GNARK_PLANT=1 GNARK_PLANT_DELTA=7 "$@" "$BIN" witness "$circ" "$OUT/$tag.wit7.json" 2>/dev/null
  then echo "$tag: delta-7 witness solves"; else rm -f "$OUT/$tag.wit7.json"; echo "$tag: delta-7 witness does not solve"; fi
}

for n in 3 20 60 120 200; do
  export_pair  chain$n       mimcchain GNARK_MIMC=$n
  export_plant chain$n-plant mimcchain GNARK_MIMC=$n
done
export_pair  merkle5       merklepath GNARK_MERKLE_K=5
export_plant merkle5-plant merklepath GNARK_MERKLE_K=5
export_pair  merkle20       merklepath GNARK_MERKLE_K=20
export_plant merkle20-plant merklepath GNARK_MERKLE_K=20
export_pair  tree6       mimctree GNARK_TREE_K=6
export_plant tree6-plant mimctree GNARK_TREE_K=6
export_pair  eddsa eddsaverify
export_plant chain200-every20 mimcchain GNARK_MIMC=200 GNARK_PLANT_EVERY=20
export_plant chain200-every2  mimcchain GNARK_MIMC=200 GNARK_PLANT_EVERY=2

RES="$OUT/results.jsonl"; : > "$RES"
for rep in 1 2 3; do   # three repetitions; the table reports the median
  for t in chain3 chain20 chain60 chain120 chain200 merkle5 eddsa merkle20 tree6 \
           chain3-plant chain20-plant chain60-plant chain120-plant chain200-plant \
           tree6-plant merkle5-plant merkle20-plant chain200-every20 chain200-every2; do
    sec=(); [ -f "$OUT/$t.wit7.json" ] && sec=(--second "$OUT/$t.wit7.json")
    line=$(cap python3 "$HERE/bench_one.py" "$OUT/$t.r1cs.json" "$OUT/$t.wit.json" "${sec[@]}")
    echo "{\"instance\":\"$t\",\"rep\":$rep,${line#\{}" | tee -a "$RES"
  done
  S="$ROOT/papers/reproducer/gnark-scalarmul"
  line=$(cap python3 "$HERE/bench_one.py" "$S/circuit.r1cs.json" "$S/wit.honest.json")
  echo "{\"instance\":\"scalarmul\",\"rep\":$rep,${line#\{}" | tee -a "$RES"
done
for t in chain1 chain3; do  # dense baseline, once
  [ -f "$OUT/$t.r1cs.json" ] || export_pair chain1 mimcchain GNARK_MIMC=1
  line=$(cap python3 "$HERE/bench_one.py" "$OUT/$t.r1cs.json" "$OUT/$t.wit.json" dense)
  echo "{\"instance\":\"$t\",\"rep\":1,${line#\{}" | tee -a "$RES"
done
