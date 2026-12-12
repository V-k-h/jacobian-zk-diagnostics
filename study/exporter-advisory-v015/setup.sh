#!/usr/bin/env bash
# Make ./gnark-v0.15.0-spy: gnark v0.15.0 from the module cache plus spy/zz_spy_export.go.
set -euo pipefail
cd "$(dirname "$0")"
GOFLAGS=-mod=mod go mod download github.com/consensys/gnark@v0.15.0
SRC=$(go env GOMODCACHE)/github.com/consensys/gnark@v0.15.0
rm -rf gnark-v0.15.0-spy && cp -r "$SRC" gnark-v0.15.0-spy && chmod -R u+w gnark-v0.15.0-spy
cp spy/zz_spy_export.go.txt gnark-v0.15.0-spy/std/algebra/native/sw_bls12377/zz_spy_export.go
