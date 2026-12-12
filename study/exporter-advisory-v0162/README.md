Patched controls for GHSA-3mvx-pp85-pm65 items 3, 7 and 9 at gnark v0.16.2 (see main.go).

    GOTOOLCHAIN=local ADVISORY_EXPORT_DIR=<dir> go run . prove
    python3 ../advisory_sweep.py <bls12377 exports> <v015 exports> <dir>

Item 2 has no control: the torus pairing is not present in v0.16.x.
