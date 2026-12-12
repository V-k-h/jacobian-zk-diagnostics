#!/usr/bin/env python3
"""Time the augmented-Jacobian diagnostic on one exported gnark instance.

Reproduces one row of the paper's scale table (Table: public MiMCChain family).

Usage: bench_one.py <r1cs.json> <wit.json> [dense] [--second <wit2.json>]
Prints one JSON line: sizes, Jacobian nnz, phase timings, peak RSS, verdict.

--second gives a second assignment, for the planted instances (bench_planted.go): it is checked
against every constraint and must agree with the first on the declared inputs. The wires on which
the two differ are then non-unique, independently of the Jacobian, and are compared with the
undetermined set the diagnostic reports at the first assignment.
"""
import json
import os
import resource
import sys
import time

# compose/ lives three levels up from this reproducer directory
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "..", "..", "..", "compose"))
import gnark_jacobian as gj


def main():
    args = sys.argv[1:]
    second = None
    if "--second" in args:
        i = args.index("--second")
        second = args[i + 1]
        del args[i:i + 2]
    r1cs_path, wit_path = args[0], args[1]
    backend = "pure" if len(args) > 2 and args[2] == "dense" else "sparse"

    t0 = time.perf_counter()
    d, p, cons = gj._load_r1cs(r1cs_path)
    wv = gj._load_witness(wit_path)
    t_load = time.perf_counter() - t0

    nwires = d["n_wires"]
    nfix = d["n_public"] + d["n_secret"]
    witness = {i: wv[i] for i in range(nwires)}
    fixed = set(range(nfix))

    # verify the witness satisfies every constraint before analysing
    t0 = time.perf_counter()
    for L, R, O in cons:
        lv = sum(c * witness[w] for w, c in L.items()) % p
        rv = sum(c * witness[w] for w, c in R.items()) % p
        ov = sum(c * witness[w] for w, c in O.items()) % p
        assert (lv * rv - ov) % p == 0
    t_verify = time.perf_counter() - t0

    t0 = time.perf_counter()
    rows = gj._jacobian_rows(cons, witness, fixed, p)
    t_rows = time.perf_counter() - t0
    nnz = sum(len(r) for r in rows)

    # Time elimination alone: `rows` (the augmented matrix M(a), fixing rows included) was
    # assembled once above. Calling undetermined_wires here would assemble it a second time
    # inside the rank timing.
    t0 = time.perf_counter()
    rank = None
    if backend == "sparse":
        import gnark_sparse
        rank, undet = gnark_sparse.sparse_support(rows, nwires, p)
        undet = undet - fixed
    else:
        undet = gj.undetermined_wires(cons, witness, fixed, p, nwires, backend=backend)
    t_rank = time.perf_counter() - t0

    extra = {}
    if rank is not None:
        extra["nullity"] = nwires - rank      # dim ker M(a); M(a) has one column per wire
    if second is not None:
        w2 = gj._load_witness(second)
        assert len(w2) == nwires
        b = {i: w2[i] for i in range(nwires)}
        gj.check_satisfied(cons, b, p)        # raises if any constraint fails
        assert all(b[i] == witness[i] for i in fixed), "assignments differ on a declared input"
        differ = {i for i in range(nwires) if b[i] != witness[i]}
        extra.update({
            "n_differ": len(differ),
            "differ_subset_of_undetermined": differ <= undet,
            "undetermined_equals_differ": differ == undet,
        })

    # ru_maxrss is bytes on macOS, kilobytes on Linux
    ru = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mib = ru / (1 << 20) if sys.platform == "darwin" else ru / (1 << 10)
    print(json.dumps({
        "backend": backend,
        "constraints": len(cons),
        "wires": nwires,
        "jacobian_nnz": nnz,          # nonzeros of M(a), i.e. J(a) plus the fixing rows
        "t_load_s": round(t_load, 3),
        "t_verify_s": round(t_verify, 3),
        "t_rows_s": round(t_rows, 3),
        "t_rank_s": round(t_rank, 3),
        "peak_rss_mib": round(rss_mib, 1),
        "n_undetermined": len(undet),
        **extra,
    }))


if __name__ == "__main__":
    main()
