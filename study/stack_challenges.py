#!/usr/bin/env python3
"""Multi-challenge stacked Jacobian for a commit-and-prove relation (gnark api.Commit).

Inputs: K exports of one compiled relation at one statement, solved under K distinct challenges (the
commitment hint overridden), each carrying the Groth16 commitment metadata (exporter-patched
`go run . modmul-stack`). The shared columns are the conditioned wires, the targets, and the
committed wires: the values the commitment binds before the challenge. Every other wire gets one copy
per challenge, and in each copy the challenge wire is conditioned (it is a function of the committed
values). The stacked matrix is

    M^(K) = [ E_shared-conditioned ; E_challenge copies ; J(a_1) | ... | J(a_K) ]

with J(a_k) acting on (shared, copy k). Zero target projection of ker M^(K) certifies first-order
rigidity of the targets in the relation that holds for every one of the K challenges; for K above the
challenge degree of the substituted residuals this is the identity relation (the stacked-challenge
theorem, under its lifting hypotheses). The honest solves must agree on every shared wire; the script
checks this and every row at every solve before stacking.

With --membership, every LogUp query wire (detected from its (gamma + c w) * u = const row) gets the
Jacobian row of table membership, dw = 0 (see lookup_queries).

Usage: stack_challenges.py [--membership] <export_c0.json> <export_c1.json> ...   (one line per K)
"""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze import echelon, jacobian, load  # noqa: E402
from certificate_checker import rank as dense_rank, values  # noqa: E402


def lookup_queries(rows, challenge, committed):
    """LogUp query wires: a row (gamma' + c w) * u = const, gamma' a challenge-dependent wire and w a
    committed wire that does not depend on the challenge (gnark's logderivarg query side). Table
    membership w in T, with T finite and its entries distinct, has the Jacobian row g'(w) dw = 0 with
    g' nonzero at every entry, i.e. dw = 0: these wires get a fixing row under --membership."""
    dep = set(challenge)
    changed = True
    while changed:
        changed = False
        for (lc, l), (rc, r), (oc, o) in rows:
            if (set(l) | set(r)) & dep:
                for j in o:
                    if j not in dep and j != 0:
                        dep.add(j)
                        changed = True
    queries = set()
    for (lc, l), (rc, r), (oc, o) in rows:
        for A, B in ((l, r), (r, l)):
            aw = [j for j in A if j != 0]
            if len(aw) == 2 and len(B) == 1 and set(o) <= {0} and any(j in dep for j in aw):
                q = [j for j in aw if j not in dep and j in committed]
                if len(q) == 1:
                    queries.add(q[0])
    return queries


def main():
    membership = "--membership" in sys.argv
    paths = [a for a in sys.argv[1:] if not a.startswith("--")]
    loaded = [load(pth) for pth in paths]
    obj0, p, rows, _, fixed0, targets, _ = loaded[0]
    meta = obj0.get("commitments") or []
    committed = set(j for c in meta for j in c["committed"])
    challenge = [c["commitment_index"] for c in meta]
    n = len(obj0["values"])
    shared = set(fixed0) | set(targets) | committed
    for obj, p2, rows2, a, fx, tg, _ in loaded:
        assert p2 == p and len(rows2) == len(rows) and tg == targets, "not the same relation"
        assert not any(values(rows2, a, p)), "a solve violates a row"
    sols = [x[3] for x in loaded]
    queries = lookup_queries(rows, challenge, committed) if membership else set()
    diff = [j for j in shared if len({s[j] for s in sols}) > 1]
    chal_vals = [[s[c] for c in challenge] for s in sols]
    print(json.dumps({"relation": obj0["name"], "rows": len(rows), "wires": n,
                      "shared": len(shared), "committed": len(committed), "challenge_wires": challenge,
                      "distinct_challenges": len({tuple(v) for v in chal_vals}),
                      "shared_wires_differing_across_solves": len(diff),
                      "membership_pinned_queries": len(queries)}))
    if diff:
        print("shared wires differ across the honest solves; stacking would not be sound")
        return
    for K in range(1, len(sols) + 1):
        t0 = time.perf_counter()
        col = {}
        for j in sorted(shared):
            col[("s", j)] = len(col)
        for k in range(K):
            for j in range(n):
                if j not in shared:
                    col[(k, j)] = len(col)
        def c_of(k, j):
            return col[("s", j)] if j in shared else col[(k, j)]
        M = [{col[("s", j)]: 1} for j in sorted(fixed0)]
        M += [{col[("s", j)]: 1} for j in sorted(queries)]      # table membership: dw = 0
        for k in range(K):
            for c in challenge:
                if c not in shared:
                    M.append({c_of(k, c): 1})
        for k in range(K):
            for row in jacobian(rows, sols[k], p):
                M.append({c_of(k, j): v for j, v in row.items()})
        _, free, expr, _ = echelon(M, len(col), p)
        tcols = [col[("s", t)] for t in targets]
        moving = [t for t in tcols if expr[t]]
        rT = dense_rank([[expr[t].get(f, 0) for f in free] for t in moving], p) if moving else 0
        print(json.dumps({"K": K, "columns": len(col), "rows": len(M), "nullity": len(free),
                          "moving_targets": len(moving), "r_T": rT,
                          "seconds": round(time.perf_counter() - t0, 2)}), flush=True)


if __name__ == "__main__":
    main()
