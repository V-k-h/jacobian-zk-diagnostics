#!/usr/bin/env python3
"""Theorem E (thm:langweil) on the deployed gadget: the halfGCD-zeroed ScalarMul branches.

For each branch, W is the set of coordinates moving in the tangent space of the full
query-aware export (as in groebner_slice.py).  The slice system of cor:slicelift is built by
substituting every coordinate outside W at the witness into every constraint meeting W; rows
that become identically zero, and exact duplicates, are dropped (both are trivially
redundant).  Lemma lem:fullrank is then checked on the slice generators g_1..g_mu at a_W:
rank of their Jacobian = mu certifies a smooth point on a unique absolutely irreducible
F_p-component C_a of dimension d = |W| - mu and degree delta <= prod deg g_i.  If a kernel
vector moves a target and p >= 32 delta^(13/3), p > 2(d+1) delta^2, the target attains at
least p/(2 delta) distinct values among F_p-points of C_a, each of which lifts to a full
satisfying assignment with the same statement (cor:slicelift).  Exact arithmetic throughout.

Run after the exporter:  STUDY_EXPORTS_DIR=<exports dir> python3 theorem_e_slice.py
Independent cross-check:  sage check_theorem_e_slices.sage   (reads results/theorem-e-slice-systems.json)
"""
import json
import os
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze import affine, echelon, jacobian, load
from groebner_slice import build_slice

ROOT = Path(__file__).resolve().parent


def poly_eval(poly, x, p):
    s = 0
    for mon, c in poly.items():
        t = c
        for v, e in zip(x, mon):
            if e:
                t = t * pow(v, e, p) % p
        s = (s + t) % p
    return s


def poly_grad(poly, x, p):
    n = len(x)
    g = [0] * n
    for mon, c in poly.items():
        for k in range(n):
            if mon[k]:
                t = c * mon[k] % p
                for v, (xv, e) in enumerate(zip(x, mon)):
                    ee = e - 1 if v == k else e
                    if ee:
                        t = t * pow(xv, ee, p) % p
                g[k] = (g[k] + t) % p
    return g


def rank_and_kernel_support(rowsM, n, p):
    """Rank of a dense matrix over F_p and the set of columns moving in its kernel (RREF)."""
    M = [r[:] for r in rowsM]
    piv, r = [], 0
    for c in range(n):
        pr = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [v * inv % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(u - f * v) % p for u, v in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    moving = set(free) | {c for i, c in enumerate(piv) if any(M[i][f] % p for f in free)}
    return len(piv), moving


SYSTEMS = {}   # slice systems, saved for the independent Sage cross-check


def run(name, exports):
    obj, p, rows, a, fixed, targets, digest = load(exports / f"{name}.json")
    assert not any((affine(l, a, p) * affine(r, a, p) - affine(o, a, p)) % p for l, r, o in rows)
    M = [{j: 1} for j in fixed] + jacobian(rows, a, p)
    _piv, _free, expr, _ = echelon(M, len(a), p)
    W = sorted(j for j in range(len(a)) if expr[j])
    gens = build_slice(rows, a, W, p)
    aW = [a[j] % p for j in W]
    assert all(poly_eval(g, aW, p) == 0 for g in gens), "slice generators must vanish at a_W"
    J = [poly_grad(g, aW, p) for g in gens]
    mu = len(gens)
    rk, moving = rank_and_kernel_support(J, len(W), p)
    degs = [max(sum(m) for m in g) for g in gens]
    delta = 1
    for dg in degs:
        delta *= dg
    d = len(W) - mu
    SYSTEMS[name] = {"p": p, "W": W, "aW": aW, "targets": [t for t in targets if t in W],
                     "gens": [[[list(m), c] for m, c in g.items()] for g in gens]}
    rec = {"branch": name, "sha256": digest, "W": W, "slice_generators": mu,
           "generator_degrees": degs, "jacobian_rank": rk, "full_row_rank": rk == mu,
           "component_dimension": d, "degree_bound": delta}
    out = []
    for t in targets:
        if t not in W:
            continue
        moves = W.index(t) in moving
        lw_degree = p ** 3 >= 32 ** 3 * delta ** 13      # p >= 32 delta^(13/3), in integers
        lw_dim = p > 2 * (d + 1) * delta * delta
        certified = rk == mu and moves and lw_degree and lw_dim
        r = dict(rec, target=t, kernel_moves_target=moves,
                 lang_weil_degree_condition=bool(lw_degree), lang_weil_dimension_condition=lw_dim,
                 theorem_e_certified=certified,
                 lower_bound_distinct_values=(f"p/{2 * delta}" if certified else None))
        out.append(r)
        print(f"{name} target {t}: |W|={len(W)} mu={mu} degs={degs} rank={rk} d={d} "
              f"delta<={delta} moves={moves} -> Thm E {'CERTIFIED: >= p/' + str(2*delta) if certified else 'not certified'}")
    return out


def main():
    exports = Path(os.environ.get("STUDY_EXPORTS_DIR", ROOT / "exports"))
    results = []
    for name in ["scalar_1_zero_decomp", "scalar_12345_zero_decomp",
                 "scalar_54321_zero_decomp", "scalar_0_zero_decomp"]:
        results.extend(run(name, exports))
    (ROOT / "results" / "theorem-e-slices.json").write_text(json.dumps(results, indent=1) + "\n")
    (ROOT / "results" / "theorem-e-slice-systems.json").write_text(json.dumps(SYSTEMS) + "\n")
    print("results -> results/theorem-e-slices.json")


if __name__ == "__main__":
    main()
