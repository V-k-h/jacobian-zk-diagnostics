#!/usr/bin/env python3
"""Rank-drop loci from Dulmage-Mendelsohn block determinants (prototype).

Let M(x) = [E_F; J(x)] be the augmented Jacobian (fixed rows for the conditioned wires, then the
derivative of every row L*R - O), an n x n matrix when the circuit is square (rows + |F| = n). Its
entries are affine forms in the witness x. If M(h) is nonsingular at one witness h, det M is a nonzero
polynomial, and every satisfying assignment a with ker M(a) != 0 (in particular every a with first-order
freedom of a declared output, honest or adversarial, on any component) satisfies det M(a) = 0. A
perfect matching of the symbolic sparsity pattern and the strongly connected components of the
column digraph give the block-triangular (Dulmage-Mendelsohn) form, so det M = +-prod det B_k and
the locus is the union of the zero sets of the non-constant block determinants on the variety.

For each non-constant block determinant D_k the script asks cvc5 (QF_FF) for an assignment that
satisfies every row and D_k = 0, then runs the diagnostic (nullity, r_T on the declared outputs) and
the certificates of candidate_first_study.py at that assignment. `unsat` for a block proves that no
satisfying assignment makes that block singular; `unsat` for every block proves M(a) nonsingular at
every satisfying assignment, i.e. every witness is first-order rigid.

  python3 rank_drop_locus.py --circom <circom> --bench <corpus>/benchmarks --only A,B [--out f.json]
"""
import argparse
import json
import random
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import networkx as nx

import fp_root_cert as fpr

sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze import echelon, jacobian  # noqa: E402
from certificate_checker import rank as dense_rank  # noqa: E402


def row_value(row, a, p):
    (lc, l), (rc, r), (oc, o) = row
    lv = (lc + sum(c * a[j] for j, c in l.items())) % p
    rv = (rc + sum(c * a[j] for j, c in r.items())) % p
    ov = (oc + sum(c * a[j] for j, c in o.items())) % p
    return (lv * rv - ov) % p


def diagnose(p, rows, witness, fixed, outputs):
    """Nullity, number of moving outputs and r_T (as corpus_line_study.diagnose)."""
    M = [{j: 1} for j in fixed] + jacobian(rows, witness, p)
    pivots, free, expr, _ = echelon(M, len(witness), p)
    moving_out = [j for j in outputs if expr[j]]
    r_t = dense_rank([[expr[j].get(k, 0) for k in free] for j in moving_out], p) if moving_out else 0
    return len(free), len(moving_out), r_t

ROOT = Path(__file__).resolve().parent

# ---- polynomials over F_p: {monomial (sorted tuple of wires, with repetition): coefficient} --------

def padd(a, b, p):
    out = dict(a)
    for m, c in b.items():
        v = (out.get(m, 0) + c) % p
        if v:
            out[m] = v
        else:
            out.pop(m, None)
    return out


def pmul(a, b, p):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(sorted(m1 + m2))
            v = (out.get(m, 0) + c1 * c2) % p
            if v:
                out[m] = v
            else:
                out.pop(m, None)
    return out


def pscale(a, s, p):
    return {m: c * s % p for m, c in a.items() if c * s % p}


def peval(a, x, p):
    tot = 0
    for m, c in a.items():
        t = c
        for j in m:
            t = t * x[j] % p
        tot += t
    return tot % p


def pdet(mat, p):
    """Determinant of a small square matrix of polynomials (Laplace along the sparsest row)."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    i = min(range(n), key=lambda r: sum(1 for e in mat[r] if e))
    out = {}
    for j, e in enumerate(mat[i]):
        if not e:
            continue
        minor = [row[:j] + row[j + 1:] for k, row in enumerate(mat) if k != i]
        term = pmul(e, pdet(minor, p), p)
        out = padd(out, term if (i + j) % 2 == 0 else pscale(term, p - 1, p), p)
    return out


# ---- the symbolic augmented Jacobian -----------------------------------------------------------

def entry_poly(M, i, j, p):
    """The (i, j) entry of the augmented Jacobian as an affine polynomial. M[i] is ("fix", j0) for
    a conditioned row or the (L, R, O) forms of an R1CS row."""
    if M[i][0] == "fix":
        return {(): 1} if M[i][1] == j else {}
    (lc, l), (rc, r), (oc, o) = M[i]
    e = {}
    if j in l:
        e = padd(e, pscale(padd({(): rc} if rc else {}, {(k,): c for k, c in r.items()}, p), l[j], p), p)
    if j in r:
        e = padd(e, pscale(padd({(): lc} if lc else {}, {(k,): c for k, c in l.items()}, p), r[j], p), p)
    if j in o:
        e = padd(e, {(): (-o[j]) % p}, p)
    return e


def entries(rows, fixed):
    return [("fix", j) for j in fixed] + list(rows)


def support(Mi):
    if Mi[0] == "fix":
        return {Mi[1]}
    return set(Mi[0][1]) | set(Mi[1][1]) | set(Mi[2][1])


def independent_rows(M, h, n, p):
    """Indices of rows of M that are linearly independent at h, fixed rows first (numeric
    elimination in row order). With full column rank there are n of them, and the submatrix P they
    form has det P(h) != 0, so det P is a nonzero polynomial and the locus argument applies to P:
    ker M(a) != 0 implies det P(a) = 0. For a square M this is every row."""
    if len(M) == n:
        return list(range(n))
    from analyze import affine
    pivots, keep = {}, []
    for i, Mi in enumerate(M):
        if Mi[0] == "fix":
            row = {Mi[1]: 1}
        else:
            (lc, l), (rc, r), (oc, o) = Mi
            la, ra = affine((lc, l), h, p), affine((rc, r), h, p)
            row = {}
            for form, fac in ((l, ra), (r, la)):
                for j, c in form.items():
                    row[j] = (row.get(j, 0) + fac * c) % p
            for j, c in o.items():
                row[j] = (row.get(j, 0) - c) % p
            row = {j: c for j, c in row.items() if c}
        while row:
            j = min(row)
            if j not in pivots:
                inv = pow(row[j], -1, p)
                pivots[j] = {k: c * inv % p for k, c in row.items()}
                keep.append(i)
                break
            fct = row[j]
            for k, c in pivots[j].items():
                v = (row.get(k, 0) - fct * c) % p
                if v:
                    row[k] = v
                else:
                    row.pop(k, None)
        if len(keep) == n:
            break
    return keep


def pivot_minor(M, h, n, p):
    """For a rank-deficient witness: rows independent at h and the pivot columns of the elimination
    at h. The r x r submatrix P on them is nonsingular at h, so det P is a nonzero polynomial; on the
    irreducible component of h, when its generic ranks are those at h, a point with det P != 0 has
    r_T = 0 (the maximal-minor form of the locus theorem). The remaining columns are free at h."""
    rows_sel = independent_rows(M, h, n, p) if len(M) != n else None
    from analyze import affine
    pivots, keep, cols = {}, [], []
    for i, Mi in enumerate(M):
        if Mi[0] == "fix":
            row = {Mi[1]: 1}
        else:
            (lc, l), (rc, r), (oc, o) = Mi
            la, ra = affine((lc, l), h, p), affine((rc, r), h, p)
            row = {}
            for form, fac in ((l, ra), (r, la)):
                for j, c in form.items():
                    row[j] = (row.get(j, 0) + fac * c) % p
            for j, c in o.items():
                row[j] = (row.get(j, 0) - c) % p
            row = {j: c for j, c in row.items() if c}
        while row:
            j = min(row)
            if j not in pivots:
                inv = pow(row[j], -1, p)
                pivots[j] = {k: c * inv % p for k, c in row.items()}
                keep.append(i)
                cols.append(j)
                break
            fct = row[j]
            for k, c in pivots[j].items():
                v = (row.get(k, 0) - fct * c) % p
                if v:
                    row[k] = v
                else:
                    row.pop(k, None)
    return keep, sorted(cols)


def dm_blocks(M, n, cols=None):
    """Perfect matching of the support pattern (a superset of the symbolic pattern, so the
    block-triangular form it gives is valid for the true matrix) and the strongly connected
    components of the column digraph. With cols, the matrix is restricted to those columns."""
    colset = set(range(n)) if cols is None else set(cols)
    G = nx.Graph()
    rnodes = [("r", i) for i in range(len(M))]
    G.add_nodes_from(rnodes, bipartite=0)
    G.add_nodes_from((("c", j) for j in sorted(colset)), bipartite=1)
    sup = [support(Mi) & colset for Mi in M]
    G.add_edges_from((("r", i), ("c", j)) for i, sj in enumerate(sup) for j in sj)
    match = nx.bipartite.hopcroft_karp_matching(G, top_nodes=rnodes)
    del G
    col_row = {j: match[("c", j)][1] for j in sorted(colset) if ("c", j) in match}
    if len(col_row) < len(colset):
        return None, None, None
    D = nx.DiGraph()
    D.add_nodes_from(sorted(colset))
    D.add_edges_from((j, k) for j, i in col_row.items() for k in sup[i] if k != j)
    return [sorted(c) for c in nx.strongly_connected_components(D)], col_row, D


# ---- cvc5 ----------------------------------------------------------------------------------------

def smt_poly(poly, p):
    terms = []
    for m, c in poly.items():
        fac = [f"(as ff{c} F)"] + [f"x{j}" for j in m]
        terms.append(fac[0] if len(fac) == 1 else f"(ff.mul {' '.join(fac)})")
    if not terms:
        return "(as ff0 F)"
    return terms[0] if len(terms) == 1 else f"(ff.add {' '.join(terms)})"


def solve(rows, n, p, extra, timeout_s):
    """cvc5: an assignment satisfying every row and every polynomial in extra (= 0)."""
    def form(const, coeff):
        return padd({(): const} if const else {}, {(k,): c for k, c in coeff.items()}, p)
    out = ["(set-logic QF_FF)", f"(define-sort F () (_ FiniteField {p}))"]
    used = {0} | {j for L, R, O in rows for j in list(L[1]) + list(R[1]) + list(O[1])} | \
        {j for poly in extra for m in poly for j in m}
    out += [f"(declare-const x{j} F)" for j in sorted(used)]
    out.append("(assert (= x0 (as ff1 F)))")
    for L, R, O in rows:
        lhs = pmul(form(*L), form(*R), p)
        out.append(f"(assert (= {smt_poly(lhs, p)} {smt_poly(form(*O), p)}))")
    for poly in extra:
        out.append(f"(assert (= {smt_poly(poly, p)} (as ff0 F)))")
    out += ["(check-sat)", "(get-model)"]
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as fh:
        fh.write("\n".join(out) + "\n")
    t0 = time.perf_counter()
    try:
        r = subprocess.run(["cvc5", "--produce-models", f"--tlimit={int(timeout_s * 1000)}", fh.name],
                           capture_output=True, text=True, timeout=timeout_s + 10)
        txt = r.stdout
    except subprocess.TimeoutExpired:
        txt = "timeout"
    Path(fh.name).unlink()
    secs = time.perf_counter() - t0
    status = txt.split("\n", 1)[0].strip() if txt else "error"
    if status != "sat":
        return status if status in ("unsat", "unknown") else ("timeout" if "timeout" in txt or not txt
                                                                 else status), None, secs
    a = [0] * n
    for j, v in re.findall(r"define-fun x(\d+) \(\) \(_ FiniteField \d+\) #f(\d+)m\d+", txt):
        a[int(j)] = int(v)
    return "sat", a, secs



# ---- local solving: the backward cone of a condition, then forward completion ---------------------

def cone_rows(cols, det, col_row, nfix, rows, fixedset):
    """R1CS rows that determine the condition's variables from the conditioned wires, plus the
    block's own (degenerate) rows. Unsat on these rows is unsat for the whole circuit."""
    want = [j for m in det for j in m] + [k for c in cols for k in row_vars(rows[col_row[c] - nfix])]
    picked, seen = {col_row[c] - nfix for c in cols}, set(cols)
    while want:
        j = want.pop()
        if j in seen or j in fixedset:
            continue
        seen.add(j)
        if j not in col_row:        # a column free at h (maximal-minor mode): left to the solver
            continue
        i = col_row[j] - nfix
        if i < 0:
            continue
        picked.add(i)
        want.extend(row_vars(rows[i]))
    return sorted(picked)


def cone_rows_depth(cols, det, col_row, nfix, rows, fixedset, depth):
    """The rows of cone_rows within `depth` matched-row hops of the condition and the block: the
    local row sets an F_p-root search tries before the whole cone (any row set is sound)."""
    picked = {col_row[c] - nfix for c in cols}
    frontier = {j for m in det for j in m} | {k for c in cols for k in row_vars(rows[col_row[c] - nfix])}
    seen = set(cols)
    for _ in range(depth):
        nxt = set()
        for j in frontier - seen:
            seen.add(j)
            if j in fixedset or j not in col_row or col_row[j] - nfix < 0:
                continue
            i = col_row[j] - nfix
            picked.add(i)
            nxt |= set(row_vars(rows[i]))
        frontier = nxt
    return sorted(picked)


def _set_one(P, one, p):
    """Substitute the constant-one wire (if any) by 1."""
    if one is None:
        return P
    out = {}
    for m, c in P.items():
        m2 = tuple(j for j in m if j != one)
        out[m2] = (out.get(m2, 0) + c) % p
    return {m: c for m, c in out.items() if c}


def fp_root_search(c, cr, rows, col_row, nfix, fixedset, p, time_limit, one=None):
    """F_p-root certificate for condition c: local row sets of growing depth, then the cone cr."""
    t_end = time.perf_counter() + time_limit
    tried = set()
    det = _set_one(c["det"], one, p)
    for rs in [cone_rows_depth(c["columns"], c["det"], col_row, nfix, rows, fixedset, d) for d in (1, 2, 3)] + [cr]:
        if tuple(rs) in tried or time.perf_counter() >= t_end:
            continue
        tried.add(tuple(rs))
        fc = fpr.find([det] + [_set_one(row_poly(rows[i], p), one, p) for i in rs], p,
                      time_limit=max(0.1, t_end - time.perf_counter()))
        if fc:
            return dict(fc, rows=list(rs))
    return None


def row_vars(row):
    return set(row[0][1]) | set(row[1][1]) | set(row[2][1])


def tonelli(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q, s_ = p - 1, 0
    while q % 2 == 0:
        q //= 2; s_ += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s_, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def forward_complete(known, blocks, D, col_row, nfix, rows, p, rng, h=None, prefer=None):
    """Fill the unknown wires block by block in dependency order (1x1 blocks: the defining row is
    at most quadratic in its wire; a vanishing row leaves the wire free, set at random). A
    conditioned wire the cone did not assign takes its value in the honest witness h."""
    C = nx.condensation(D, scc=[set(b) for b in blocks])
    order = list(reversed(list(nx.topological_sort(C))))
    for node in order:
        cols = sorted(C.nodes[node]["members"])
        if all(c in known for c in cols):
            continue
        if len(cols) > 1:
            ok = solve_linear_block(cols, known, col_row, nfix, rows, p, rng)
            if ok is not True:
                return None, ok
            continue
        j = cols[0]
        i = col_row[j] - nfix
        if i < 0:   # a conditioned wire outside the cone: the honest witness's value
            if h is None:
                return None, f"conditioned wire {j} unknown"
            known[j] = h[j]
            continue
        (lc, l), (rc, r), (oc, o) = rows[i]
        def lin(const, coeff):           # value + slope in x_j
            v = const + sum(c * known[k] for k, c in coeff.items() if k != j)
            return v % p, coeff.get(j, 0)
        lv, ls = lin(lc, l); rv, rs = lin(rc, r); ov, os_ = lin(oc, o)
        qa, qb, qc = ls * rs % p, (lv * rs + rv * ls - os_) % p, (lv * rv - ov) % p
        if qa == 0:
            if qb:
                known[j] = (-qc) * pow(qb, -1, p) % p
            elif qc == 0:
                known[j] = rng.randrange(p)
            else:
                return None, f"inconsistent row {i}"
        else:
            if prefer is not None and j in prefer and (qa * prefer[j] * prefer[j] + qb * prefer[j] + qc) % p == 0:
                known[j] = prefer[j]
                continue
            disc = (qb * qb - 4 * qa * qc) % p
            sq = tonelli(disc, p)
            if sq is None:
                return None, f"no root in row {i}"
            known[j] = (-qb + sq) * pow(2 * qa, -1, p) % p
    return known, "complete"


def solve_linear_block(cols, known, col_row, nfix, rows, p, rng):
    """Solve a block whose rows are linear in the block's wires once the rest is known (a product
    of two block wires is refused). Free directions of a singular block are set at random."""
    B = set(cols)
    idx = {c: t for t, c in enumerate(cols)}
    eqs = []
    for c in cols:
        i = col_row[c] - nfix
        if i < 0:
            return f"conditioned wire {c} in a block"
        forms = []
        for const, coeff in rows[i]:
            v = const + sum(cf * known[k] for k, cf in coeff.items() if k not in B)
            forms.append((v % p, {idx[k]: cf for k, cf in coeff.items() if k in B}))
        (lv, lb), (rv, rb), (ov, ob) = forms
        if lb and rb:
            return f"block of size {len(cols)} not linear in its wires"
        row = [0] * (len(cols) + 1)
        for t, cf in lb.items():
            row[t] = (row[t] + cf * rv) % p
        for t, cf in rb.items():
            row[t] = (row[t] + cf * lv) % p
        for t, cf in ob.items():
            row[t] = (row[t] - cf) % p
        row[-1] = (ov - lv * rv) % p          # sum row[t] x_t = rhs
        eqs.append(row)
    m = len(cols)
    piv_cols, r = [], 0
    for col in range(m):
        pr = next((k for k in range(r, len(eqs)) if eqs[k][col]), None)
        if pr is None:
            continue
        eqs[r], eqs[pr] = eqs[pr], eqs[r]
        inv = pow(eqs[r][col], -1, p)
        eqs[r] = [x * inv % p for x in eqs[r]]
        for k in range(len(eqs)):
            if k != r and eqs[k][col]:
                fct = eqs[k][col]
                eqs[k] = [(x - fct * y) % p for x, y in zip(eqs[k], eqs[r])]
        piv_cols.append(col); r += 1
    if any(not any(e[:-1]) and e[-1] for e in eqs):
        return "inconsistent block"
    vals = {col: rng.randrange(p) for col in range(m) if col not in piv_cols}
    for k, col in enumerate(piv_cols):
        vals[col] = (eqs[k][-1] - sum(eqs[k][c2] * vals[c2] for c2 in vals if c2 not in piv_cols)) % p
    for c in cols:
        known[c] = vals[idx[c]]
    return True

def other_roots(rows, blocks, D, col_row, nfix, h, check_pair, p, rng):
    """Discrete alternatives: every 1 x 1 block whose row is quadratic in its own wire has the honest
    value as one root; set the wire to the other root, keep every wire it does not feed at h,
    recompute the wires downstream of it (quadratic rows prefer their honest value), and re-check
    the pair. Returns the blocks that give a verified pair."""
    found = []
    for b in blocks:
        if len(b) != 1:
            continue
        j = b[0]
        i = col_row[j] - nfix
        if i < 0:
            continue
        (lc, l), (rc, r), (oc, o) = rows[i]
        ls, rs, os_ = l.get(j, 0), r.get(j, 0), o.get(j, 0)
        if not (ls and rs):
            continue
        lv = (lc + sum(c * h[k] for k, c in l.items() if k != j)) % p
        rv = (rc + sum(c * h[k] for k, c in r.items() if k != j)) % p
        ov = (oc + sum(c * h[k] for k, c in o.items() if k != j)) % p
        qa, qb = ls * rs % p, (lv * rs + rv * ls - os_) % p
        other = (-qb * pow(qa, -1, p) - h[j]) % p
        if other == h[j]:
            continue
        downstream = nx.ancestors(D, j)
        known = {k: h[k] for k in range(len(h)) if k != j and k not in downstream}
        known[j] = other
        full, why = forward_complete(known, blocks, D, col_row, nfix, rows, p, rng, h,
                                     prefer={k: h[k] for k in downstream})
        if full is None:
            continue
        x = [full[k] for k in range(len(h))]
        verdict = check_pair(h, x)
        if verdict == "verified":
            found.append({"wire": j, "other_root": str(other)})
    return found


# ---- counting certificate: the degenerate witness as a rational curve ----------------------------

def _ptrim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def _padd(a, b, p):
    n = max(len(a), len(b))
    return _ptrim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])


def _pmul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return _ptrim(out)


def _pscale(a, c, p):
    return _ptrim([x * c % p for x in a])


def _pdivmod(a, b, p):
    a = list(a)
    inv = pow(b[-1], -1, p)
    q = [0] * max(len(a) - len(b) + 1, 0)
    while len(a) >= len(b) and a:
        c = a[-1] * inv % p
        k = len(a) - len(b)
        q[k] = c
        for i, y in enumerate(b):
            a[i + k] = (a[i + k] - c * y) % p
        _ptrim(a)
    return _ptrim(q), a


def _pgcd(a, b, p):
    while b:
        a, b = b, _pdivmod(a, b, p)[1]
    return _pscale(a, pow(a[-1], -1, p), p) if a else a


class Rat:
    """A rational function num/den in one variable t over F_p, kept reduced (monic denominator)."""
    __slots__ = ("n", "d")

    def __init__(self, n, d, p, reduce=True):
        if reduce and n and len(d) > 1:
            g = _pgcd(n, d, p)
            if len(g) > 1:
                n, d = _pdivmod(n, g, p)[0], _pdivmod(d, g, p)[0]
        if not n:
            d = [1]
        c = pow(d[-1], -1, p)
        self.n, self.d = _pscale(n, c, p), _pscale(d, c, p)

    def deg(self):
        return max(len(self.n), len(self.d)) - 1


def rat_const(c, p):
    return Rat([c % p] if c % p else [], [1], p, reduce=False)


def rat_add(x, y, p):
    return Rat(_padd(_pmul(x.n, y.d, p), _pmul(y.n, x.d, p), p), _pmul(x.d, y.d, p), p)


def rat_mul(x, y, p):
    return Rat(_pmul(x.n, y.n, p), _pmul(x.d, y.d, p), p)


def rat_scale(x, c, p):
    return Rat(_pscale(x.n, c, p), x.d, p, reduce=False)


def rat_div(x, y, p):
    return Rat(_pmul(x.n, y.d, p), _pmul(x.d, y.n, p), p)


def rational_curve(rows, blocks, D, col_row, nfix, upstream, param, h, targets, p, max_deg=4096):
    """Complete the circuit forwards with the wire `param` equal to t, every other wire a rational
    function of t, starting from the constant values in `upstream` (the cone solution). A 1 x 1
    block whose row is linear in its wire gets x = -(L R - O)|_{x=0} / (dL R + L dR - dO) in F_p(t);
    a row that vanishes identically leaves its wire at a constant. Every row is then checked to vanish
    identically. If a target is a non-constant rational function of degree d, and Q is the number of
    t at which some denominator vanishes, the target takes at least ceil((p - Q) / d) values over F_p
    on witnesses with the same conditioned wires. Returns a record (certified or the obstruction)."""
    known = {j: rat_const(v, p) for j, v in upstream.items()}
    known[param] = Rat([0, 1], [1], p, reduce=False)
    C = nx.condensation(D, scc=[set(b) for b in blocks])
    order = list(reversed(list(nx.topological_sort(C))))
    dens = []
    def form(const, coeff, skip=None):
        acc = rat_const(const, p)
        for k, c in coeff.items():
            if k != skip:
                acc = rat_add(acc, rat_scale(known[k], c, p), p)
        return acc
    for node in order:
        cols = sorted(C.nodes[node]["members"])
        if all(c in known for c in cols):
            continue
        if len(cols) > 1:
            return {"certified": False, "reason": f"block of size {len(cols)}"}
        j = cols[0]
        i = col_row[j] - nfix
        if i < 0:
            known[j] = rat_const(h[j], p)
            continue
        (lc, l), (rc, r), (oc, o) = rows[i]
        ls, rs, os_ = l.get(j, 0), r.get(j, 0), o.get(j, 0)
        if ls and rs:
            return {"certified": False, "reason": f"row {i} quadratic in its wire"}
        L0, R0, O0 = form(lc, l, j), form(rc, r, j), form(oc, o, j)
        num = rat_add(rat_mul(L0, R0, p), rat_scale(O0, p - 1, p), p)          # (L R - O) at x = 0
        den = rat_add(rat_add(rat_scale(R0, ls, p), rat_scale(L0, rs, p), p), rat_const(-os_, p), p)
        if not den.n:
            if num.n:
                return {"certified": False, "reason": f"row {i} inconsistent on the curve"}
            known[j] = rat_const(h[j], p)
            continue
        x = rat_scale(rat_div(num, den, p), p - 1, p)
        if x.deg() > max_deg:
            return {"certified": False, "reason": f"degree above {max_deg}"}
        dens.append(den.n)
        known[j] = x
    for i, ((lc, l), (rc, r), (oc, o)) in enumerate(rows):
        res = rat_add(rat_mul(form(lc, l), form(rc, r), p), rat_scale(form(oc, o), p - 1, p), p)
        if res.n:
            return {"certified": False, "reason": f"row {i} does not vanish identically"}
    pole_bound = sum(len(d) - 1 for d in dens)    # every wire's denominator divides their product
    moving = [(t, known[t].deg()) for t in targets if known[t].deg() > 0]
    if not moving:
        return {"certified": False, "reason": "no target moves along the curve"}
    t0, d0 = min(moving, key=lambda x: x[1])
    return {"certified": True, "target": t0, "degree": d0, "pole_bound": pole_bound,
            "lower_bound": f"ceil((p - {pole_bound}) / {d0})", "moving_targets": len(moving)}


def curve_count_degprop(rows, blocks, D, col_row, nfix, upstream, param, h, targets, p, rng,
                        max_identity_evals=20000, tries=8):
    """The counting certificate of rational_curve without expanding the curve (degree propagation).

    Along the same forward completion (param = t, upstream wires constant, every other wire from its
    1 x 1 block row a_k w_k = b_k, a_k = dL R + L dR - dO and b_k = O - L R at w_k = 0), bound the
    degrees of numerator and denominator of every wire recursively: for a form F in earlier wires
    with degree bounds (nu_i, delta_i), m_i(F) is its degree in w_i and eta(F) the maximum over its
    monomials of sum alpha_i (nu_i - delta_i); then nu_k = sum M_i delta_i + eta(b_k), delta_k =
    sum M_i delta_i + eta(a_k), M_i = max(m_i(a_k), m_i(b_k)), and the cleared divisor of an active
    step has degree at most pi_k = sum m_i(a_k) delta_i + eta(a_k) (0 when a_k is constant).  A step
    whose b_k is the zero form gives w_k = 0.  A step is active when a_k(t0) != 0 at a valid point t0;
    a step with a_k = b_k = 0 at every sampled point is pinned at h and needs both to vanish
    identically, checked at (bound + 1) parameter values (else the certificate is refused).  Every row
    must be the matched row of a block; rows of constant blocks are checked at every sampled point.
    A target with two valid parameter values giving different values is non-constant (no error), and
    takes at least ceil((p - Q)/d) values on witnesses with the same conditioned wires, Q = sum pi_k
    over the active steps, d = max(nu, delta) of the target."""
    C = nx.condensation(D, scc=[set(b) for b in blocks])
    order = [sorted(C.nodes[x]["members"]) for x in reversed(list(nx.topological_sort(C)))]
    n = len(h)
    steps, const = [], set(upstream)
    for cols in order:
        if all(c in const or c == param for c in cols):
            continue
        if len(cols) > 1:
            return {"certified": False, "reason": f"block of size {len(cols)}"}
        j = cols[0]
        i = col_row[j] - nfix
        if i < 0:
            const.add(j)                          # a fixed wire: its value at h
            continue
        (lc, l), (rc, r), (oc, o) = rows[i]
        if l.get(j, 0) % p and r.get(j, 0) % p:
            return {"certified": False, "reason": f"row {i} quadratic in its wire"}
        steps.append((j, i))
    matched_rows = {col_row[c] - nfix for b in blocks for c in b if col_row[c] - nfix >= 0}
    if matched_rows != set(range(len(rows))):
        return {"certified": False, "reason": f"{len(rows) - len(matched_rows)} rows are not matched to a block"}

    # degree propagation (no evaluation needed)
    nu = {k: 0 for k in const}
    de = {k: 0 for k in const}
    nu[param], de[param] = 1, 0
    pis, bnds, bzero = {}, {}, set()

    def eta_aff(W, c):
        vals = ([0] if c % p else []) + [nu[k] - de[k] for k in W]
        return max(vals) if vals else None
    for j, i in steps:
        (lc, l), (rc, r), (oc, o) = rows[i]
        Lw = [k for k, a in l.items() if k != j and a % p]
        Rw = [k for k, a in r.items() if k != j and a % p]
        Ow = [k for k, a in o.items() if k != j and a % p]
        eL, eR, eO = eta_aff(Lw, lc), eta_aff(Rw, rc), eta_aff(Ow, oc)
        mb, eb = {}, None                         # b_k = O0 - L0 R0
        if eL is not None and eR is not None:
            for k in Lw:
                mb[k] = mb.get(k, 0) + 1
            for k in Rw:
                mb[k] = mb.get(k, 0) + 1
            eb = eL + eR
        if eO is not None:
            for k in Ow:
                mb[k] = max(mb.get(k, 0), 1)
            eb = eO if eb is None else max(eb, eO)
        lj, rj, oj = l.get(j, 0) % p, r.get(j, 0) % p, o.get(j, 0) % p
        ma, ea = {}, None                         # a_k = l_j R0 + r_j L0 - o_j
        for coef, W, e, c in ((lj, Rw, eR, rc), (rj, Lw, eL, lc)):
            if coef and e is not None:
                for k in W:
                    ma[k] = 1
                ea = e if ea is None else max(ea, e)
        if oj:
            ea = 0 if ea is None else max(ea, 0)
        if eb is None:                             # b_k is the zero form: w_k = 0 satisfies the row
            nu[j], de[j], pis[j] = 0, 0, 0
            bzero.add(j)
            continue
        if ea is None:
            ea = 0
        M = {k: max(ma.get(k, 0), mb.get(k, 0)) for k in set(ma) | set(mb)}
        base = sum(M[k] * de[k] for k in M)
        nu[j], de[j] = base + eb, base + ea
        pis[j] = 0 if not ma else sum(ma[k] * de[k] for k in ma) + ea
        bnds[j] = max(sum(mb.get(k, 0) * de[k] for k in mb) + eb, sum(ma.get(k, 0) * de[k] for k in ma) + ea)

    def evaluate(t):
        x = dict(upstream)
        for k in const:
            x.setdefault(k, h[k])
        x[param] = t % p
        pinned = []
        for j, i in steps:
            if j in bzero:
                x[j] = 0
                continue
            (lc, l), (rc, r), (oc, o) = rows[i]
            f = lambda c, co: (c + sum(a * x[k] for k, a in co.items() if k != j)) % p
            L0, R0, O0 = f(lc, l), f(rc, r), f(oc, o)
            den = (l.get(j, 0) * R0 + r.get(j, 0) * L0 - o.get(j, 0)) % p
            num = (L0 * R0 - O0) % p
            if den:
                x[j] = (-num) * pow(den, -1, p) % p
            elif num:
                return None, None
            else:
                x[j] = h[j]
                pinned.append(j)
        return x, pinned

    def holds(x):
        val = lambda c, co: (c + sum(a * x[k] for k, a in co.items())) % p
        return all((val(*L) * val(*R) - val(*O)) % p == 0 for L, R, O in rows)
    pts, pin_all = [], None
    for _ in range(tries * 4):
        t = rng.randrange(p)
        x, pin = evaluate(t)
        if x is None:
            continue
        if not holds(x):
            return {"certified": False, "reason": "an evaluated point violates a row"}
        pts.append((t, x))
        pin_all = set(pin) if pin_all is None else pin_all & set(pin)
        if len(pts) >= tries:
            break
    if len(pts) < 2:
        return {"certified": False, "reason": "no two valid parameter values"}
    pinned = sorted(pin_all or [])
    for j in pinned:                              # a_k, b_k (cleared) of degree <= bnd vanish at bnd + 1 points
        need = bnds.get(j, 0) + 1
        if need > max_identity_evals:
            return {"certified": False, "reason": f"pinned step {j}: identity check needs {need} evaluations"}
        seen, tested = set(), 0
        while tested < need:
            t = rng.randrange(p)
            if t in seen:
                continue
            seen.add(t)
            x, pin = evaluate(t)
            if x is None:
                continue
            if j not in pin:
                return {"certified": False, "reason": f"step {j} is not pinned identically"}
            tested += 1
    active = [j for j, _ in steps if j not in pinned and j not in bzero]
    Q = sum(pis.get(j, 0) for j in active)
    moving = [(tg, max(nu.get(tg, 0), de.get(tg, 0))) for tg in targets
              if tg not in const and len({x[tg] for _, x in pts}) > 1]
    if not moving:
        return {"certified": False, "reason": "no target shown to move along the curve"}
    t0, d0 = min(moving, key=lambda z: z[1])
    if d0 < 1 or Q >= p or d0 >= p:
        return {"certified": False, "reason": f"degree bound 2^{d0.bit_length()}, pole bound 2^{Q.bit_length()}"}
    lb = -(-(p - Q) // d0)
    return {"certified": True, "method": "degree propagation", "target": t0, "degree_bound": str(d0),
            "degree_bound_bits": d0.bit_length(), "pole_bound": str(Q), "pole_bound_bits": Q.bit_length(),
            "pinned_steps": len(pinned), "steps": len(steps), "lower_bound": str(lb),
            "lower_bound_bits": lb.bit_length(), "moving_targets": len(moving)}


# ---- uniqueness certificates ------------------------------------------------------------------

def _pxgcd(a, b, p):
    """Extended Euclid on univariate coefficient lists: (g, s, t) with s*a + t*b = g, g monic."""
    r0, r1, s0, s1, t0, t1 = list(a), list(b), [1], [], [], [1]
    while r1:
        q, r = _pdivmod(r0, r1, p)
        r0, r1 = r1, r
        s0, s1 = s1, _padd(s0, _pscale(_pmul(q, s1, p), p - 1, p), p)
        t0, t1 = t1, _padd(t0, _pscale(_pmul(q, t1, p), p - 1, p), p)
    c = pow(r0[-1], -1, p)
    return _pscale(r0, c, p), _pscale(s0, c, p), _pscale(t0, c, p)


def _univariate(poly, var, one, p):
    """A dict polynomial in `var` (and the constant-one wire) as a coefficient list, else None."""
    out = []
    for m, c in poly.items():
        k = 0
        for j in m:
            if j == var:
                k += 1
            elif j != one:
                return None
        while len(out) <= k:
            out.append(0)
        out[k] = (out[k] + c) % p
    return _ptrim(out)


def row_poly(row, p):
    (lc, l), (rc, r), (oc, o) = row
    L = padd({(): lc} if lc else {}, {(k,): c for k, c in l.items()}, p)
    R = padd({(): rc} if rc else {}, {(k,): c for k, c in r.items()}, p)
    O = padd({(): oc} if oc else {}, {(k,): c for k, c in o.items()}, p)
    return padd(pmul(L, R, p), pscale(O, p - 1, p), p)


def make_certificate(name, rows, fixed, n, p, steps, M, col_row, conds, one, embed_rows=True, source=None,
                     fp_certs=False, fp_time=20.0):
    """A replayable uniqueness certificate: the derivation steps of global_uniqueness and, for every
    block whose determinant is not constant, a refutation of its degeneracy condition: an
    extended-Euclid identity A f + B det = 1 when the block is one wire w, its matched row f and its
    determinant are univariate in w (an identity over the algebraic closure), else the cvc5 verdict."""
    detmap = {tuple(c["columns"]): c for c in conds if "det" in c}
    refs = []
    for st in steps:
        if st["kind"] != "block":
            continue
        c = detmap.get(tuple(st["columns"]))
        if c is None:
            continue
        rec = {"columns": st["columns"], "type": "cvc5-unsat"}
        if len(st["columns"]) == 1:
            w = st["columns"][0]
            fpol = _univariate(row_poly(rows[st["rows"][0]], p), w, one, p)
            dpol = _univariate(c["det"], w, one, p)
            if fpol and dpol and len(fpol) > 1:
                g, A, B = _pxgcd(fpol, dpol, p)
                if g == [1]:
                    rec = {"columns": st["columns"], "type": "euclid", "variable": w,
                           "A": [str(x) for x in A], "B": [str(x) for x in B]}
        if rec["type"] == "cvc5-unsat" and (c.get("fp_root") or fp_certs):
            fc = c.get("fp_root")
            if fc is None:
                cr = c.get("cone") or cone_rows(c["columns"], c["det"], col_row, len(fixed), rows,
                                                set(fixed))
                fc = fp_root_search(c, cr, rows, col_row, len(fixed), set(fixed), p, fp_time, one)
            if fc:      # F_p-root identity: g in (det, cone rows), g without roots over F_p
                rec = {"columns": st["columns"], "type": "fp-root", "rows": fc["rows"],
                       **fpr.serialize({k: v for k, v in fc.items() if k != "rows"})}
        refs.append(rec)
    def ser(row):
        return [[str(fm[0]), {str(k): str(v) for k, v in fm[1].items()}] for fm in row]
    cert = {"certificate": "global uniqueness (Proposition globalunique)", "relation": name,
            "prime": str(p), "wires": n, "fixed": sorted(fixed), "one": one, "steps": steps,
            "refutations": refs}
    if embed_rows:
        cert["rows"] = [ser(r) for r in rows]
    if source:
        cert["source"] = source
    return cert


# ---- one circuit ---------------------------------------------------------------------------------

def honest_witness(circ, node, rng):
    p, n = circ.p, circ.n
    for strategy in ("random", "small", "bits"):
        for _ in range(4):
            a = [0] * n
            for w in circ.inputs:
                a[w] = (rng.randrange(p) if strategy == "random" else
                        rng.randrange(1, 1000) if strategy == "small" else rng.randrange(2))
            h = circ.honest(a, node)
            if h is not None and circ.satisfies(h):
                return h, strategy
    return None, None


def run(src, args, rng):  # noqa: C901
    from candidate_first_study import certify, theorem_e
    from tool_comparison import Circuit
    rec = {"circuit": src.stem}
    with tempfile.TemporaryDirectory() as td:
        circ = Circuit(src, args.circom, td)
        if not circ.ok:
            return dict(rec, status="compile-failed")
        p, n, rows = circ.p, circ.n, circ.rows
        fixed = [0] + circ.inputs
        rec.update(rows=len(rows), wires=n, fixed=len(fixed), square=len(rows) + len(fixed) == n)
        if args.max_rows and len(rows) > args.max_rows:
            return dict(rec, status="too-large")
        # with --budget, one budget per circuit from the compiled relation on (as for Picus): the
        # honest witness, the decomposition and every solver call count; first_pair_seconds and
        # proof_seconds record when a verdict was reached
        t_start = time.perf_counter()
        deadline = t_start + args.budget if args.budget else float("inf")
        left = lambda: deadline - time.perf_counter()
        since = lambda: round(time.perf_counter() - t_start, 3)
        h, strategy = honest_witness(circ, args.node, rng)
        if h is None:
            return dict(rec, status="no-honest-witness")
        nullity, _, rt = diagnose(p, rows, h, fixed, circ.outputs)
        rec.update(honest_strategy=strategy, honest_nullity=nullity, honest_rT=rt)
        if nullity and not args.minor:
            return dict(rec, status="rank-deficient-at-honest-witness")
        t0 = time.perf_counter()
        M = entries(rows, fixed)
        free_cols = []
        if nullity:      # maximal-minor mode (component-conditional)
            sel, cols = pivot_minor(M, h, n, p)
            free_cols = sorted(set(range(n)) - set(cols) - {0})
            rec["minor"] = {"rank": len(cols), "free_columns": len(free_cols)}
            blocks, col_sel, D = dm_blocks([M[i] for i in sel], n, cols)
        else:
            sel = independent_rows(M, h, n, p)
            blocks, col_sel, D = dm_blocks([M[i] for i in sel], n)
        col_row = {j: sel[i] for j, i in col_sel.items()} if col_sel else None
        rec["rows_used"] = len(sel)
        if blocks is None:
            return dict(rec, status="no-perfect-matching")
        rec["block_sizes"] = sorted((len(b) for b in blocks), reverse=True)[:8]
        conds = []
        for b in blocks:
            if len(b) > args.max_block:
                conds.append({"columns": b, "size": len(b), "status": "block-too-large"})
                continue
            sub = [[entry_poly(M, col_row[c], k, p) for k in b] for c in b]
            det = pdet(sub, p)
            if all(m == () for m in det):           # a nonzero constant: never singular
                continue
            assert peval(det, h, p), "block determinant must be nonzero at the honest witness"
            conds.append({"columns": b, "size": len(b), "det": det})
        rec["locus_seconds"] = round(time.perf_counter() - t0, 3)
        rec["nonconstant_blocks"] = len(conds)
        out = []
        for c in conds:
            if "det" not in c:
                out.append({k: v for k, v in c.items()})
                continue
            names = {j: nm for nm, j in circ.wire.items()}
            entry = {"size": c["size"], "columns": [names.get(j, f"w{j}") for j in c["columns"]],
                     "det_degree": max(len(m) for m in c["det"]), "det_terms": len(c["det"]),
                     "det_variables": sorted({names.get(j, f"w{j}") for m in c["det"] for j in m})}
            cr = cone_rows(c["columns"], c["det"], col_row, len(fixed), rows, set(fixed))
            entry["cone_rows"] = len(cr)
            if left() <= 0:
                entry["solver"] = "budget"
                rec["budget_exhausted"] = True
                out.append(entry)
                continue
            status, part, secs = solve([rows[i] for i in cr], n, p, [c["det"]], min(args.timeout, left()))
            entry.update(solver=status, solver_seconds=round(secs, 3))
            c["cone"] = list(cr)
            if status != "unsat" and part is None and getattr(args, "fp_certs", False) and left() > 0:
                t1 = time.perf_counter()
                fc = fp_root_search(c, cr, rows, col_row, len(fixed), set(fixed), p,
                                    min(args.fp_time, left()))
                entry["fp_root_seconds"] = round(time.perf_counter() - t1, 3)
                if fc:                            # infeasible over F_p, with a checkable identity
                    c["fp_root"] = fc
                    status = "unsat"
                    entry.update(solver="unsat", fp_root=fc["form"])
            a = None
            if part is not None:
                used = {0} | {j for i in cr for j in row_vars(rows[i])} | {j for m in c["det"] for j in m}
                # the block's own wires are left to the completion: at the degenerate point their
                # rows vanish, so two completions with independent random choices give a pair
                upstream = {j: part[j] for j in used if j not in c["columns"]}
                for j in free_cols:
                    upstream.setdefault(j, h[j])
                pair = []
                for _ in range(2):
                    full, why = forward_complete(dict(upstream), blocks, D, col_row, len(fixed), rows,
                                                 p, rng, h)
                    entry["completion"] = why
                    if full is None:
                        break
                    x = [full[j] for j in range(n)]
                    if not circ.satisfies(x):
                        entry["completion"] = "completed assignment violates a row"
                        break
                    pair.append(x)
                if len(pair) == 2:
                    a = pair[0]
                    entry["pair_check"] = circ.check_pair(pair[0], pair[1])
                    if entry["pair_check"] == "verified":
                        rec.setdefault("first_pair_seconds", since())
                    if entry["pair_check"] == "verified" and len(c["columns"]) == 1:
                        entry["curve_certificate"] = rational_curve(
                            rows, blocks, D, col_row, len(fixed), upstream, c["columns"][0], h,
                            circ.outputs, p)
                        if getattr(args, "degprop", False):
                            entry["curve_certificate_degprop"] = curve_count_degprop(
                                rows, blocks, D, col_row, len(fixed), upstream, c["columns"][0], h,
                                circ.outputs, p, rng)
                    entry["outputs_differing"] = sum(pair[0][o] != pair[1][o] for o in circ.outputs)
                    entry["pair_inputs"] = {circ.input_names[w]: str(pair[0][w]) for w in circ.inputs}
            if a is not None:
                assert circ.satisfies(a) and peval(c["det"], a, p) == 0
                nl, mv, rt = diagnose(p, rows, a, fixed, circ.outputs)
                entry.update(nullity=nl, moving_outputs=mv, rT=rt)
                if rt:
                    line, complete = certify(rows, a, fixed, circ.outputs, p, nl)
                    entry.update(line_certified=line, line_search_complete=complete)
                    if not line:
                        entry["theorem_e"] = theorem_e(rows, a, fixed, circ.outputs, p)
                    entry["certified"] = bool(line or entry.get("theorem_e"))
                    hh = circ.honest(a, args.node)
                    entry["honest_generator_accepts_inputs"] = hh is not None
            out.append(entry)
        rec["conditions"] = out
        rec["status"] = "analysed"
        if free_cols:
            rec["global_uniqueness"] = {"proved": False, "reason": "rank-deficient witness (maximal-minor mode)"}
            return rec
        disc = (other_roots(rows, blocks, D, col_row, len(fixed), h, circ.check_pair, p, rng)
                if left() > 0 else [])
        if disc:                                    # other_roots keeps verified pairs only
            rec.setdefault("first_pair_seconds", since())
        names = {j: nm for nm, j in circ.wire.items()}
        rec["discrete_pairs"] = [dict(d, wire=names.get(d["wire"], d["wire"])) for d in disc]
        ok, why = global_uniqueness(M, sel, rows, len(fixed), set(fixed), blocks, col_row, D,
                                    [dict(columns=c["columns"], solver=o.get("solver") or c.get("status"))
                                     for c, o in zip(conds, out)], p)
        rec["global_uniqueness"] = {"proved": ok, "reason": why}
        if ok:
            rec["proof_seconds"] = since()
        if ok and args.cert_dir:
            cert = make_certificate(src.stem, rows, fixed, n, p, LAST_STEPS, M, col_row,
                                    [c for c in conds if "det" in c], None,
                                    fp_certs=getattr(args, "fp_certs", False), fp_time=args.fp_time)
            Path(args.cert_dir, f"{src.stem}.cert.json").write_text(json.dumps(cert) + "\n")
            rec["certificate"] = {"refutations": len(cert["refutations"]),
                                  "cvc5": sum(r["type"] == "cvc5-unsat" for r in cert["refutations"]),
                                  "fp_root": sum(r["type"] == "fp-root" for r in cert["refutations"])}
    return rec


LAST_STEPS = []


def _fold_one(form, one):
    """Move the constant-one wire (gnark exports keep it as a conditioned variable) into the constant."""
    const, coeff = form
    if one is None or one not in coeff:
        return form
    c = dict(coeff)
    return (const + c.pop(one), c)


def global_uniqueness(M, sel, rows, nfix, fixed, blocks, col_row, D, cond_status, p, one=None):
    """Sufficient check that every satisfying assignment is determined by the conditioned wires
    (Proposition globalunique): grow a determined set W from the conditioned wires to a fixpoint.

    (a) A block joins W when its matched rows involve only wires of W and of the block, are linear
        in the block's wires (no product of two of them), and its determinant cannot vanish on the
        variety (a nonzero constant, or its degeneracy condition proved unsat).
    (b) A group of bit wires (1 x 1 blocks whose row is b(b - 1) = 0) joins W through a row of the
        circuit that is linear, involves those bits with coefficients u * 2^k (one unit u, distinct
        k, sum of 2^(k - k_min) below p) and otherwise only wires of W.
    No wire is assumed before it is derived, so the argument has no circularity. Returns
    (True, reason) or (False, the obstruction)."""
    status = {tuple(c["columns"]): c for c in cond_status}
    W = set(fixed)
    bit_wires = set()
    info = []
    for b in blocks:
        cols = sorted(b)
        if all(c in fixed for c in cols):
            continue
        rws = [col_row[c] for c in cols]
        own = set(cols)
        sup = set()
        lin = True
        for i in rws:
            Mi = M[i]
            if Mi[0] == "fix":
                sup |= {Mi[1]}
                continue
            (lc, l), (rc, r), (oc, o) = Mi
            sup |= set(l) | set(r) | set(o)
            if set(l) & own and set(r) & own:
                lin = False
        st = status.get(tuple(cols))
        det_ok = st is None or st.get("solver") == "unsat"     # absent: constant determinant
        is_bit = False
        if len(cols) == 1 and M[rws[0]][0] != "fix":
            (lc, l), (rc, r), (oc, o) = (_fold_one(fm, one) for fm in M[rws[0]])
            j = cols[0]
            if not o and not oc and set(l) == {j} and set(r) == {j}:
                roots = sorted((-lc * pow(l[j], -1, p)) % p for _ in [0]) + \
                        sorted((-rc * pow(r[j], -1, p)) % p for _ in [0])
                is_bit = sorted(roots) == [0, 1]
        if is_bit:
            bit_wires.add(cols[0])
        info.append((own, sup - own, lin and det_ok, is_bit))
    # linear recomposition rows over bits: (bits, coefficients u*2^k), others
    recomp = []
    for ri, row in enumerate(rows):
        (lc, l), (rc, r), (oc, o) = (_fold_one(fm, one) for fm in row)
        if l and r:
            continue
        side, fac = (l, rc) if l else (r, lc)
        lin_form = {}
        for jj, c in side.items():
            lin_form[jj] = (lin_form.get(jj, 0) + c * fac) % p
        for jj, c in o.items():
            lin_form[jj] = (lin_form.get(jj, 0) - c) % p
        bs = [jj for jj, c in lin_form.items() if c and jj in bit_wires]
        if not bs:
            continue
        others = {jj for jj, c in lin_form.items() if c and jj not in bit_wires}
        # coefficients relative to the smallest one must be distinct powers of two
        best = None
        for base in bs:
            u = lin_form[base]
            ks = []
            for jj in bs:
                q = lin_form[jj] * pow(u, -1, p) % p
                k = q.bit_length() - 1
                if q != 1 << k:
                    ks = None
                    break
                ks.append(k)
            if ks is not None and len(set(ks)) == len(ks) and sum(1 << k for k in ks) < p:
                best = ks
                break
        if best is not None:
            recomp.append((set(bs), others, ri))
    steps = []
    progress = True
    while progress:
        progress = False
        for own, need, ok, is_bit in info:
            if own <= W or is_bit or not ok:
                continue
            if need <= W:
                W |= own
                steps.append({"kind": "block", "columns": sorted(own),
                              "rows": [col_row[c] - nfix for c in sorted(own)]})
                progress = True
        for bs, others, ri in recomp:
            if not bs <= W and others <= W:
                steps.append({"kind": "bits", "bits": sorted(bs - W), "recomposition_row": ri,
                              "bit_rows": [col_row[c] - nfix for c in sorted(bs - W)]})
                W |= bs
                progress = True
    global LAST_STEPS
    LAST_STEPS = steps
    n_all = set().union(*[own for own, _, _, _ in info]) | set(fixed)
    if n_all <= W:
        nb = len(bit_wires)
        return True, ("every block linear in its wires with a determinant that cannot vanish"
                      + (f"; {nb} bits recomposed injectively" if nb else ""))
    missing = n_all - W
    for own, need, ok, is_bit in info:
        if own & missing:
            why = ("bit without an injective recomposition from determined wires" if is_bit else
                   "not linear in its wires or determinant may vanish" if not ok else
                   "depends on undetermined wires")
            return False, f"{len(missing)} wires undetermined; first block {sorted(own)[:4]}: {why}"
    return False, f"{len(missing)} wires undetermined"


def run_export(path, args, rng):
    """The same analysis on an exported relation (gnark exports of analyze.py's format): the
    export's witness is the honest witness, its fixed wires are conditioned, its targets are the
    outputs; a pair counts when both satisfy every row, agree on the fixed wires, and differ on a
    target."""
    from analyze import load
    obj, p, rows, h, fixed_map, targets, digest = load(path)
    fixed = sorted(fixed_map)
    n = len(h)
    names = obj["names"]
    sat = lambda x: not any(row_value(r, x, p) for r in rows)
    assert sat(h)
    rec = {"export": obj["name"], "sha256": digest, "rows": len(rows), "wires": n, "fixed": len(fixed),
           "square": len(rows) + len(fixed) == n}
    t0 = time.perf_counter()
    nullity, _, rt = diagnose(p, rows, h, fixed, targets)
    rec.update(honest_nullity=nullity, honest_rT=rt, rank_seconds=round(time.perf_counter() - t0, 3))
    free_cols = []
    t0 = time.perf_counter()
    M = entries(rows, fixed)
    if nullity and not args.minor:
        return dict(rec, status="rank-deficient-at-honest-witness")
    if nullity:
        sel, cols = pivot_minor(M, h, n, p)
        free_cols = sorted(set(range(n)) - set(cols))
        rec["minor"] = {"rank": len(cols), "free_columns": len(free_cols)}
        blocks, col_sel, D = dm_blocks([M[i] for i in sel], n, cols)
    else:
        sel = independent_rows(M, h, n, p)
        blocks, col_sel, D = dm_blocks([M[i] for i in sel], n)
    col_row = {j: sel[i] for j, i in col_sel.items()} if col_sel else None
    rec["dm_seconds"] = round(time.perf_counter() - t0, 3)
    if blocks is None:
        return dict(rec, status="no-perfect-matching")
    from collections import Counter
    rec["block_size_histogram"] = dict(sorted(Counter(len(b) for b in blocks).items()))
    conds = []
    t0 = time.perf_counter()
    only = None
    if args.blocks_file:
        want = json.load(open(args.blocks_file))
        if args.block_index is not None:
            want = [want[args.block_index]]
        only = {tuple(sorted(w)) for w in want}
    for b in blocks:
        if only is not None and tuple(b) not in only:
            continue
        if len(b) > args.max_block:
            conds.append({"columns": b, "columns_idx": b, "size": len(b), "status": "block-too-large"})
            continue
        det = pdet([[entry_poly(M, col_row[c], k, p) for k in b] for c in b], p)
        if all(m == () for m in det):
            continue
        assert peval(det, h, p), "block determinant must be nonzero at the honest witness"
        conds.append({"columns": b, "columns_idx": b, "size": len(b), "det": det})
    rec["det_seconds"] = round(time.perf_counter() - t0, 3)
    rec["nonconstant_blocks"] = len(conds)
    fixedset = set(fixed)
    out = []
    for c in conds:
        if "det" not in c:
            out.append({"size": c["size"], "status": c["status"]})
            continue
        dv = sorted({j for m in c["det"] for j in m})
        entry = {"size": c["size"], "columns": [names[j] for j in c["columns"]],
                 "det_degree": max(len(m) for m in c["det"]), "det_terms": len(c["det"]),
                 "det_variables": [names[j] for j in dv],
                 "det_only_conditioned": all(j in fixedset for j in dv)}
        cr = cone_rows(c["columns"], c["det"], col_row, len(fixed), rows, fixedset)
        entry["cone_rows"] = len(cr)
        if len(cr) > args.cone_cap:
            entry["solver"] = "cone-too-large"
            out.append(entry)
            continue
        status, part, secs = solve([rows[i] for i in cr], n, p, [c["det"]], args.timeout)
        entry.update(solver=status, solver_seconds=round(secs, 3))
        if part is not None:
            used = {0} | {j for i in cr for j in row_vars(rows[i])} | set(dv)
            entry["solved_inputs"] = {names[j]: str(part[j]) for j in fixed if j and j in used}
            upstream = {j: part[j] for j in used if j not in c["columns"]}
            for j in free_cols:            # columns free at h: the solver's value, else the honest one
                upstream.setdefault(j, h[j])
            pair = []
            for _ in range(2):
                full, why = forward_complete(dict(upstream), blocks, D, col_row, len(fixed), rows, p, rng, h)
                entry["completion"] = why
                if full is None:
                    break
                x = [full[j] for j in range(n)]
                if not sat(x):
                    entry["completion"] = "completed assignment violates a row"
                    break
                pair.append(x)
            if len(pair) == 2:
                x, y = pair
                agree = all(x[j] == y[j] for j in fixed)
                differ = [names[t] for t in targets if x[t] != y[t]]
                entry["pair_check"] = ("verified" if agree and differ else
                                       "pair-disagrees-on-inputs" if not agree else "pair-equal-on-outputs")
                entry["targets_differing"] = len(differ)
                entry["pair_inputs"] = {names[j]: str(x[j]) for j in fixed if j}
                entry["pair_targets"] = {names[t]: [str(x[t]), str(y[t])] for t in targets if x[t] != y[t]}
                nl, mv, rT = diagnose(p, rows, x, fixed, targets)
                entry.update(nullity=nl, rT=rT)
        out.append(entry)
    rec["conditions"] = out
    rec["status"] = "analysed"
    if free_cols:   # the uniqueness check needs a nonsingular square P
        rec["global_uniqueness"] = {"proved": False, "reason": "rank-deficient witness (maximal-minor mode)"}
        return rec
    one = 0 if (0 in fixed_map and h[0] == 1) else None
    ok, why = global_uniqueness(M, sel, rows, len(fixed), set(fixed), blocks, col_row, D,
                                [dict(columns=c["columns_idx"], solver=o.get("solver") or c.get("status"))
                                 for c, o in zip(conds, out)], p, one)
    rec["global_uniqueness"] = {"proved": ok, "reason": why}
    if ok and args.cert_dir:
        import hashlib
        cert = make_certificate(obj["name"], rows, fixed, n, p, LAST_STEPS, M, col_row,
                                [c for c in conds if "det" in c], one, embed_rows=False,
                                source={"export": str(path), "sha256": digest})
        Path(args.cert_dir, f"{obj['name']}.cert.json").write_text(json.dumps(cert) + "\n")
        rec["certificate"] = {"refutations": len(cert["refutations"]),
                              "cvc5": sum(r["type"] == "cvc5-unsat" for r in cert["refutations"])}
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--circom", default="")
    ap.add_argument("--bench", default="")
    ap.add_argument("--node", default="node")
    ap.add_argument("--sets", default="circomlib-cff5ab6,motivating")
    ap.add_argument("--only", default="")
    ap.add_argument("--corpus", action="store_true",
                    help="only the detection-study population (analysed in results/candidate-first.json)")
    ap.add_argument("--skip", default="", help="comma-separated circuits to leave out")
    ap.add_argument("--max-block", type=int, default=8)
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--degprop", action="store_true",
                    help="also run the degree-propagated counting certificate (no curve expansion) on every verified 1 x 1 pair")
    ap.add_argument("--fp-certs", action="store_true",
                    help="F_p-root certificates (fp_root_cert.py) for conditions cvc5 does not settle and in "
                         "place of cvc5 verdicts in certificates: g in (det, cone rows) with no root over F_p")
    ap.add_argument("--fp-time", type=float, default=20.0, help="seconds per F_p-root search")
    ap.add_argument("--budget", type=float, default=0.0,
                    help="seconds per circuit, honest witness and solver calls included (0: none)")
    ap.add_argument("--seed", type=int, default=20261212)
    ap.add_argument("--out", default="")
    ap.add_argument("--export", default="", help="analyse one exported relation instead of the corpus")
    ap.add_argument("--cone-cap", type=int, default=400)
    ap.add_argument("--minor", action="store_true",
                    help="rank-deficient witness: use an r x r minor nonsingular at h (component-conditional)")
    ap.add_argument("--max-rows", type=int, default=0, help="skip circuits with more constraints")
    ap.add_argument("--cert-dir", default="", help="write a uniqueness certificate for every proof")
    ap.add_argument("--blocks-file", default="", help="JSON list of column sets: analyse only these blocks")
    ap.add_argument("--block-index", type=int, default=None, help="with --blocks-file: only this entry")
    args = ap.parse_args()
    rng = random.Random(args.seed)
    if args.export:
        t0 = time.perf_counter()
        rec = run_export(args.export, args, rng)
        rec["seconds"] = round(time.perf_counter() - t0, 3)
        print(json.dumps({k: v for k, v in rec.items() if k != "conditions"}), flush=True)
        for c in rec.get("conditions", []):
            print("   ", json.dumps(c)[:500], flush=True)
        if args.out:
            Path(args.out).write_text(json.dumps(rec, indent=1) + "\n")
        return
    only = set(filter(None, args.only.split(",")))
    if args.corpus:
        cf = json.load(open(Path(__file__).resolve().parent / "results/candidate-first.json"))
        only |= {r["circuit"] for r in cf if r.get("status") == "analysed"}
    skip = set(filter(None, args.skip.split(",")))
    results = []
    for setname in args.sets.split(","):
        for src in sorted((Path(args.bench) / setname).glob("*.circom")):
            if (only and src.stem not in only) or src.stem in skip:
                continue
            t0 = time.perf_counter()
            try:
                rec = dict(run(src, args, rng), set=setname)
            except Exception as exc:  # recorded, not fatal: the population is reported whole
                rec = {"circuit": src.stem, "set": setname, "status": f"error: {type(exc).__name__}: {exc}"[:300]}
            rec["seconds"] = round(time.perf_counter() - t0, 3)
            results.append(rec)
            short = {k: rec.get(k) for k in ("circuit", "status", "rows", "square", "honest_nullity",
                                             "nonconstant_blocks", "block_sizes", "seconds")}
            print(json.dumps(short), flush=True)
            for c in rec.get("conditions", []):
                print("   ", json.dumps({k: c.get(k) for k in ("size", "det_variables", "det_degree",
                                                            "cone_rows", "solver", "solver_seconds", "completion", "nullity",
                                                            "rT", "certified")})[:400], flush=True)
    if args.out:
        Path(args.out).write_text(json.dumps(results, indent=1) + "\n")


if __name__ == "__main__":
    # networkx's Hopcroft-Karp search is recursive: give it a deep stack on a worker thread
    import threading
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1 << 29)
    t = threading.Thread(target=main)
    t.start()
    t.join()
