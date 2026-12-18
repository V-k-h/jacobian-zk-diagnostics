#!/usr/bin/env python3
"""Group-law steps for fixed-base Montgomery scalar multiplication (circomlib EscalarMulFix).

A label on a pair of wires (x, y) states: at every satisfying assignment, (x, y) = [k] P_b for a
base point P_b of prime order l and an integer k in [lo, hi] with k not divisible by l.  Labels start
at constant base points (order checked by [l] P_b = O), and pass through equality rows, Montgomery
doublings and additions, and selections among labelled constant points by a few bits (enumerated).

An addition whose input labels have the same base and k1 - k2 never divisible by l has x1 != x2 at
every solution: equal x means P1 = +-P2, P1 = P2 is excluded, and P1 = -P2 makes its row
lambda (x2 - x1) = y2 - y1 read 0 = -2 y1, so y1 = 0 and P1 would have order 2.  Its lambda is then
determined by a row with a nonzero coefficient, the output is P1 + P2, and k1 + k2 is not divisible
by l (else x1 = x2).  A Montgomery-to-Edwards map needs y != 0 and x != -1, which fail only at points
of order 2 and 4.

This module discovers the gadgets in the rows of a relation (tool side).  The independent checker
(check_uniqueness_cert.py) re-verifies every step with its own code.
"""
import itertools


# ---- Montgomery arithmetic: B y^2 = x^3 + A x^2 + x; points are (x, y) or None ---------------

def ec_add(P, Q, A, B, p):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) * pow(2 * B * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k, P, A, B, p):
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add(R, Q, A, B, p)
        Q = ec_add(Q, Q, A, B, p)
        k >>= 1
    return R


# ---- row patterns --------------------------------------------------------------------------------

def _poly(row, p):
    """L R - O in the wire representation of rank_drop_locus (constant-one wire kept as wire 0)."""
    def form(f):
        c, co = f
        out = {(j,): v % p for j, v in co.items() if v % p}
        if c % p:
            out[()] = c % p
        return out
    L, R, O = (form(f) for f in row)
    out = {}
    for m1, c1 in L.items():
        for m2, c2 in R.items():
            m = tuple(sorted(m1 + m2))
            out[m] = (out.get(m, 0) + c1 * c2) % p
    for m, c in O.items():
        out[m] = (out.get(m, 0) - c) % p
    return {m: c for m, c in out.items() if c}


def _drop_one(P, one, p):
    out = {}
    for m, c in P.items():
        m2 = tuple(j for j in m if j != one)
        out[m2] = (out.get(m2, 0) + c) % p
    return {m: c for m, c in out.items() if c}


def _prop(P, Q, p):
    """P == c Q for a nonzero constant c."""
    if not P or set(P) != set(Q):
        return False
    m0 = next(iter(Q))
    c = P[m0] * pow(Q[m0], -1, p) % p
    return all(P[m] == c * Q[m] % p for m in Q)


def P(terms, p):
    out = {}
    for c, m in terms:
        m = tuple(sorted(m))
        out[m] = (out.get(m, 0) + c) % p
    return {m: c for m, c in out.items() if c}


def add_pattern(x1, y1, x2, y2, lam, x3, y3, A, B, p):
    return (P([(1, (lam, x2)), (-1, (lam, x1)), (-1, (y2,)), (1, (y1,))], p),
            P([(B, (lam, lam)), (-A, ()), (-1, (x1,)), (-1, (x2,)), (-1, (x3,))], p),
            P([(1, (lam, x1)), (-1, (lam, x3)), (-1, (y1,)), (-1, (y3,))], p))


def dbl_pattern(x1, y1, sq, lam, x3, y3, A, B, p):
    return (P([(1, (sq,)), (-1, (x1, x1))], p),
            P([(2 * B, (y1, lam)), (-3, (sq,)), (-2 * A, (x1,)), (-1, ())], p),
            P([(B, (lam, lam)), (-A, ()), (-2, (x1,)), (-1, (x3,))], p),
            P([(1, (lam, x1)), (-1, (lam, x3)), (-1, (y1,)), (-1, (y3,))], p))


def m2e_pattern(x, y, u, v, p):
    return (P([(1, (u, y)), (-1, (x,))], p), P([(1, (v, x)), (1, (v,)), (-1, (x,)), (1, ())], p))


def discover(rows, p, one, A, B):
    """Montgomery additions, doublings, Montgomery-to-Edwards maps and equality rows in the rows."""
    polys = [_drop_one(_poly(r, p), one, p) for r in rows]
    by_wire = {}
    for i, Q in enumerate(polys):
        for m in Q:
            for j in m:
                by_wire.setdefault(j, set()).add(i)
    adds, dbls, m2es, eqs = [], [], [], []
    for i, Q in enumerate(polys):
        lin = all(len(m) <= 1 for m in Q)
        if lin and len(Q) == 2 and () not in Q:          # c (u - v): an equality
            (u,), (v,) = sorted(Q)
            if (Q[(u,)] + Q[(v,)]) % p == 0:
                eqs.append((u, v, i))
            continue
        quad = [m for m in Q if len(m) == 2]
        # addition r1: lam x2 - lam x1 - y2 + y1
        if len(Q) == 4 and len(quad) == 2 and () not in Q:
            (a, b), (c, d) = quad
            lam = ({a, b} & {c, d})
            if len(lam) != 1:
                continue
            lam = lam.pop()
            xs = [w for m in quad for w in m if w != lam]
            if len(xs) != 2 or Q[quad[0]] != (p - Q[quad[1]]) % p:
                continue
            ys = [m[0] for m in Q if len(m) == 1]
            if len(ys) != 2:
                continue
            for x1, x2 in (xs, xs[::-1]):
                for y1, y2 in (ys, ys[::-1]):
                    pat1 = add_pattern(x1, y1, x2, y2, lam, -1, -2, A, B, p)[0]
                    if not _prop(Q, pat1, p):
                        continue
                    others = [k for k in by_wire.get(lam, ()) if k != i]
                    for r2, r3 in itertools.permutations(others, 2):
                        x3s = [m[0] for m in polys[r2] if len(m) == 1 and m[0] not in (x1, x2)]
                        y3s = [m[0] for m in polys[r3] if len(m) == 1 and m[0] != y1]
                        for x3 in x3s:
                            for y3 in y3s:
                                pats = add_pattern(x1, y1, x2, y2, lam, x3, y3, A, B, p)
                                if _prop(polys[r2], pats[1], p) and _prop(polys[r3], pats[2], p):
                                    adds.append({"in1": [x1, y1], "in2": [x2, y2], "lam": lam,
                                                 "out": [x3, y3], "rows": [i, r2, r3]})
        # m2e: u y - x
    for i, Q in enumerate(polys):
        if len(Q) == 2 and () not in Q:
            quad = [m for m in Q if len(m) == 2]
            lin_ = [m for m in Q if len(m) == 1]
            if len(quad) == 1 and len(lin_) == 1:
                x = lin_[0][0]
                for u, y in (quad[0], quad[0][::-1]):
                    for k in by_wire.get(x, ()):
                        for v in {w for m in polys[k] for w in m} - {x}:
                            pats = m2e_pattern(x, y, u, v, p)
                            if _prop(Q, pats[0], p) and _prop(polys[k], pats[1], p):
                                m2es.append({"in": [x, y], "out": [u, v], "rows": [i, k]})
    # doublings: lam^2 row with 2 x1, aux square row
    for i, Q in enumerate(polys):
        sq = [m for m in Q if len(m) == 2 and m[0] == m[1]]
        lin_ = [m for m in Q if len(m) == 1]
        if len(Q) == 2 and len(sq) == 1 and len(lin_) == 1:       # sq - x1^2
            x1, aux = sq[0][0], lin_[0][0]
            for k in by_wire.get(aux, ()):
                if k == i:
                    continue
                bil = [m for m in polys[k] if len(m) == 2]
                if len(bil) != 1:
                    continue
                for y1, lam in (bil[0], bil[0][::-1]):
                    if not _prop(polys[k], dbl_pattern(x1, y1, aux, lam, -1, -2, A, B, p)[1], p):
                        continue
                    others = [r for r in by_wire.get(lam, ()) if r not in (i, k)]
                    for r2, r3 in itertools.permutations(others, 2):
                        for x3 in [m[0] for m in polys[r2] if len(m) == 1 and m[0] != x1]:
                            for y3 in [m[0] for m in polys[r3] if len(m) == 1 and m[0] != y1]:
                                pats = dbl_pattern(x1, y1, aux, lam, x3, y3, A, B, p)
                                if _prop(polys[r2], pats[2], p) and _prop(polys[r3], pats[3], p):
                                    dbls.append({"in": [x1, y1], "sq": aux, "lam": lam, "out": [x3, y3],
                                                 "rows": [i, k, r2, r3]})
    return adds, dbls, m2es, eqs, polys


def forward_eval(targets, known, rows, polys, p, max_steps=200):
    """Values of `targets` from `known` by rows that each contain one unknown wire, linearly with a
    coefficient that is nonzero at the known values; the rows used, or None."""
    vals = dict(known)
    used = []
    progress = True
    while progress and not all(t in vals for t in targets):
        progress = False
        for i, Q in enumerate(polys):
            unk = {j for m in Q for j in m if j not in vals}
            if len(unk) != 1:
                continue
            (w,) = unk
            coef, rest = 0, 0
            ok = True
            for m, c in Q.items():
                k = m.count(w)
                if k > 1:
                    ok = False
                    break
                t = c
                for j in m:
                    if j != w:
                        t = t * vals[j] % p
                if k:
                    coef = (coef + t) % p
                else:
                    rest = (rest + t) % p
            if not ok or coef == 0:
                continue
            vals[w] = (-rest) * pow(coef, -1, p) % p
            used.append(i)
            progress = True
            if len(used) > max_steps:
                return None, None
    if not all(t in vals for t in targets):
        return None, None
    return vals, used


# ---- planning: labels and steps -------------------------------------------------------------------

class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def is_bit_row(Q, b, p):
    return _prop(Q, P([(1, (b, b)), (-1, (b,))], p), p)


def _feval(targets, known, rows_idx, p):
    """Values of `targets` from `known`, each row used containing exactly one unknown wire, linearly,
    with a coefficient nonzero at the known values; None if they are not all reached."""
    vals = dict(known)
    progress = True
    while progress and not all(t in vals for t in targets):
        progress = False
        for _, Q in rows_idx:
            unk = {j for m in Q for j in m if j not in vals}
            if len(unk) != 1:
                continue
            (w,) = unk
            coef = rest = 0
            if any(m.count(w) > 1 for m in Q):
                continue
            for m, c in Q.items():
                t = c
                for j in m:
                    if j != w:
                        t = t * vals[j] % p
                if w in m:
                    coef = (coef + t) % p
                else:
                    rest = (rest + t) % p
            if coef == 0:
                continue
            vals[w] = (-rest) * pow(coef, -1, p) % p
            progress = True
    return vals if all(t in vals for t in targets) else None


def input_free(polys, defrow, inputs, one):
    """Wires whose matched-row definitions reach no input: their value is the same at every
    satisfying assignment that the honest generator produces (the checker re-derives constness)."""
    state = {one: True} if one is not None else {}
    for w in inputs:
        state[w] = False
    for start in list(defrow):
        if start in state:
            continue
        stack = [(start, False)]
        while stack:
            w, expanded = stack.pop()
            if w in state:
                continue
            i = defrow.get(w)
            if i is None:
                state[w] = False
                continue
            deps = [j for m in polys[i] for j in m if j != w]
            if expanded:
                state[w] = all(state.get(j, False) for j in deps)
                continue
            stack.append((w, True))
            stack.extend((j, False) for j in deps if j not in state)
    return {w for w, v in state.items() if v}


_DISC = {}


def _discover_cached(rows, p, one, A, B):
    k = (id(rows), len(rows), p, one, A, B)
    if k not in _DISC:
        _DISC.clear()
        _DISC[k] = discover(rows, p, one, A, B)
    return _DISC[k]


def base_signature(rows, p, one, A, B, consts):
    """Which candidate base points (gadget inputs no gadget produces) have a derived constant in both
    coordinate classes: the plan changes only when this does (or when it has not been made yet)."""
    adds, dbls, m2es, eqs, polys = _discover_cached(rows, p, one, A, B)
    uf = _DISC.setdefault("uf", None)
    if uf is None:
        uf = UF()
        for u, v, _ in eqs:
            uf.union(u, v)
        _DISC["uf"] = uf
        cls = {}
        for w in {j for Q in polys for m in Q for j in m}:
            cls.setdefault(uf.find(w), set()).add(w)
        _DISC["cls"] = cls
    cls = _DISC["cls"]
    produced = {(uf.find(a["out"][0]), uf.find(a["out"][1])) for a in adds + dbls}
    sig = set()
    for g in adds + dbls:
        for pt in ([g["in1"], g["in2"]] if "in1" in g else [g["in"]]):
            k = (uf.find(pt[0]), uf.find(pt[1]))
            if k not in produced and cls.get(k[0], set()) & consts and cls.get(k[1], set()) & consts:
                sig.add(k)
    return frozenset(sig)


def plan(rows, p, one, h, defrow, order, A, B, consts, max_sel=4, max_cone=80):
    """Labels for every point the group law reaches, in dependency order.  A label is
    (base index, honest value or None, lo, hi).  Returns (steps, info); steps of kind ec-add and
    ec-m2e let wires join the determined set, the others only establish labels.  ec-base and
    ec-select list in "needs" the constant wires they read."""
    adds, dbls, m2es, eqs, polys = _discover_cached(rows, p, one, A, B)
    uf = UF()
    for u, v, _ in eqs:
        uf.union(u, v)
    key = lambda pt: (uf.find(pt[0]), uf.find(pt[1]))
    bitw = {}
    for i, Q in enumerate(polys):
        ws = {j for m in Q for j in m}
        if len(ws) == 1:
            (b,) = ws
            if is_bit_row(Q, b, p):
                bitw[uf.find(b)] = b
    produced = {key(a["out"]) for a in adds} | {key(d["out"]) for d in dbls}
    free = set(consts)
    label, rep, steps = {}, {}, []
    members = {}
    for w in {j for Q in polys for m in Q for j in m}:
        members.setdefault(uf.find(w), []).append(w)
    for g in adds + dbls:                       # bases: constant points of order `order` no gadget produces
        for pt in ([g["in1"], g["in2"]] if "in1" in g else [g["in"]]):
            k = key(pt)
            if k in label or k in produced:
                continue
            cx = sorted(w for w in members.get(k[0], [pt[0]]) if w in free)
            cy = sorted(w for w in members.get(k[1], [pt[1]]) if w in free)
            if not cx or not cy:
                continue
            pt = [cx[0], cy[0]]               # a derived constant in each equality class
            val = (h[pt[0]] % p, h[pt[1]] % p)
            if (B * val[1] ** 2 - val[0] ** 3 - A * val[0] ** 2 - val[0]) % p:
                continue
            if ec_mul(order, val, A, B, p) is not None:
                continue
            label[k], rep[k] = (len(steps), val, 1, 1), tuple(pt)
            steps.append({"kind": "ec-base", "point": list(pt), "needs": list(pt)})

    def try_select(pt):
        cone, sel, consts, todo, seen = set(), set(), set(), list(pt), set()
        coords = {uf.find(c) for k in label for c in rep[k] if label[k][2] == label[k][3]}
        while todo:
            w = todo.pop()
            if w in seen:
                continue
            seen.add(w)
            if uf.find(w) in bitw:
                sel.add(w)
                continue
            i = defrow.get(w)
            if i is None or (uf.find(w) in coords and w not in pt):
                consts.add(w)
                continue
            if i not in cone:
                cone.add(i)
                if len(cone) > max_cone:
                    return None
                todo.extend(j for m in polys[i] for j in m if j != w)
        if not sel or len(sel) > max_sel:
            return None
        known0 = {w: h[w] % p for w in consts}
        rows_idx = [(i, polys[i]) for i in sorted(cone)]
        ks, cands = [], []
        for bits in itertools.product((0, 1), repeat=len(sel)):
            known = dict(known0)
            known.update(zip(sorted(sel), bits))
            vals = _feval(list(pt), known, rows_idx, p)
            if vals is None:
                return None
            v = (vals[pt[0]], vals[pt[1]])
            hit = [kk for kk, lab in label.items() if lab[1] == v and lab[2] == lab[3]]
            if not hit:
                return None
            ks.append(label[hit[0]][2])
            cands.append(hit[0])
        if len({label[c][0] for c in cands}) != 1:
            return None
        st = {"kind": "ec-select", "point": list(pt), "bits": sorted(sel), "rows": sorted(cone),
              "constants": sorted(consts), "needs": sorted(consts),
              "candidates": [list(rep[c]) for c in dict.fromkeys(cands)]}
        return st, label[cands[0]][0], min(ks), max(ks)

    changed = True
    while changed:
        changed = False
        for d in dbls:
            ki, ko = key(d["in"]), key(d["out"])
            if ki in label and ko not in label:
                b, v, lo, hi = label[ki]
                label[ko], rep[ko] = (b, ec_add(v, v, A, B, p) if v else None, 2 * lo, 2 * hi), tuple(d["out"])
                steps.append({"kind": "ec-dbl", **{x: d[x] for x in ("in", "sq", "lam", "out", "rows")}})
                changed = True
        for a in adds:
            k1, k2, ko = key(a["in1"]), key(a["in2"]), key(a["out"])
            if ko in label:
                continue
            for kk, pt in ((k1, a["in1"]), (k2, a["in2"])):
                if kk not in label and kk not in produced:
                    got = try_select(pt)
                    if got:
                        st, b, lo, hi = got
                        label[kk], rep[kk] = (b, None, lo, hi), tuple(pt)
                        steps.append(st)
                        changed = True
            if k1 not in label or k2 not in label or label[k1][0] != label[k2][0]:
                continue
            b, v1, lo1, hi1 = label[k1]
            _, v2, lo2, hi2 = label[k2]
            if (lo1 - hi2) // order != (hi1 - lo2) // order or (lo1 - hi2) % order == 0:
                continue                         # some k1 - k2 in the range is divisible by the order
            v = ec_add(v1, v2, A, B, p) if v1 and v2 else None
            label[ko], rep[ko] = (b, v, lo1 + lo2, hi1 + hi2), tuple(a["out"])
            steps.append({"kind": "ec-add", **{x: a[x] for x in ("in1", "in2", "lam", "out", "rows")}})
            changed = True
    for m in m2es:
        if key(m["in"]) in label:
            steps.append({"kind": "ec-m2e", **{x: m[x] for x in ("in", "out", "rows")}})
    for st in steps:                     # label keys each step reads and provides (tool-side only)
        k = st["kind"]
        st["_req"] = ([] if k == "ec-base" else [key(st["in"])] if k in ("ec-dbl", "ec-m2e") else
                      [key(c) for c in st["candidates"]] if k == "ec-select" else
                      [key(st["in1"]), key(st["in2"])])
        st["_prov"] = (key(st["point"]) if k in ("ec-base", "ec-select") else
                       key(st["out"]) if k in ("ec-dbl", "ec-add") else None)
    info = {"adds": len(adds), "dbls": len(dbls), "m2e": len(m2es), "labels": len(label),
            "steps": {k: sum(s["kind"] == k for s in steps)
                      for k in ("ec-base", "ec-dbl", "ec-select", "ec-add", "ec-m2e")}}
    return steps, info
