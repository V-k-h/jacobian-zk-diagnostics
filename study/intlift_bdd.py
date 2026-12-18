#!/usr/bin/env python3
"""Integer lifting and BDD evaluation for full-width bit groups (alias comparisons).

Integer lifting.  Give every wire an integer window [l, u] with u - l < p that contains a
representative of the wire in every solution of the rows, and represent the wire by that integer.
A row f = L*R - O vanishes mod p iff f = k p for an integer k, and interval arithmetic over the
windows bounds k.  The integer system has a solution iff the rows do; a disequality of two wires
with the same window transfers, since the window is narrower than p.  Windows come from the rows:
a row univariate in x with roots r1, r2 confines x to {r1, r2}; a row c*w = e (c = +-1, w nowhere
else in the row, every other wire windowed) gives w the range of c*e when it is narrower than p.

BDD evaluation.  The free wires of a query are bits, BDD variables in a chosen order.  Every other
wire is computed as an exact integer, a two's-complement vector of BDDs, by three rules:
  definitional    c*w = L*R - O' as above, the quotient interval {0}, and L or R constant or a bit;
  decomposition   v = sum_j 2^j c_j, the c_j bits, v computed, sum_j 2^j < p, the quotient interval
                  {0}: c_j := bit j of v, under 0 <= v < 2^n (a bit computed earlier becomes the
                  constraint bit j of v = its value);
  constraint      a row whose wires are all computed: L*R - O = k p for some k in its interval.
Rows that fit no rule are dropped, which relaxes the query.  The conjunction of the constraints
and the query predicate is the constant false BDD only if the query is unsat over F_p.

Two queries use it (block_two_copy.py --intlift):
  alias       a bit group b_k recomposed as v = sum_k 2^k b_k with sum_k 2^k >= p: the rows, the
              recomposition row dropped, and X = sum_k 2^k b_k >= p.  Unsat: every solution has
              X <= p - 1, so the recomposition is injective mod p and v determines the bits.
  other root  a wire x with a row c2 x^2 + c1 x + c0 = 0 (c2, c1 constants, c0 over determined
              wires) that is the value of a bit group: two copies sharing the determined wires,
              X + X' = -c1/c2 (mod p), X != X'.  Unsat: no two solutions take the two roots.

No solver is involved: the BDD for X >= p against a comparator such as circomlib's CompConstant
stays small in bit order, while Groebner bases and CDCL bit-blasting time out on the same query.
"""
import sys
import time
from math import ceil, floor

sys.setrecursionlimit(1000000)


class Abort(Exception):
    pass


def sym(c, p):
    c %= p
    return c - p if c > p // 2 else c


def lin_terms(form, p):
    const, coeff = form
    return sym(const, p), {j: sym(c, p) for j, c in coeff.items() if c % p}


def interval_lin(t, B):
    c, co = t
    lo = hi = c
    for j, a in co.items():
        l, u = B[j]
        lo += min(a * l, a * u)
        hi += max(a * l, a * u)
    return lo, hi


def imul(a, b):
    xs = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return min(xs), max(xs)


def nonzero(t):
    return bool(t[1]) or t[0] != 0


def row_interval(row, B, p):
    L, R, O = (lin_terms(f, p) for f in row)
    lr = imul(interval_lin(L, B), interval_lin(R, B)) if nonzero(L) and nonzero(R) else (0, 0)
    o = interval_lin(O, B)
    return lr[0] - o[1], lr[1] - o[0]


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


class UF:
    def __init__(self):
        self.par = {}

    def find(self, x):
        self.par.setdefault(x, x)
        while self.par[x] != x:
            self.par[x] = self.par[self.par[x]]
            x = self.par[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.par[max(a, b)] = min(a, b)


def is_equality(row, p):
    """a x - a y = 0: returns (x, y) or None."""
    L, R, O = row
    if L[1] or R[1] or (L[0] * R[0]) % p or O[0] % p or len(O[1]) != 2:
        return None
    (a, ca), (b, cb) = O[1].items()
    return (a, b) if (ca + cb) % p == 0 else None


def merge_copies(rows, p):
    """Merge the wires of every equality row.  Returns (uf, merged rows, kept original indices)."""
    uf = UF()
    keep = []
    for i, row in enumerate(rows):
        e = is_equality(row, p)
        if e:
            uf.union(*e)
        else:
            keep.append(i)

    def sub(f):
        c, co = f
        out = {}
        for j, a in co.items():
            r = uf.find(j)
            out[r] = (out.get(r, 0) + a) % p
        return c, {j: a for j, a in out.items() if a}
    return uf, [tuple(sub(f) for f in rows[i]) for i in keep], keep


def infer_windows(rows, p, given=None):
    B = dict(given or {})
    for row in rows:
        L, R, O = row
        vs = set(L[1]) | set(R[1]) | set(O[1])
        if len(vs) != 1:
            continue
        (x,) = vs
        a1, a0 = L[1].get(x, 0) % p, L[0] % p
        b1, b0 = R[1].get(x, 0) % p, R[0] % p
        o1, o0 = O[1].get(x, 0) % p, O[0] % p
        A, Bc, C = a1 * b1 % p, (a1 * b0 + a0 * b1 - o1) % p, (a0 * b0 - o0) % p
        if A == 0:
            if Bc:
                r = sym((-C) * pow(Bc, -1, p), p)
                B[x] = (r, r)
            continue
        sq = sqrt_mod((Bc * Bc - 4 * A * C) % p, p)
        if sq is None:
            continue
        inv = pow(2 * A, -1, p)
        r1, r2 = sym((-Bc + sq) * inv, p), sym((-Bc - sq) * inv, p)
        lo, hi = min(r1, r2), max(r1, r2)
        if hi - lo < p and (x not in B or B[x][1] - B[x][0] > hi - lo):
            B[x] = (lo, hi)
    changed = True
    while changed:
        changed = False
        for row in rows:
            L, R, O = (lin_terms(f, p) for f in row)
            for w, c in O[1].items():
                if c not in (1, -1) or w in L[1] or w in R[1]:
                    continue
                if w in B and B[w][1] == B[w][0]:
                    continue
                others = set(L[1]) | set(R[1]) | (set(O[1]) - {w})
                if not all(j in B for j in others):
                    continue
                Bt = dict(B)
                Bt[w] = (0, 0)
                rest_O = (O[0], {j: a for j, a in O[1].items() if j != w})
                lr = imul(interval_lin(L, Bt), interval_lin(R, Bt)) if nonzero(L) and nonzero(R) else (0, 0)
                o = interval_lin(rest_O, Bt)
                e = (lr[0] - o[1], lr[1] - o[0])
                win = e if c == 1 else (-e[1], -e[0])
                if win[1] - win[0] < p and (w not in B or B[w][1] - B[w][0] > win[1] - win[0]):
                    B[w] = win
                    changed = True
    return B


class BDD:
    def __init__(self, deadline=None, node_limit=None):
        self.var = [1 << 60, 1 << 60]
        self.lo = [0, 1]
        self.hi = [0, 1]
        self.unique = {}
        self.cache = {}
        self.deadline, self.node_limit = deadline, node_limit
        self.calls = 0

    def mk(self, v, lo, hi):
        if lo == hi:
            return lo
        key = (v, lo, hi)
        n = self.unique.get(key)
        if n is None:
            n = len(self.var)
            self.var.append(v)
            self.lo.append(lo)
            self.hi.append(hi)
            self.unique[key] = n
            if self.node_limit and n > self.node_limit:
                raise Abort("node-limit")
        return n

    def ivar(self, v):
        return self.mk(v, 0, 1)

    def ite(self, f, g, h):
        if f == 1:
            return g
        if f == 0:
            return h
        if g == h:
            return g
        if g == 1 and h == 0:
            return f
        key = (f, g, h)
        r = self.cache.get(key)
        if r is not None:
            return r
        self.calls += 1
        if self.deadline and not self.calls & 0xFFFF and time.perf_counter() > self.deadline:
            raise Abort("timeout")
        v = min(self.var[f], self.var[g], self.var[h])
        f0, f1 = (self.lo[f], self.hi[f]) if self.var[f] == v else (f, f)
        g0, g1 = (self.lo[g], self.hi[g]) if self.var[g] == v else (g, g)
        h0, h1 = (self.lo[h], self.hi[h]) if self.var[h] == v else (h, h)
        r = self.mk(v, self.ite(f0, g0, h0), self.ite(f1, g1, h1))
        self.cache[key] = r
        return r

    def NOT(self, f):
        return self.ite(f, 0, 1)

    def AND(self, f, g):
        return self.ite(f, g, 0)

    def OR(self, f, g):
        return self.ite(f, 1, g)

    def XOR(self, f, g):
        return self.ite(f, self.NOT(g), g)

    def XNOR(self, f, g):
        return self.ite(f, g, self.NOT(g))


class Vec:
    """Two's-complement integers of width W as lists of BDD nodes, least significant first."""

    def __init__(self, bdd, W):
        self.b, self.W = bdd, W

    def const(self, v):
        v %= 1 << self.W
        return [(v >> i) & 1 for i in range(self.W)]

    def from_bit(self, x):
        return [x] + [0] * (self.W - 1)

    def add(self, a, c):
        b = self.b
        out, carry = [], 0
        for x, y in zip(a, c):
            t = b.XOR(x, y)
            out.append(b.XOR(t, carry))
            carry = b.OR(b.AND(x, y), b.AND(carry, t))
        return out

    def neg(self, a):
        return self.add([self.b.NOT(x) for x in a], self.const(1))

    def sub(self, a, c):
        return self.add(a, self.neg(c))

    def mask(self, bit, a):
        return [self.b.AND(bit, x) for x in a]

    def scale(self, k, a):
        if k == 0:
            return self.const(0)
        neg, k = k < 0, abs(k)
        acc, i = None, 0
        while k:
            if k & 1:
                d = 2 - (k & 3)
                k -= d
                term = [0] * i + a[: self.W - i]
                term = term if d == 1 else self.neg(term)
                acc = term if acc is None else self.add(acc, term)
            k >>= 1
            i += 1
        return self.neg(acc) if neg else acc

    def eq_const(self, a, v):
        r = 1
        for x, c in zip(a, self.const(v)):
            r = self.b.AND(r, x if c else self.b.NOT(x))
        return r

    def uge_const(self, bits, v):
        """unsigned integer with the given bits (least significant first) >= v."""
        if v >= 1 << len(bits):
            return 0
        g = 1
        for j, x in enumerate(bits):
            g = self.b.AND(x, g) if (v >> j) & 1 else self.b.OR(x, g)
        return g

    def in_range(self, a, lo, hi):
        d1 = self.sub(a, self.const(lo))
        d2 = self.sub(self.const(hi), a)
        return self.b.AND(self.b.NOT(d1[-1]), self.b.NOT(d2[-1]))


def evaluate(rows, p, B, free_bits, order, W, query=None, drop=(), deadline=None, node_limit=None):
    """Returns (status, stats): status 'unsat' (the constraints and the query are the false BDD),
    'sat', or 'timeout' / 'node-limit'."""
    bdd = BDD(deadline, node_limit)
    V = Vec(bdd, W)
    stats = {"definitional": 0, "decomposition": 0, "constraint": 0, "dropped": 0}

    def isbit(j):
        w = B.get(j)
        return w is not None and 0 <= w[0] and w[1] <= 1

    try:
        val = {}
        for j in free_bits:
            assert B.get(j) == (0, 1), "free wires must be bits"
            val[j] = V.from_bit(bdd.ivar(order[j]))
        todo = [r for i, r in enumerate(rows) if i not in drop]
        cons = 1

        def lin(t):
            c, co = t
            acc = V.const(c)
            for j, a in co.items():
                acc = V.add(acc, V.mask(val[j][0], V.const(a)) if isbit(j) and B[j] == (0, 1)
                            else V.scale(a, val[j]))
            return acc

        def bitof(t):
            c, co = t
            if c == 0 and len(co) == 1:
                (j, a), = co.items()
                if a == 1 and isbit(j):
                    return val[j][0] if B[j] == (0, 1) else (1 if B[j][0] == 1 else 0)
            return None

        def prod(Lt, Rt):
            if not nonzero(Lt) or not nonzero(Rt):
                return V.const(0)
            if not Lt[1]:
                return V.scale(Lt[0], lin(Rt))
            if not Rt[1]:
                return V.scale(Rt[0], lin(Lt))
            x = bitof(Rt)
            if x is not None:
                return V.mask(x, lin(Lt))
            x = bitof(Lt)
            if x is not None:
                return V.mask(x, lin(Rt))
            return None

        def exact(row):
            lo, hi = row_interval(row, B, p)
            return ceil(lo / p) == 0 == floor(hi / p)

        cap = 1 << (W - 3)       # every partial sum and product of a processed row stays below

        def fits(row, Lt, Rt, Ot):
            lo, hi = row_interval(row, B, p)
            k = max(abs(ceil(lo / p)), abs(floor(hi / p)))
            m = abs_bound(Lt, B) * abs_bound(Rt, B) + abs_bound(Ot, B) + 2 * abs_bound(Lt, B) + 2 * abs_bound(Rt, B)
            return 2 * m < cap and k * p < cap

        progress = True
        while todo and progress:
            progress = False
            rest = []
            for row in todo:
                Lt, Rt, Ot = (lin_terms(f, p) for f in row)
                if not fits(row, Lt, Rt, Ot):
                    rest.append(row)          # too wide for W: dropped (a relaxation)
                    continue
                vs = set(Lt[1]) | set(Rt[1]) | set(Ot[1])
                und = [j for j in vs if j not in val]
                if not und:
                    lr = prod(Lt, Rt)
                    if lr is None:
                        rest.append(row)
                        continue
                    f = V.sub(lr, lin(Ot))
                    lo, hi = row_interval(row, B, p)
                    c = 0
                    for k in range(ceil(lo / p), floor(hi / p) + 1):
                        c = bdd.OR(c, V.eq_const(f, k * p))
                    cons = bdd.AND(cons, c)
                    stats["constraint"] += 1
                    progress = True
                    if cons == 0:
                        return "unsat", stats
                    continue
                if len(und) == 1 and und[0] in Ot[1] and und[0] not in Lt[1] and und[0] not in Rt[1] \
                        and Ot[1][und[0]] in (1, -1) and exact(row):
                    w = und[0]
                    lr = prod(Lt, Rt)
                    if lr is None:
                        rest.append(row)
                        continue
                    e = V.sub(lr, lin((Ot[0], {j: a for j, a in Ot[1].items() if j != w})))
                    val[w] = e if Ot[1][w] == 1 else V.neg(e)
                    stats["definitional"] += 1
                    progress = True
                    continue
                if not Lt[1] and not Rt[1] and Lt[0] * Rt[0] == 0 and Ot[0] == 0 and all(isbit(j) for j in und):
                    cand = [j for j in Ot[1] if j in val and not isbit(j) and Ot[1][j] in (1, -1)]
                    if len(cand) == 1 and exact(row):
                        v = cand[0]
                        sgn = Ot[1][v]
                        others = [j for j in Ot[1] if j != v]
                        # integer weights of the symmetric lift: the quotient test {0} below is on
                        # this lift, so only these weights give the exact relation v = sum w_j c_j
                        ws = {j: -Ot[1][j] * sgn for j in others}
                        ex = {j: w.bit_length() - 1 for j, w in ws.items()}
                        if all(isbit(j) for j in others) and all(w > 0 and w == 1 << ex[j] for j, w in ws.items()) \
                                and len(set(ex.values())) == len(ws) and sum(ws.values()) < p:
                            n = max(ex.values()) + 1
                            a = val[v]
                            ok = V.in_range(a, 0, (1 << n) - 1)
                            for j, e in ex.items():
                                if j in val:
                                    ok = bdd.AND(ok, bdd.XNOR(a[e], val[j][0]))
                                else:
                                    val[j] = V.from_bit(a[e])
                            for e in set(range(n)) - set(ex.values()):
                                ok = bdd.AND(ok, bdd.NOT(a[e]))
                            cons = bdd.AND(cons, ok)
                            stats["decomposition"] += 1
                            progress = True
                            if cons == 0:
                                return "unsat", stats
                            continue
                rest.append(row)
            todo = rest
        stats["dropped"] = len(todo)
        if query is not None:
            cons = bdd.AND(cons, query(bdd, V, val))
        stats["nodes"] = len(bdd.var)
        return ("unsat" if cons == 0 else "sat"), stats
    except Abort as e:
        stats["nodes"] = len(bdd.var)
        return str(e), stats


def abs_bound(t, B):
    """sum of the absolute values of the terms: bounds the form and every partial sum of it."""
    c, co = t
    return abs(c) + sum(abs(a) * max(abs(B[j][0]), abs(B[j][1])) for j, a in co.items())


def width_for(B, p, extra=0):
    return 3 + max(p.bit_length() + 1, extra, max(max(abs(l), abs(h)).bit_length() for l, h in B.values()))


def bit_groups(rows, p, windows):
    """Recomposition rows v = sum_k 2^k b_k (linear; v of coefficient +-1, not a bit; b_k bits with
    distinct exponents): [(row index, v, [(k, b_k)] sorted by k)]."""
    out = []
    isbit = lambda j: j in windows and 0 <= windows[j][0] and windows[j][1] <= 1
    for i, row in enumerate(rows):
        L, R, O = row
        if L[1] or R[1] or (L[0] * R[0]) % p or O[0] % p or len(O[1]) < 3:
            continue
        co = {j: sym(c, p) for j, c in O[1].items()}
        vs = [j for j, c in co.items() if c in (1, -1) and not isbit(j)]
        if len(vs) != 1:
            continue
        v = vs[0]
        ws = {j: (-c * co[v]) % p for j, c in O[1].items() if j != v}     # weights as residues
        if not all(isbit(j) and w > 0 and w == 1 << (w.bit_length() - 1) for j, w in ws.items()):
            continue
        ks = sorted((w.bit_length() - 1, j) for j, w in ws.items())
        if len({k for k, _ in ks}) != len(ks):
            continue
        out.append((i, v, ks))
    return out


def prepare(rows, p, given=None):
    uf, mrows, keep = merge_copies(rows, p)
    B = infer_windows(mrows, p, given)
    for r in mrows:
        for f in r:
            for j in f[1]:
                B.setdefault(j, (0, p - 1))
    return uf, mrows, keep, B


def alias_query(rows, p, group, recomp_row, one=0, deadline=None, node_limit=None):
    """Single copy: the rows (recomposition row dropped) and sum_k 2^k b_k >= p."""
    keepi = [i for i in range(len(rows)) if i != recomp_row]
    uf, mrows, keep, B = prepare([rows[i] for i in keepi], p, {one: (1, 1)} if one is not None else None)
    bits = [(k, uf.find(b)) for k, b in group]
    if not all(B.get(b) == (0, 1) for _, b in bits) or len({b for _, b in bits}) != len(bits):
        return "not-bits", {}
    order = {b: n for n, (_, b) in enumerate(bits)}
    W = width_for(B, p, max(k for k, _ in bits) + 2)

    def query(bdd, V, val):
        return ge_weighted(bdd, bits, val, p)
    return evaluate(mrows, p, B, list(order), order, W, query=query, deadline=deadline, node_limit=node_limit)


def ge_weighted(bdd, bits, val, p):
    """sum_k 2^k b_k >= p for bits at distinct exponents k (gaps are zero bits)."""
    n = max(k for k, _ in bits) + 1
    vec = [0] * n
    for k, b in bits:
        vec[k] = val[b][0]
    if p >= 1 << n:
        return 0
    g = 1
    for j, x in enumerate(vec):
        g = bdd.AND(x, g) if (p >> j) & 1 else bdd.OR(x, g)
    return g


def other_root_query(rows, p, shared, group, recomp_row, link, one=0, deadline=None, node_limit=None):
    """Two copies sharing `shared`; the group's recomposition row dropped in both; with
    X = sum 2^k b_k, X' the copy: X + X' = link (mod p) and X != X'."""
    n = 1 + max(j for r in rows for f in r for j in f[1])
    ren = lambda j: j if j in shared else j + n
    rr = lambda r: tuple((c, {ren(j): a for j, a in co.items()}) for c, co in r)
    keepi = [i for i in range(len(rows)) if i != recomp_row]
    rows2 = [rows[i] for i in keepi] + [rr(rows[i]) for i in keepi]
    uf, mrows, keep, B = prepare(rows2, p, {one: (1, 1)} if one is not None else None)
    b1 = [(k, uf.find(b)) for k, b in group]
    b2 = [(k, uf.find(ren(b))) for k, b in group]
    allb = [b for _, b in b1 + b2]
    if not all(B.get(b) == (0, 1) for b in allb) or len(set(allb)) != len(allb):
        return "not-bits", {}
    order = {}
    for i, ((_, x), (_, y)) in enumerate(zip(b1, b2)):
        order[x], order[y] = 2 * i, 2 * i + 1
    top = max(k for k, _ in group) + 2
    W = width_for(B, p, top + 1)

    def query(bdd, V, val):
        def vec(bits):
            v = [0] * W
            for k, b in bits:
                v[k] = val[b][0]
            return v
        X, Xp = vec(b1), vec(b2)
        s = V.add(X, Xp)
        t = link % p
        ok = 0
        for m in range(0, ((1 << top) // p) + 2):
            ok = bdd.OR(ok, V.eq_const(s, t + m * p))
        diff = 0
        for a, c in zip(X, Xp):
            diff = bdd.OR(diff, bdd.XOR(a, c))
        return bdd.AND(ok, diff)
    return evaluate(mrows, p, B, list(order), order, W, query=query, deadline=deadline, node_limit=node_limit)


def quadratic_link(row, x, determined, p):
    """If the row is c2 x^2 + c1 x + c0 = 0 with c2, c1 constants and c0 over determined wires,
    return -c1/c2 mod p (the sum of the two roots), else None."""
    L, R, O = row
    if x not in L[1] or x not in R[1]:
        return None
    if set(L[1]) != {x} or set(R[1]) != {x}:
        return None
    if not (set(O[1]) - {x}) <= determined:
        return None
    a1, a0 = L[1][x] % p, L[0] % p
    b1, b0 = R[1][x] % p, R[0] % p
    c2 = a1 * b1 % p
    c1 = (a1 * b0 + a0 * b1 - O[1].get(x, 0)) % p
    if not c2:
        return None
    return (-c1) * pow(c2, -1, p) % p
