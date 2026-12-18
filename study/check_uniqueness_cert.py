#!/usr/bin/env python3
"""Independent checker for the global-uniqueness certificates written by rank_drop_locus.py --cert-dir.

It shares no code with the tool. It reads the constraint rows (embedded, or from the export file
named in the certificate, whose SHA-256 must match), and replays the derivation:

  block step  every matched row involves only determined wires and the block's own wires; no matched
              row has both factors depending on the block (linear in its wires); the block's Jacobian
              determinant, recomputed here symbolically from the rows, is a nonzero constant, or its
              degeneracy condition carries a refutation: an extended-Euclid identity A f + B det = 1
              in the block's single wire (f its matched row), checked as a polynomial identity, which
              refutes the condition over the algebraic closure; or a cvc5 verdict, counted as trusted;
  (the constant-one wire of a gnark export is substituted by 1 before any check)
  bit step    each bit's matched row is b(b - 1) = 0 up to scaling; the recomposition row is linear,
              its bit coefficients are u 2^k with one unit u and distinct k, sum of 2^(k - k_min) < p,
              and its other wires are determined.
  two-copy    the shared rows involve only determined wires; the checker writes its own SMT-LIB query
              (determined wires shared, every other wire in two copies, the listed rows asserted in
              each copy, the shared rows once, the copies differing on the block) and, with --solve,
              requires cvc5 to answer unsat; without --solve the step is counted as trusted. Unsat
              means no two satisfying assignments agree on the determined wires and differ on the
              block, since the rows used are a subset of the circuit.  A step may list constants:
              determined wires that the checker itself derives constant (their determining rows read
              only constants); their values are those of the certificate's witness, which must
              satisfy every row, and the query asserts them.
  bdd-alias   a bit group (bit rows checked, recomposition v = sum 2^k b_k with v determined and
              sum 2^k >= p): with --solve the checker rebuilds the integer lift of every other row and
              evaluates it, with its own BDD code, together with sum 2^k b_k >= p; the step needs
              the false BDD (every solution recomposes below p, so v determines the bits).
  bdd-other-root  a wire x with a row c2 x^2 + c1 x + c0 = 0 (c2, c1 constants, c0 determined),
              linked by equality rows to the value v of a bit group: with --solve, two copies sharing
              the determined wires, the recomposition row dropped, X + X' = -c1/c2 (mod p) and
              X != X' must give the false BDD.  Without --solve both kinds count as trusted.

The certificate is accepted when every wire ends determined, or, when it names targets, every
target does. Output: one JSON line.

Usage: check_uniqueness_cert.py [--exports DIR] [--solve] <certificate.json[.gz]>...

A certificate whose export is absent is reported as skipped. Exit status 1 if any is rejected.
"""
import gzip
import hashlib
import itertools
import json
import os
import sys

EXPORTS = None   # --exports DIR: where the export files named in a certificate live
SOLVE = False    # --solve: run cvc5 on every two-copy query the checker writes


def parse_rows(cert):
    p = int(cert["prime"])
    if "rows" in cert:
        rows = []
        for row in cert["rows"]:
            rows.append(tuple((int(c) % p, {int(k): int(v) % p for k, v in fm.items()}) for c, fm in row))
        return p, rows
    src = cert["source"]
    path = src["export"] if EXPORTS is None else os.path.join(EXPORTS, os.path.basename(src["export"]))
    raw = open(path, "rb").read()
    assert hashlib.sha256(raw).hexdigest() == src["sha256"], "export does not match the certificate"
    obj = json.loads(raw)
    rows = []
    for r in obj["rows"]:
        forms = []
        for key in ("l", "r", "o"):
            const, coeff = 0, {}
            for t in r[key]:
                w, c = int(t["wire"]), int(t["coefficient"]) % p
                if w == -1:
                    const = (const + c) % p
                else:
                    coeff[w] = (coeff.get(w, 0) + c) % p
            forms.append((const, {w: c for w, c in coeff.items() if c}))
        rows.append(tuple(forms))
    return p, rows


# polynomials: {sorted tuple of variables: coefficient}
def add(a, b, p):
    out = dict(a)
    for m, c in b.items():
        out[m] = (out.get(m, 0) + c) % p
    return {m: c for m, c in out.items() if c}


def mul(a, b, p):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(sorted(m1 + m2))
            out[m] = (out.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in out.items() if c}


def form_poly(form, p):
    const, coeff = form
    out = {(j,): c for j, c in coeff.items() if c}
    if const:
        out[()] = const
    return out


def jac_entry(row, j, p):
    (L, R, O) = row
    e = {}
    if j in L[1]:
        e = add(e, {m: c * L[1][j] % p for m, c in form_poly(R, p).items()}, p)
    if j in R[1]:
        e = add(e, {m: c * R[1][j] % p for m, c in form_poly(L, p).items()}, p)
    if j in O[1]:
        e = add(e, {(): (-O[1][j]) % p}, p)
    return e


def det(mat, p):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    out = {}
    for j in range(n):
        if not mat[0][j]:
            continue
        minor = [r[:j] + r[j + 1:] for r in mat[1:]]
        term = mul(mat[0][j], det(minor, p), p)
        if j % 2:
            term = {m: (-c) % p for m, c in term.items()}
        out = add(out, term, p)
    return out


def substitute_one(poly, one, p):
    if one is None:
        return poly
    out = {}
    for m, c in poly.items():
        m2 = tuple(v for v in m if v != one)
        out[m2] = (out.get(m2, 0) + c) % p
    return {m: c for m, c in out.items() if c}


def univ(poly, w):
    out = []
    for m, c in poly.items():
        assert all(v == w for v in m)
        k = len(m)
        while len(out) <= k:
            out.append(0)
        out[k] += c
    return out


def umul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return out


def fold_one(row, one, p):
    """Substitute the constant-one wire (a conditioned variable in gnark exports) by 1."""
    if one is None:
        return row
    out = []
    for const, coeff in row:
        c = dict(coeff)
        k = c.pop(one, 0)
        out.append(((const + k) % p, c))
    return tuple(out)


def smt_affine(form, name, p):
    const, coeff = form
    terms = [f"(ff.mul (as ff{c} F) {name(j)})" for j, c in sorted(coeff.items()) if c]
    if const or not terms:
        terms.append(f"(as ff{const % p} F)")
    return terms[0] if len(terms) == 1 else "(ff.add " + " ".join(terms) + ")"


def two_copy_query(p, rows, copied, shared, determined, block, consts=None):
    """SMT-LIB text: determined wires shared, every other wire in copies a and b; consts: values of
    determined wires that are the same in every solution."""
    used = set()
    for i in list(copied) + list(shared):
        used |= set(rows[i][0][1]) | set(rows[i][1][1]) | set(rows[i][2][1])
    used |= set(block)
    out = ["(set-logic QF_FF)", f"(define-sort F () (_ FiniteField {p}))"]
    for j in sorted(used):
        out += [f"(declare-const d{j} F)"] if j in determined else \
               [f"(declare-const a{j} F)", f"(declare-const b{j} F)"]
    if 0 in used and 0 in determined:     # the R1CS constant-one wire
        out.append("(assert (= d0 (as ff1 F)))")
    for j, v in sorted((consts or {}).items()):
        if j in used:
            out.append(f"(assert (= d{j} (as ff{v % p} F)))")

    def side(tag):
        return lambda j: f"d{j}" if j in determined else f"{tag}{j}"
    for tag, idx in (("a", copied), ("b", copied), ("a", shared)):
        nm = side(tag)
        for i in idx:
            L, R, O = rows[i]
            out.append(f"(assert (= (ff.mul {smt_affine(L, nm, p)} {smt_affine(R, nm, p)}) "
                       f"{smt_affine(O, nm, p)}))")
    diff = [f"(not (= a{j} b{j}))" for j in sorted(block)]
    out.append(f"(assert (or {' '.join(diff)}))" if len(diff) > 1 else f"(assert {diff[0]})")
    out.append("(check-sat)")
    return "\n".join(out) + "\n"


def cvc5_unsat(text, seconds=120):
    import subprocess
    import tempfile
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as fh:
        fh.write(text)
    try:
        r = subprocess.run(["cvc5", f"--tlimit={seconds * 1000}", fh.name], capture_output=True,
                           text=True, timeout=seconds + 30)
        return r.stdout.strip().split("\n")[0] == "unsat"
    finally:
        os.unlink(fh.name)


# ---- integer-lift replay for the bdd-alias and bdd-other-root steps (written for this checker) ----
#
# Each wire of the replayed query gets an integer window fixed in advance from the rows (bit rows
# give {0, 1}; a row c*w = e with c = +-1 gives w the interval of c*e when narrower than p); a wire
# is then represented by its integer in that window, and a row vanishing mod p is an integer
# equation f = k p with k bounded by intervals.  Values are two's-complement vectors of BDD nodes
# over the free bits.  For every real solution each computed vector equals the integer
# representative, so the conjunction of the row constraints contains every real solution's bits:
# false means unsat.  Rows the rules do not cover, or too wide for the vectors, are left out.

class _Nodes:
    def __init__(self):
        self.t = [None, None]            # 0 = false, 1 = true; i >= 2: (var, low, high)
        self.ix = {}
        self.memo = {}

    def node(self, v, lo, hi):
        if lo == hi:
            return lo
        k = (v, lo, hi)
        if k not in self.ix:
            self.ix[k] = len(self.t)
            self.t.append(k)
        return self.ix[k]

    def top(self, f):
        return self.t[f][0] if f > 1 else float("inf")

    def apply(self, op, f, g):
        """op in 'and', 'or', 'xor' on two BDDs."""
        if op == "and":
            if f == 0 or g == 0:
                return 0
            if f == 1:
                return g
            if g == 1 or f == g:
                return f
        elif op == "or":
            if f == 1 or g == 1:
                return 1
            if f == 0:
                return g
            if g == 0 or f == g:
                return f
        else:
            if f == g:
                return 0
            if f == 0:
                return g
            if g == 0:
                return f
        if f > g:
            f, g = g, f
        k = (op, f, g)
        if k in self.memo:
            return self.memo[k]
        v = min(self.top(f), self.top(g))
        fl, fh = (self.t[f][1], self.t[f][2]) if self.top(f) == v else (f, f)
        gl, gh = (self.t[g][1], self.t[g][2]) if self.top(g) == v else (g, g)
        r = self.node(v, self.apply(op, fl, gl), self.apply(op, fh, gh))
        self.memo[k] = r
        return r

    def neg(self, f):
        return self.apply("xor", f, 1)


def _replay(p, rows, use, free, var_of, query, wide):
    """Evaluate rows[use] over the free bits; query(Z, vals, W) adds the query BDD. True iff unsat."""
    Z = _Nodes()
    W = wide
    cap = 1 << (W - 3)
    s = lambda c: (c % p) - p if c % p > p // 2 else c % p
    form = lambda f: (s(f[0]), {j: s(c) for j, c in f[1].items() if c % p})

    def const(v):
        v %= 1 << W
        return [(v >> i) & 1 for i in range(W)]

    def vadd(a, b):
        out, c = [], 0
        for x, y in zip(a, b):
            xy = Z.apply("xor", x, y)
            out.append(Z.apply("xor", xy, c))
            c = Z.apply("or", Z.apply("and", x, y), Z.apply("and", c, xy))
        return out

    def vneg(a):
        return vadd([Z.neg(x) for x in a], const(1))

    def vmul_const(k, a):
        acc, sign, k = const(0), k < 0, abs(k)
        sh = 0
        while k:
            if k & 1:
                acc = vadd(acc, [0] * sh + a[: W - sh])
            k >>= 1
            sh += 1
        return vneg(acc) if sign else acc

    def veq(a, v):
        r = 1
        for x, c in zip(a, const(v)):
            r = Z.apply("and", r, x if c else Z.neg(x))
        return r

    # windows, fixed from the rows before evaluation
    win = {j: (0, 1) for j in free}
    for (L, R, O) in (rows[i] for i in use):
        vs = set(L[1]) | set(R[1]) | set(O[1])
        if len(vs) == 1 and not O[1] and not O[0] % p and set(L[1]) == set(R[1]) == vs:
            b = next(iter(vs))
            rts = sorted((-f[0] * pow(f[1][b], -1, p)) % p for f in (L, R))
            if rts == [0, 1]:
                win[b] = (0, 1)

    def ival(t):
        lo = hi = t[0]
        for j, a in t[1].items():
            l, u = win.get(j, (0, p - 1))
            lo, hi = lo + min(a * l, a * u), hi + max(a * l, a * u)
        return lo, hi

    def absb(t):
        return abs(t[0]) + sum(abs(a) * max(abs(x) for x in win.get(j, (0, p - 1))) for j, a in t[1].items())

    def rowiv(L, R, O):
        if (L[1] or L[0]) and (R[1] or R[0]):
            a, b = ival(L), ival(R)
            pr = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
            lr = (min(pr), max(pr))
        else:
            lr = (0, 0)
        o = ival(O)
        return lr[0] - o[1], lr[1] - o[0]

    grew = True
    while grew:                          # windows of definitional rows, to a fixpoint
        grew = False
        for (L0, R0, O0) in (rows[i] for i in use):
            L, R, O = form(L0), form(R0), form(O0)
            for w, c in O[1].items():
                if c not in (1, -1) or w in L[1] or w in R[1] or w in free:
                    continue
                oth = (set(L[1]) | set(R[1]) | set(O[1])) - {w}
                if not all(j in win for j in oth):
                    continue
                Or = (O[0], {j: a for j, a in O[1].items() if j != w})
                saved = win.pop(w, None)
                win[w] = (0, 0)
                lo, hi = rowiv(L, R, Or)
                del win[w]
                cand = (lo, hi) if c == 1 else (-hi, -lo)
                if saved is not None and saved[1] - saved[0] <= cand[1] - cand[0]:
                    win[w] = saved
                    continue
                if cand[1] - cand[0] < p:
                    win[w] = cand
                    grew = True
                elif saved is not None:
                    win[w] = saved

    vals = {j: [Z.node(var_of[j], 0, 1)] + [0] * (W - 1) for j in free}

    def lin(t):
        acc = const(t[0])
        for j, a in t[1].items():
            if win.get(j) == (0, 1):
                acc = vadd(acc, [Z.apply("and", vals[j][0], x) for x in const(a)])
            else:
                acc = vadd(acc, vmul_const(a, vals[j]))
        return acc

    def factor_bit(t):
        """t = c0 + c1 * b with b a computed 0/1 wire: (c0, c1, node of b)."""
        if len(t[1]) == 1:
            (j, a), = t[1].items()
            if win.get(j) == (0, 1) and j in vals:
                return t[0], a, vals[j][0]
        return None

    def prod(L, R):
        if not (L[1] or L[0]) or not (R[1] or R[0]):
            return const(0)
        if not L[1]:
            return vmul_const(L[0], lin(R))
        if not R[1]:
            return vmul_const(R[0], lin(L))
        for A, Bf in ((L, R), (R, L)):
            fb = factor_bit(Bf)
            if fb:
                c0, c1, b = fb
                la = lin(A)
                return vadd(vmul_const(c0, la), [Z.apply("and", b, x) for x in vmul_const(c1, la)])
        return None

    cons = 1
    left = list(use)
    moved = True
    while left and moved:
        moved = False
        nxt = []
        for i in left:
            L, R, O = (form(f) for f in rows[i])
            lo, hi = rowiv(L, R, O)
            k0, k1 = -((-lo) // p), hi // p
            if 2 * (absb(L) * absb(R) + absb(O) + 2 * absb(L) + 2 * absb(R)) >= cap or \
                    max(abs(k0), abs(k1)) * p >= cap:
                continue                                  # too wide: left out
            sup = set(L[1]) | set(R[1]) | set(O[1])
            unk = sup - set(vals)
            if not unk:
                lr = prod(L, R)
                if lr is None:
                    nxt.append(i)
                    continue
                f = vadd(lr, vneg(lin(O)))
                c = 0
                for k in range(k0, k1 + 1):
                    c = Z.apply("or", c, veq(f, k * p))
                cons = Z.apply("and", cons, c)
                moved = True
                continue
            if len(unk) == 1:
                w = next(iter(unk))
                if w in O[1] and O[1][w] in (1, -1) and w not in L[1] and w not in R[1] and k0 == 0 == k1:
                    lr = prod(L, R)
                    if lr is not None:
                        e = vadd(lr, vneg(lin((O[0], {j: a for j, a in O[1].items() if j != w}))))
                        vals[w] = e if O[1][w] == 1 else vneg(e)
                        moved = True
                        continue
            isb = lambda j: j in win and 0 <= win[j][0] and win[j][1] <= 1
            if not L[1] and not R[1] and O[0] == 0 and k0 == 0 == k1 and all(isb(j) for j in unk):
                vs = [j for j in O[1] if j in vals and not isb(j) and O[1][j] in (1, -1)]
                if len(vs) == 1:
                    v = vs[0]
                    wts = {j: -O[1][j] * O[1][v] for j in O[1] if j != v}   # weights of the symmetric lift
                    if all(isb(j) and x > 0 and x & (x - 1) == 0 for j, x in wts.items()) \
                            and len(set(wts.values())) == len(wts) and sum(wts.values()) < p:
                        n = max(wts.values()).bit_length()
                        a = vals[v]
                        ok = Z.neg(a[-1])                          # v >= 0
                        for e in range(n, W):
                            ok = Z.apply("and", ok, Z.neg(a[e]))   # v < 2^n
                        pos = {x.bit_length() - 1: j for j, x in wts.items()}
                        for e in range(n):
                            if e not in pos:
                                ok = Z.apply("and", ok, Z.neg(a[e]))
                            elif pos[e] in vals:
                                ok = Z.apply("and", ok, Z.neg(Z.apply("xor", a[e], vals[pos[e]][0])))
                            else:
                                vals[pos[e]] = [a[e]] + [0] * (W - 1)
                        cons = Z.apply("and", cons, ok)
                        moved = True
                        continue
            nxt.append(i)
        left = nxt
        if cons == 0:
            return True
    ops = {"add": vadd, "eq": veq, "const": const, "neg": vneg}
    cons = Z.apply("and", cons, query(Z, vals, W, ops))
    return cons == 0


def _bits_vec(vals, group, W):
    v = [0] * W
    for k, b in group:
        v[k] = vals[b][0]
    return v


def _replay_alias(p, rows, st, group):
    use = [i for i in range(len(rows)) if i != st["recomposition_row"]]
    var_of = {b: n for n, (_, b) in enumerate(sorted(group))}
    W = p.bit_length() + 8

    def q(Z, vals, W, ops):                       # sum 2^k b_k >= p
        d = ops["add"](_bits_vec(vals, group, W), ops["const"](-p))
        return Z.neg(d[-1])
    return _replay(p, rows, use, [b for _, b in group], var_of, q, W)


def _replay_other_root(p, rows, st, group, shared, link):
    n = 1 + max([j for r in rows for f in r for j in f[1]] + list(shared))
    ren = lambda j: j if j in shared else j + n
    both = list(rows) + [tuple((c, {ren(j): a for j, a in co.items()}) for c, co in r) for r in rows]
    ri = st["recomposition_row"]
    use = [i for i in range(len(both)) if i not in (ri, ri + len(rows))]
    g2 = [(k, ren(b)) for k, b in group]
    assert not {b for _, b in group} & set(shared), "group bits are shared"
    var_of = {}
    for m, ((_, a), (_, b)) in enumerate(zip(sorted(group), sorted(g2))):
        var_of[a], var_of[b] = 2 * m, 2 * m + 1
    W = p.bit_length() + 8

    def q(Z, vals, W, ops):                       # X + X' = link (mod p), X != X'
        X, Y = _bits_vec(vals, group, W), _bits_vec(vals, g2, W)
        s = ops["add"](X, Y)
        ok = 0
        top = max(k for k, _ in group) + 2
        for m in range((1 << top) // p + 2):
            ok = Z.apply("or", ok, ops["eq"](s, link + m * p))
        diff = 0
        for a, b in zip(X, Y):
            diff = Z.apply("or", diff, Z.apply("xor", a, b))
        return Z.apply("and", ok, diff)
    return _replay(p, both, use, [b for _, b in group] + [b for _, b in g2], var_of, q, W)


def _check_group(rows, p, st, determined, one, support):
    """Bit rows and recomposition row of a bdd step; returns (value wire, [(k, bit)])."""
    bits = st["bits"]
    for b, i in zip(bits, st["bit_rows"]):
        L, R, O = rows[i]
        assert not O[1] and not O[0] % p and set(L[1]) == set(R[1]) == {b}, f"bit row {i} not b(b-1)"
        rts = sorted((-f[0] * pow(f[1][b], -1, p)) % p for f in (L, R))
        assert rts == [0, 1], f"bit row {i} roots {rts}"
    L, R, O = rows[st["recomposition_row"]]
    assert not L[1] and not R[1] and not (L[0] * R[0]) % p and not O[0] % p, "recomposition row not linear"
    vs = set(O[1]) - set(bits)
    assert len(vs) == 1, "recomposition row: one value wire"
    v = vs.pop()
    u = O[1][v]
    ks = st["exponents"]
    assert len(ks) == len(bits) and len(set(ks)) == len(ks)
    for b, k in zip(bits, ks):
        assert (O[1].get(b, 0) + u * (1 << k)) % p == 0, f"bit {b}: weight is not 2^{k}"
    return v, list(zip(ks, bits))


def _upoly_mod(a, b, p):
    a = list(a)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        for i, x in enumerate(b):
            a[s + i] = (a[s + i] - c * x) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def _no_root_mod_p(coeffs, p):
    """True iff the univariate polynomial (coefficients lowest degree first, degree >= 1) has no root
    in F_p, i.e. gcd(g, v^p - v) is constant: v^p mod g by repeated squaring, then Euclid."""
    g = list(coeffs)
    while g and g[-1] == 0:
        g.pop()
    if len(g) < 2:
        return False
    def mulmod(x, y):
        out = [0] * (len(x) + len(y) - 1) if x and y else []
        for i, u in enumerate(x):
            for j, w in enumerate(y):
                out[i + j] = (out[i + j] + u * w) % p
        while out and out[-1] == 0:
            out.pop()
        return _upoly_mod(out, g, p)
    r, base, e = [1], _upoly_mod([0, 1], g, p), p
    while e:
        if e & 1:
            r = mulmod(r, base)
        base = mulmod(base, base)
        e >>= 1
    h = r + [0] * max(0, 2 - len(r))
    h[1] = (h[1] - 1) % p
    while h and h[-1] == 0:
        h.pop()
    a, b = g, h
    while b:
        a, b = b, _upoly_mod(a, b, p)
    return len(a) == 1


_FIELD_OK = {}


def _check_fp_root(ref, D1, rows, one, p, cols):
    """An F_p-root refutation of det = 0: g = q_0 det + sum_i q_i f_i over rows of the circuit (either
    sign of det: row order may flip it), and g has no zero over F_p: a nonzero constant, a univariate
    polynomial coprime to v^p - v, or alpha m^2 + beta with m a monomial and -beta/alpha a non-residue."""
    if p not in _FIELD_OK:
        _FIELD_OK[p] = _prime_certified(p)
    assert _FIELD_OK[p], "fp-root: field prime without a primality certificate"
    parse = lambda ser: {tuple(sorted(int(j) for j in m)): int(c) % p for m, c in ser if int(c) % p}
    g = parse(ref["g"])
    cof = [parse(q) for q in ref["cofactors"]]
    polys = [D1]
    for i in ref["rows"]:
        L, R, O = rows[int(i)]
        P = add(mul(form_poly(L, p), form_poly(R, p), p), {m: (-c) % p for m, c in form_poly(O, p).items()}, p)
        polys.append(substitute_one(P, one, p))
    assert len(cof) == len(polys), f"block {cols[:4]}: cofactor count"
    combos = []
    for sign in (1, p - 1):
        tot = mul(cof[0], {m: c * sign % p for m, c in D1.items()}, p)
        for q, P in zip(cof[1:], polys[1:]):
            tot = add(tot, mul(q, P, p), p)
        combos.append(tot)
    assert g and g in combos, f"block {cols[:4]}: F_p-root identity fails"
    form = ref["form"]
    if form == "unit":
        assert all(m == () for m in g)
    elif form == "univariate":
        v = int(ref["variable"])
        assert all(set(m) <= {v} for m in g), f"block {cols[:4]}: not univariate"
        deg = max(len(m) for m in g)
        coeffs = [0] * (deg + 1)
        for m, c in g.items():
            coeffs[len(m)] = c
        assert _no_root_mod_p(coeffs, p), f"block {cols[:4]}: root over F_p"
    elif form == "square":
        alpha, beta = int(ref["alpha"]) % p, int(ref["beta"]) % p
        half = tuple(sorted(int(j) for j in ref["half"]))
        assert half and alpha and beta and p % 2 == 1
        assert g == {tuple(sorted(half + half)): alpha, (): beta}, f"block {cols[:4]}: not alpha m^2 + beta"
        assert pow(-beta * pow(alpha, -1, p) % p, (p - 1) // 2, p) == p - 1, f"block {cols[:4]}: residue"
    else:
        raise AssertionError(f"block {cols[:4]}: unknown F_p-root form {form}")


# ---- group-law steps (Montgomery curves B y^2 = x^3 + A x^2 + x) ----------------------------------

def _mont_add(P1, P2, A, B, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    (x1, y1), (x2, y2) = P1, P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) * pow(2 * B * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def _mont_mul(k, P0, A, B, p):
    R, Q = None, P0
    while k:
        if k & 1:
            R = _mont_add(R, Q, A, B, p)
        Q = _mont_add(Q, Q, A, B, p)
        k >>= 1
    return R


def _trial_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    q = 3
    while q * q <= n:
        if n % q == 0:
            return False
        q += 2
    return True


def _pocklington_ok(n, c, depth=0):
    """Nested Pocklington certificate: n - 1 = F R with F^2 > n, F's prime factors q (each certified in
    turn, or below 2^40 by trial division) and bases a_q with a_q^(n-1) = 1 and
    gcd(a_q^((n-1)/q) - 1, n) = 1 (Pocklington-Lehmer); then n is prime."""
    import math
    assert depth < 20 and int(c["n"]) == n
    if n < (1 << 40):
        return _trial_prime(n)
    F = 1
    for fq in c["factors"]:
        q, e, a = int(fq["q"]), int(fq["e"]), int(fq["a"]) % n
        if q < 2 or e < 1 or (n - 1) % (q ** e) or not _pocklington_ok(q, fq["cert"], depth + 1):
            return False
        if pow(a, n - 1, n) != 1 or math.gcd(pow(a, (n - 1) // q, n) - 1, n) != 1:
            return False
        F *= q ** e
    return (n - 1) % F == 0 and F * F > n


def _prime_certified(n, hdr_cert=None):
    if n < (1 << 40):
        return _trial_prime(n)
    certs = [hdr_cert] if hdr_cert else []
    known = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "prime-certificates.json")
    if os.path.exists(known):
        certs += list(json.load(open(known)).values())
    return any(c and int(c["n"]) == n and _pocklington_ok(n, c) for c in certs)


def _probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    for q in small:
        if n % q == 0:
            return n == q
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rowpoly(row, p):
    L, R, O = row
    return add(mul(form_poly(L, p), form_poly(R, p), p), {m: (-c) % p for m, c in form_poly(O, p).items()}, p)


def _mk(terms, p):
    out = {}
    for c, m in terms:
        m = tuple(sorted(m))
        out[m] = (out.get(m, 0) + c) % p
    return {m: c for m, c in out.items() if c}


def _proportional(P1, P2, p):
    if not P1 or set(P1) != set(P2):
        return False
    m0 = next(iter(P2))
    c = P1[m0] * pow(P2[m0], -1, p) % p
    return all(P1[m] == c * P2[m] % p for m in P2)


class _EC:
    """State of the group-law steps: equality classes, labels (base, lo, hi, value or None): at every
    solution the point is [k] base with lo <= k <= hi and k not divisible by the base's order."""

    def __init__(self, hdr, rows, p):
        self.A, self.B, self.l = int(hdr["A"]) % p, int(hdr["B"]) % p, int(hdr["order"])
        assert self.B and (self.A * self.A - 4) % p and p % 2 == 1 and self.l % 2 == 1 and self.l > 4, \
            "ec: singular curve or order"
        assert _prime_certified(self.l, hdr.get("order_certificate")), "ec: order without a primality certificate"
        assert _prime_certified(p), "ec: field prime without a primality certificate"
        self.p, self.rows = p, rows
        self.polys = [_rowpoly(r, p) for r in rows]
        self.par = {}
        for Q in self.polys:            # equality rows c (u - v)
            if len(Q) == 2 and all(len(m) == 1 for m in Q):
                (u,), (v,) = sorted(Q)
                if (Q[(u,)] + Q[(v,)]) % p == 0:
                    self.union(u, v)
        self.labels, self.bases = {}, []
        # wires with a bit row w^2 - w, and the equality classes holding one (equal values)
        self.bitclass = set()
        for Q in self.polys:
            ws = {j for m in Q for j in m}
            if len(ws) == 1:
                (w,) = ws
                if _proportional(Q, _mk([(1, (w, w)), (-1, (w,))], p), p):
                    self.bitclass.add(self.find(w))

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

    def key(self, pt):
        return self.find(int(pt[0])), self.find(int(pt[1]))

    def rows_match(self, idx, pats, what):
        assert len(idx) == len(pats), f"{what}: row count"
        for i, Q in zip(idx, pats):
            assert _proportional(self.polys[int(i)], Q, self.p), f"{what}: row {i} is not the pattern"

    def label(self, pt, what):
        k = self.key(pt)
        assert k in self.labels, f"{what}: point {pt} has no label"
        return self.labels[k]


def _ec_step(st, ec, determined, const, wit):
    p, A, B, l = ec.p, ec.A, ec.B, ec.l
    kind = st["kind"]
    if kind == "ec-base":
        x, y = (int(w) for w in st["point"])
        assert wit is not None and x in const and y in const, "ec-base: point not derived constant"
        P0 = (wit[x], wit[y])
        assert (B * P0[1] ** 2 - P0[0] ** 3 - A * P0[0] ** 2 - P0[0]) % p == 0, "ec-base: not on the curve"
        assert _mont_mul(l, P0, A, B, p) is None, "ec-base: [order] P is not O"
        ec.bases.append(P0)
        ec.labels[ec.key(st["point"])] = (len(ec.bases) - 1, 1, 1, P0)
        return
    if kind == "ec-dbl":
        x1, y1 = (int(w) for w in st["in"])
        sq, lam = int(st["sq"]), int(st["lam"])
        x3, y3 = (int(w) for w in st["out"])
        ec.rows_match(st["rows"], [_mk([(1, (sq,)), (-1, (x1, x1))], p),
                                   _mk([(2 * B, (y1, lam)), (-3, (sq,)), (-2 * A, (x1,)), (-1, ())], p),
                                   _mk([(B, (lam, lam)), (-A, ()), (-2, (x1,)), (-1, (x3,))], p),
                                   _mk([(1, (lam, x1)), (-1, (lam, x3)), (-1, (y1,)), (-1, (y3,))], p)], "ec-dbl")
        b, lo, hi, v = ec.label(st["in"], "ec-dbl")
        # y1 != 0 at every solution (a point of odd order is not 2-torsion): the rows give 2 P
        ec.labels[ec.key(st["out"])] = (b, 2 * lo, 2 * hi, _mont_add(v, v, A, B, p) if v else None)
        if st.get("join"):
            # sq by its row (coefficient 1), lambda by 2 B y1 lambda = 3 sq + 2 A x1 + 1 with y1 != 0,
            # then x3 and y3 by their rows (coefficient -1)
            assert {x1, y1} <= determined, "ec-dbl: input not determined"
            determined |= {sq, lam, x3, y3}
            if wit is not None and {x1, y1} <= const:
                const |= {sq, lam, x3, y3}
        return
    if kind == "ec-select":
        bits = [int(w) for w in st["bits"]]
        cs = [int(w) for w in st["constants"]]
        assert wit is not None and set(cs) <= const, "ec-select: constants not derived constant"
        for b in bits:
            assert ec.find(b) in ec.bitclass, f"ec-select: wire {b} is not equal to a wire with a bit row"
        cand = []
        for c in st["candidates"]:
            b0, lo, hi, v = ec.label(c, "ec-select")
            assert lo == hi and v is not None, "ec-select: candidate is not a constant multiple"
            cand.append((b0, lo, v))
        assert len({c[0] for c in cand}) == 1, "ec-select: candidates on different bases"
        pt = [int(w) for w in st["point"]]
        sub = [ec.polys[int(i)] for i in st["rows"]]
        ks = []
        for assign in itertools.product((0, 1), repeat=len(bits)):
            vals = {j: wit[j] for j in cs}
            vals.update(zip(bits, assign))
            progress = True
            while progress and not all(w in vals for w in pt):
                progress = False
                for Q in sub:
                    unk = {j for m in Q for j in m if j not in vals}
                    if len(unk) != 1:
                        continue
                    (w,) = unk
                    if any(m.count(w) > 1 for m in Q):
                        continue
                    coef = rest = 0
                    for m, c in Q.items():
                        t = c
                        for j in m:
                            if j != w:
                                t = t * vals[j] % p
                        if w in m:
                            coef = (coef + t) % p
                        else:
                            rest = (rest + t) % p
                    if coef:
                        vals[w] = (-rest) * pow(coef, -1, p) % p
                        progress = True
            assert all(w in vals for w in pt), "ec-select: the rows do not determine the point"
            hit = [c for c in cand if c[2] == (vals[pt[0]], vals[pt[1]])]
            assert hit, "ec-select: a selection is not among the candidates"
            ks.append(hit[0][1])
        ec.labels[ec.key(pt)] = (cand[0][0], min(ks), max(ks), None)
        return
    if kind == "ec-add":
        x1, y1 = (int(w) for w in st["in1"])
        x2, y2 = (int(w) for w in st["in2"])
        lam = int(st["lam"])
        x3, y3 = (int(w) for w in st["out"])
        ec.rows_match(st["rows"], [_mk([(1, (lam, x2)), (-1, (lam, x1)), (-1, (y2,)), (1, (y1,))], p),
                                   _mk([(B, (lam, lam)), (-A, ()), (-1, (x1,)), (-1, (x2,)), (-1, (x3,))], p),
                                   _mk([(1, (lam, x1)), (-1, (lam, x3)), (-1, (y1,)), (-1, (y3,))], p)], "ec-add")
        b1, lo1, hi1, v1 = ec.label(st["in1"], "ec-add")
        b2, lo2, hi2, v2 = ec.label(st["in2"], "ec-add")
        assert b1 == b2, "ec-add: inputs on different bases"
        # no k1 - k2 in [lo1 - hi2, hi1 - lo2] divisible by l: P1 != P2; P1 = -P2 would give y1 = 0
        lo, hi = lo1 - hi2, hi1 - lo2
        assert lo // l == hi // l and lo % l != 0, "ec-add: k1 - k2 may be divisible by the order"
        ec.labels[ec.key(st["out"])] = (b1, lo1 + lo2, hi1 + hi2,
                                        _mont_add(v1, v2, A, B, p) if v1 and v2 else None)
        if st.get("join"):
            # lambda (x2 - x1) = y2 - y1 with x2 - x1 != 0 at every solution; then x3 and y3 by
            # their rows, each linear in it with coefficient -1
            assert {x1, y1, x2, y2} <= determined, "ec-add: inputs not determined"
            determined |= {lam, x3, y3}
            if wit is not None and {x1, y1, x2, y2} <= const:
                const |= {lam, x3, y3}
        return
    if kind == "ec-m2e":
        x, y = (int(w) for w in st["in"])
        u, v = (int(w) for w in st["out"])
        ec.rows_match(st["rows"], [_mk([(1, (u, y)), (-1, (x,))], p),
                                   _mk([(1, (v, x)), (1, (v,)), (-1, (x,)), (1, ())], p)], "ec-m2e")
        ec.label(st["in"], "ec-m2e")  # odd order: y != 0 (order 2) and x != -1 (order 4)
        assert st.get("join") and {x, y} <= determined, "ec-m2e: input not determined"
        determined |= {u, v}
        if wit is not None and {x, y} <= const:
            const |= {u, v}
        return
    raise AssertionError(f"unknown step {kind}")


def check(cert):
    p, rows = parse_rows(cert)
    one = cert.get("one")
    rows = [fold_one(r, one, p) for r in rows]
    support = lambda r: set(r[0][1]) | set(r[1][1]) | set(r[2][1])
    determined = set(cert["fixed"])
    refs = {tuple(r["columns"]): r for r in cert["refutations"]}
    trusted = 0
    euclid = 0
    fp_roots = 0
    solved = 0
    # constants: a determined wire whose determining rows read only constants has one value in every
    # solution, the value of any solution; the certificate's witness must satisfy every row
    wit = None
    const = set()
    if "witness" in cert:
        wit = [int(x) % p for x in cert["witness"]]
        ev = lambda f: (f[0] + sum(c * wit[j] for j, c in f[1].items())) % p
        for i, (L, R, O) in enumerate(rows):
            assert (ev(L) * ev(R) - ev(O)) % p == 0, f"the witness violates row {i}"
        const = {one} if one is not None else set()     # only the declared constant-one wire
    ec = _EC(cert["ec"], rows, p) if "ec" in cert else None
    for st in cert["steps"]:
        if st["kind"].startswith("ec-"):
            assert ec is not None, "group-law step without curve header"
            _ec_step(st, ec, determined, const, wit)
            continue
        if st["kind"] == "two-copy":
            block = set(st["block"])
            assert all(0 <= i < len(rows) for i in st["rows"] + st["shared_rows"]), "row index out of range"
            for i in st["shared_rows"]:
                sup = support(rows[i]) - ({one} if one is not None else set())
                assert sup <= determined, f"shared row {i} uses an undetermined wire"
            assert not block & determined, "two-copy block already determined"
            cs = set(st.get("constants", []))
            assert cs <= const, "two-copy step asserts a wire not derived constant"
            read = set().union(*(support(rows[i]) for i in st["rows"] + st["shared_rows"])) & determined
            q = two_copy_query(p, rows, st["rows"], st["shared_rows"], determined, block,
                               {j: wit[j] for j in cs})
            if wit is not None and read <= const:
                const |= block
            if SOLVE:
                assert cvc5_unsat(q), f"two-copy block {sorted(block)[:4]}: cvc5 does not answer unsat"
                solved += 1
            else:
                trusted += 1
            determined |= block
            continue
        if st["kind"] == "bdd-alias":
            v, group = _check_group(rows, p, st, determined, one, support)
            assert v in determined or v == one, "bdd-alias: the recomposed value is not determined"
            assert sum(1 << k for k, _ in group) >= p, "bdd-alias on a group below p (a bits step)"
            if SOLVE:
                assert _replay_alias(p, rows, st, group), "bdd-alias: the replay is not unsat"
                solved += 1
            else:
                trusted += 1
            determined |= set(st["bits"])
            continue
        if st["kind"] == "bdd-other-root":
            v, group = _check_group(rows, p, st, determined, one, support)
            x, block = st["wire"], set(st["block"])
            L, R, O = rows[st["quadratic_row"]]
            assert set(L[1]) == {x} == set(R[1]), "quadratic row is not in its wire"
            assert set(O[1]) - {x} <= determined | {one}, "quadratic row: c0 uses an undetermined wire"
            c2 = L[1][x] * R[1][x] % p
            c1 = (L[1][x] * R[0] + L[0] * R[1][x] - O[1].get(x, 0)) % p
            assert c2, "quadratic row has no square term"
            link = (-c1) * pow(c2, -1, p) % p
            assert link == int(st["link"]) % p, "link differs from -c1/c2"
            par = {}

            def fnd(a):
                while par.get(a, a) != a:
                    a = par[a]
                return a
            for i in st["equality_rows"]:
                (L2, R2, O2) = rows[i]
                assert not L2[1] and not R2[1] and not (L2[0] * R2[0]) % p and not O2[0] % p \
                    and len(O2[1]) == 2 and sum(O2[1].values()) % p == 0, f"row {i} is not an equality"
                a, b = O2[1]
                par[fnd(a)] = fnd(b)
            assert fnd(x) == fnd(v) and all(fnd(j) == fnd(x) for j in block), "block not linked to x and v"
            assert not block & determined, "other-root block already determined"
            if SOLVE:
                shared = set(determined) | ({one} if one is not None else set())
                assert _replay_other_root(p, rows, st, group, shared, link), "bdd-other-root: replay is not unsat"
                solved += 1
            else:
                trusted += 1
            determined |= block
            continue
        if st["kind"] == "block":
            cols = st["columns"]
            own = set(cols)
            assert len(st["rows"]) == len(cols) == len(own) == len(set(st["rows"])), \
                f"block {cols[:4]}: not square (rows {len(st['rows'])}, columns {len(cols)})"
            for i in st["rows"]:
                sup = support(rows[i]) - ({one} if one is not None else set())
                assert sup <= determined | own, f"row {i} uses an undetermined wire"
                assert not (set(rows[i][0][1]) & own and set(rows[i][1][1]) & own), f"row {i} not linear"
            D = det([[jac_entry(rows[i], c, p) for c in cols] for i in st["rows"]], p)
            D1 = substitute_one(D, one, p)
            if all(m == () for m in D1):
                assert D1.get((), 0) % p, f"block {cols[:4]}: zero determinant"
            else:
                ref = refs.get(tuple(cols))
                assert ref is not None, f"block {cols[:4]}: non-constant determinant without refutation"
                if ref["type"] == "euclid":
                    w = ref["variable"]
                    f = univ(substitute_one(add(mul(form_poly(rows[st["rows"][0]][0], p),
                                                    form_poly(rows[st["rows"][0]][1], p), p),
                                                {m: (-c) % p for m, c in form_poly(rows[st["rows"][0]][2], p).items()}, p),
                                            one, p), w)
                    d = univ(D1, w)
                    A = [int(x) for x in ref["A"]]
                    B = [int(x) for x in ref["B"]]
                    lhs = umul(A, f, p)
                    rhs = umul(B, d, p)
                    tot = [((lhs[i] if i < len(lhs) else 0) + (rhs[i] if i < len(rhs) else 0)) % p
                           for i in range(max(len(lhs), len(rhs)))]
                    while tot and tot[-1] == 0:
                        tot.pop()
                    assert tot == [1], f"block {cols}: Euclid identity fails"
                    euclid += 1
                elif ref["type"] == "fp-root":
                    _check_fp_root(ref, D1, rows, one, p, cols)
                    fp_roots += 1
                else:
                    trusted += 1
            if wit is not None and set().union(*(support(rows[i]) for i in st["rows"])) - own <= const:
                const |= own
            determined |= own
        else:
            bits = st["bits"]
            for b, i in zip(bits, st["bit_rows"]):
                (L, R, O) = rows[i]
                Lp, Rp = substitute_one(form_poly(L, p), one, p), substitute_one(form_poly(R, p), one, p)
                Op = substitute_one(form_poly(O, p), one, p)
                assert not Op, f"bit row {i} has a right-hand side"
                roots = []
                for fp in (Lp, Rp):
                    assert set(fp) <= {(b,), ()} and fp.get((b,)), f"bit row {i} not b(b-1)"
                    roots.append((-fp.get((), 0) * pow(fp[(b,)], -1, p)) % p)
                assert sorted(roots) == [0, 1], f"bit row {i} roots {roots}"
            (L, R, O) = rows[st["recomposition_row"]]
            assert not (L[1] and R[1]), "recomposition row not linear"
            side, fac = (L, R[0]) if L[1] else (R, L[0])
            lin = {}
            for j, c in side[1].items():
                lin[j] = (lin.get(j, 0) + c * fac) % p
            for j, c in O[1].items():
                lin[j] = (lin.get(j, 0) - c) % p
            lin = {j: c for j, c in lin.items() if c}
            others = set(lin) - set(bits) - ({one} if one is not None else set())
            assert others <= determined, "recomposition row uses an undetermined wire"
            ok = False
            for base in bits:
                u = lin[base]
                ks = []
                for b in bits:
                    q = lin.get(b, 0) * pow(u, -1, p) % p
                    k = q.bit_length() - 1
                    if q == 0 or q != 1 << k:
                        ks = None
                        break
                    ks.append(k)
                if ks and len(set(ks)) == len(ks) and sum(1 << (k - min(ks)) for k in ks) < p:
                    ok = True
                    break
            assert ok, "recomposition is not an injective power-of-two sum"
            if wit is not None and support(rows[st["recomposition_row"]]) - set(bits) <= const:
                const |= set(bits)
            determined |= set(bits)
    n = cert["wires"]
    every = set(range(n)) - ({one} if one is not None else set())
    if "rows" in cert:            # circom forms fold wire 0 into the constants
        every -= {0} - set(cert["fixed"])
    if "targets" in cert:
        every = set(cert["targets"])
    missing = every - determined
    out = {"relation": cert["relation"], "accepted": not missing, "undetermined": len(missing),
           "steps": len(cert["steps"]), "euclid_refutations": euclid, "fp_root_refutations": fp_roots,
           "trusted_cvc5": trusted}
    if "targets" in cert:
        out.update(targets=len(cert["targets"]), two_copy_solved=solved)
    return out


if __name__ == "__main__":
    args = sys.argv[1:]
    while args and args[0] in ("--exports", "--solve"):
        if args[0] == "--exports":
            EXPORTS = args[1]
            args = args[2:]
        else:
            SOLVE = True
            args = args[1:]
    rejected = 0
    for name in args:
        opener = gzip.open if name.endswith(".gz") else open
        try:
            out = check(json.load(opener(name, "rt")))
        except FileNotFoundError as exc:      # a scale certificate whose export is not present
            out = {"certificate": name, "accepted": None,
                   "skipped": f"export {exc.filename} not found; regenerate it and pass --exports DIR"}
        except AssertionError as exc:
            out = {"certificate": name, "accepted": False, "error": str(exc)}
        rejected += out["accepted"] is False
        print(json.dumps(out), flush=True)
    sys.exit(1 if rejected else 0)
