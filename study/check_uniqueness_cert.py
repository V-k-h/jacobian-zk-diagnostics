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
              block, since the rows used are a subset of the circuit.

The certificate is accepted when every wire ends determined, or, when it names targets, every
target does. Output: one JSON line.

Usage: check_uniqueness_cert.py [--exports DIR] [--solve] <certificate.json[.gz]>...

A certificate whose export is absent is reported as skipped. Exit status 1 if any is rejected.
"""
import gzip
import hashlib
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


def two_copy_query(p, rows, copied, shared, determined, block):
    """SMT-LIB text: determined wires shared, every other wire in copies a and b."""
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


def check(cert):
    p, rows = parse_rows(cert)
    one = cert.get("one")
    rows = [fold_one(r, one, p) for r in rows]
    support = lambda r: set(r[0][1]) | set(r[1][1]) | set(r[2][1])
    determined = set(cert["fixed"])
    refs = {tuple(r["columns"]): r for r in cert["refutations"]}
    trusted = 0
    euclid = 0
    solved = 0
    for st in cert["steps"]:
        if st["kind"] == "two-copy":
            block = set(st["block"])
            assert all(0 <= i < len(rows) for i in st["rows"] + st["shared_rows"]), "row index out of range"
            for i in st["shared_rows"]:
                sup = support(rows[i]) - ({one} if one is not None else set())
                assert sup <= determined, f"shared row {i} uses an undetermined wire"
            assert not block & determined, "two-copy block already determined"
            q = two_copy_query(p, rows, st["rows"], st["shared_rows"], determined, block)
            if SOLVE:
                assert cvc5_unsat(q), f"two-copy block {sorted(block)[:4]}: cvc5 does not answer unsat"
                solved += 1
            else:
                trusted += 1
            determined |= block
            continue
        if st["kind"] == "block":
            cols = st["columns"]
            own = set(cols)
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
                else:
                    trusted += 1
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
            determined |= set(bits)
    n = cert["wires"]
    every = set(range(n)) - ({one} if one is not None else set())
    if "rows" in cert:            # circom forms fold wire 0 into the constants
        every -= {0} - set(cert["fixed"])
    if "targets" in cert:
        every = set(cert["targets"])
    missing = every - determined
    out = {"relation": cert["relation"], "accepted": not missing, "undetermined": len(missing),
           "steps": len(cert["steps"]), "euclid_refutations": euclid, "trusted_cvc5": trusted}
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
