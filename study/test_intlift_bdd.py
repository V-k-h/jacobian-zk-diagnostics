#!/usr/bin/env python3
"""Regression tests for intlift_bdd.py (integer lifting and BDD evaluation).

  python3 test_intlift_bdd.py
Each test compares the BDD verdict with an exhaustive enumeration over a small field.
"""
import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import intlift_bdd as ib  # noqa: E402


def solutions(rows, p, n):
    ev = lambda f, x: (f[0] + sum(a * x[j] for j, a in f[1].items())) % p
    out = []
    for vals in itertools.product(range(p), repeat=n):
        x = dict(enumerate(vals, start=1))
        if all((ev(r[0], x) * ev(r[1], x) - ev(r[2], x)) % p == 0 for r in rows):
            out.append(x)
    return out


def test_decomposition_weight_above_half_p():
    """A decomposition v = 8 c over F_11 (weight 8 > 11/2) with v's window [-3, -2]: the symmetric lift
    of the row is v + 3 c, not v - 8 c, so the decomposition rule must not assert v = 8 c (found by
    the open-problem round, 2026-12-17; the shipped rule with residue weights answered unsat)."""
    p = 11
    rows = [((p - 1, {1: 1}), (0, {1: 1}), (0, {})),        # e (e - 1) = 0
            ((p - 1, {3: 1}), (0, {3: 1}), (0, {})),        # c (c - 1) = 0
            ((0, {}), (0, {}), (3, {2: 1, 1: p - 1})),       # v - e + 3 = 0
            ((0, {}), (0, {}), (0, {2: 1, 3: (-8) % p}))]    # v - 8 c = 0
    sols = solutions(rows, p, 3)
    assert [(s[1], s[3]) for s in sols] == [(0, 1)]
    B = ib.infer_windows(rows, p)
    st, _ = ib.evaluate(rows, p, B, [1], {1: 0}, 8, query=lambda bdd, V, val: bdd.NOT(val[1][0]))
    assert st == "sat", st


def test_comparator_small():
    """A 3-bit value compared with a constant through a sum of selected constants (CompConstant style,
    2 pairs): sum_i 2^i b_i >= c + 1 together with the comparator output 0 is unsat; >= c is sat."""
    p = 10007
    # bits b0..b3 (wires 1..4); pairs (b0,b1), (b2,b3); constant c = 0b1001 = 9
    c = 9
    rows = [((p - 1, {j: 1}), (0, {j: 1}), (0, {})) for j in range(1, 5)]
    # parts_i in {a_i (below), 0 (equal), b_i (above)}, a_i = 2^i, b_i = 2^3 - 2^i: as a table over the
    # pair, the parts are linear in the pair's minterms; use the circomlib formulas for c's pairs
    # pair 0: c bits (1, 0) -> clsb = 1, cmsb = 0: parts = a*s1*s0 - a*s0 + b*s1 - a*s1 + a
    # pair 1: c bits (0, 1) -> clsb = 0, cmsb = 1: parts = b*s1*s0 - a*s1 + a
    a0, b0, a1, b1 = 1, (1 << 3) - 1, 2, (1 << 3) - 2
    # parts0 (wire 5): a0*s1*s0 = parts0 + a0*s0 - b0*s1 + a0*s1 - a0
    rows.append(((0, {2: a0}), (0, {1: 1}), ((-a0) % p, {5: 1, 1: a0, 2: (-b0 + a0) % p})))
    # parts1 (wire 6): b1*s3*s2 = parts1 + a1*s3 - a1
    rows.append(((0, {4: b1}), (0, {3: 1}), ((-a1) % p, {6: 1, 4: a1})))
    # sout (wire 7) = parts0 + parts1; bits of sout: wires 8..11 (4 bits); out = bit 2 (wire 10) = 0
    rows.append(((0, {}), (0, {}), (0, {7: 1, 5: p - 1, 6: p - 1})))
    rows += [((p - 1, {j: 1}), (0, {j: 1}), (0, {})) for j in range(8, 12)]
    rows.append(((0, {}), (0, {}), (0, {7: 1, 8: p - 1, 9: p - 2, 10: p - 4, 11: p - 8})))
    rows.append(((0, {}), (0, {}), (0, {10: 1})))
    B = ib.infer_windows(rows, p)
    for j in range(1, 12):
        B.setdefault(j, (0, p - 1))
    X = lambda val: [val[j][0] for j in range(1, 5)]
    order = {j: j - 1 for j in range(1, 5)}
    W = ib.width_for(B, p, 6)
    st_gt, _ = ib.evaluate(rows, p, B, [1, 2, 3, 4], order, W,
                           query=lambda bdd, V, val: V.uge_const(X(val), c + 1))
    st_ge, _ = ib.evaluate(rows, p, B, [1, 2, 3, 4], order, W,
                           query=lambda bdd, V, val: V.uge_const(X(val), c))
    assert (st_gt, st_ge) == ("unsat", "sat"), (st_gt, st_ge)


def test_decomposition_reproducer_symmetric_lift():
    """Bits a, b, c over F_7 with v + 3a = 0 and v - b - 4c = 0: the witness (a, v, b, c) = (1, 4, 0, 1)
    has v's representative -3, and the symmetric lift of the second row is v - b + 3c; the rule must
    not extract bits as if v = b + 4c (reproducer from an external review, 2026-12-17)."""
    p = 7
    z = (0, {})
    rows = [((0, {j: 1}), (p - 1, {j: 1}), z) for j in (1, 3, 4)] + [
        (z, z, (0, {2: 1, 1: 3})), (z, z, (0, {2: 1, 3: p - 1, 4: p - 4}))]
    sols = solutions(rows, p, 4)
    assert sorted((s[1], s[2], s[3], s[4]) for s in sols) == [(0, 0, 0, 0), (1, 4, 0, 1)]
    st, _ = ib.evaluate(rows, p, ib.infer_windows(rows, p), [1], {1: 0}, 12, query=lambda b, V, v: v[1][0])
    assert st == "sat", st


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
