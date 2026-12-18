#!/usr/bin/env python3
"""Regression tests for check_uniqueness_cert.py from the soundness review of the F_p-root and
group-law steps (2026-12-17): each crafted certificate below claims uniqueness for a relation that is
not unique and must be rejected; the control variants must be accepted.  Run: python3 -m pytest -q"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_uniqueness_cert as C  # noqa: E402


def form(const=0, **co):
    return [str(const), {k[1:]: str(v) for k, v in co.items()}]


def run(cert):
    try:
        return C.check(cert).get("accepted", False)
    except AssertionError:
        return False


def test_nonsquare_block_rejected():
    """Review gap 1: one row x y - 1 over F_7 with columns [y, z]; z is free, so a block claiming both
    from one row must be rejected (before: det() read only the first column and accepted)."""
    p = 7
    rows = [[form(0, w1=1), form(0, w2=1), form(1)]]          # x * y = 1   (x = w1, y = w2, z = w3)
    # g = y * det - f with det = x: y x - (x y - 1) = 1, a unit
    ref = {"columns": [2, 3], "type": "fp-root", "rows": [0], "form": "unit", "g": [[[], "1"]],
           "cofactors": [[[[2], "1"]], [[[], "6"]]]}
    cert = {"prime": str(p), "rows": rows, "relation": "t", "wires": 4, "fixed": [1], "one": None, "targets": [3],
            "steps": [{"kind": "block", "columns": [2, 3], "rows": [0]}], "refutations": [ref]}
    assert not run(cert)
    # control: the square block {y} alone is sound (det = x, 1 = y x - f); z stays undetermined
    ok = {"prime": str(p), "rows": rows, "relation": "t", "wires": 4, "fixed": [1], "one": None, "targets": [2],
          "steps": [{"kind": "block", "columns": [2], "rows": [0]}],
          "refutations": [dict(ref, columns=[2])]}
    assert run(ok)


def test_wire0_not_constant_without_one():
    """Review gap 2: wire 0 conditioned but not declared the constant-one wire; x = 4t, y = 4t,
    u y = x, v (x + 1) = x - 1 over F_13 is not unique in u at t = 0 (y = 0), so an ec-base on (x, y)
    using the witness value t = 1 must be rejected."""
    p = 13
    rows = [[form(4), form(0, w0=1), form(0, w1=1)],         # 4 * t = x
            [form(4), form(0, w0=1), form(0, w2=1)],         # 4 * t = y
            [form(0, w3=1), form(0, w2=1), form(0, w1=1)],   # u * y = x
            [form(1, w1=1), form(0, w4=1), form(-1, w1=1)]]  # (x + 1) v = x - 1
    wit = ["1", "4", "4", "1", "11"]
    cert = {"prime": str(p), "rows": rows, "relation": "t", "wires": 5, "fixed": [0], "one": None, "targets": [3], "witness": wit,
            "ec": {"A": "0", "B": "1", "order": "5"},
            "steps": [{"kind": "two-copy", "block": [1], "rows": [0], "shared_rows": [], "constants": [0]},
                      {"kind": "two-copy", "block": [2], "rows": [1], "shared_rows": [], "constants": [0]},
                      {"kind": "ec-base", "point": [1, 2]},
                      {"kind": "ec-m2e", "in": [1, 2], "out": [3, 4], "rows": [2, 3], "join": True}],
            "refutations": []}
    assert not run(cert)


def test_composite_order_not_certified():
    """Review gap 3: a probable prime is not a certified prime; the order must carry a certificate."""
    l = 2736030358979909402780800718157159386076813972158567259200215660948447373041
    assert C._prime_certified(l)
    assert not C._prime_certified(3 * l)
    assert not C._prime_certified(l * l)
    assert C._prime_certified(5) and not C._prime_certified(15)


def test_bn254_field_certified():
    assert C._prime_certified(21888242871839275222246405745257275088548364400416034343698204186575808495617)
