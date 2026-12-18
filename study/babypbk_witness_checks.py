#!/usr/bin/env python3
"""BabyPbk witness checks for the group-order argument (babypbk_group_order.py).

  babypbk_witness_checks.py <bench dir> <out dir>
writes <out>/babypbk-witness.json (wire name -> value, honest witness at a random scalar) and
<out>/babypbk-exceptional.json: the scalar whose low 249 bits make adders[82] of segment 0 add
opposite points (k1 + k2 = l), and whether the circuit admits a witness there.
"""
import json
import random
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tool_comparison import Circuit  # noqa: E402
import babypbk_group_order as g  # noqa: E402

bench, out = Path(sys.argv[1]), Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory() as td:
    circ = Circuit(bench / "circomlib-cff5ab6" / "BabyPbk@babyjub.circom", "circom", td)
    names = {j: nm for nm, j in circ.wire.items()}
    rng = random.Random(20261216)
    a = [0] * circ.n
    (w_in,) = circ.inputs
    a[w_in] = rng.randrange(g.l)
    h = circ.honest(a, "node")
    assert h is not None and circ.satisfies(h), "no honest witness at the random scalar"
    (out / "babypbk-witness.json").write_text(json.dumps({names[j]: str(h[j]) for j in names}))
    # the exceptional low pattern: sum_j (1 + a_j) 8^j = l - 2 * 8^83 over digits a_j in [0, 7]
    nW = 83
    T = g.l - 2 * 8 ** nW - (8 ** nW - 1) // 7
    assert 0 <= T < 8 ** nW
    digits = [(T >> (3 * j)) & 7 for j in range(nW)]
    s_low = sum(d << (3 * j) for j, d in enumerate(digits))
    res = {"s_low": str(s_low), "s_low_below_l": s_low < g.l, "s_low_bits": s_low.bit_length()}
    for t in (0, 1):
        s = s_low + (t << 249)
        a = [0] * circ.n
        a[w_in] = s
        hh = circ.honest(a, "node")
        res[f"t{t}"] = {"scalar": str(s), "witness": hh is not None,
                        "satisfies": bool(hh is not None and circ.satisfies(hh))}
    # control: a neighbouring scalar has a witness
    a = [0] * circ.n
    a[w_in] = s_low + 1
    hh = circ.honest(a, "node")
    res["control_s_low_plus_1"] = {"witness": hh is not None, "satisfies": bool(hh is not None and circ.satisfies(hh))}
    (out / "babypbk-exceptional.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))
