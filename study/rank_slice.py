#!/usr/bin/env python3
"""Rank-delimited slices for a relational solver, and the lift of a slice counterexample.

build: at the export's witness h, run the diagnostic's elimination (fixed rows first) and take
  W = the target cone: every wire whose first-order expression involves a free column that moves a
  declared target (mode `cone`); the cone closed under the rows that meet it, from its first internal
  wire on (mode `closure`); or every wire with a nonzero expression (mode `support`).
  The slice keeps every row whose support meets W, with every wire outside W frozen at h (folded into
  the constant wire 0), and is written as an export of the same format, so that picus_advisory.py
  runs it unchanged: no inputs (the frozen wires include P and Q), the targets inside W as outputs.
  A second solution of the slice, completed by h outside W, satisfies every row of the circuit
  (rows that miss W are satisfied by h), so a slice counterexample is a counterexample for the
  circuit at the same inputs. A slice verdict of "safe" is slice-conditional: no second witness that
  agrees with h outside W.

lift: complete each assignment of a saved slice pair by h outside W, check every row of the full
  circuit, that the fixed wires equal h's, and report which targets differ.

Usage: rank_slice.py build <export.json> <cone|closure|support> <out.json>
       rank_slice.py lift <export.json> <slice.json> <pair.json>
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze import echelon, jacobian, load  # noqa: E402


def slice_set(path, mode):
    obj, p, rows, a, fixed, targets, digest = load(path)
    J = jacobian(rows, a, p)
    pivots, free, expr, _ = echelon([{j: 1} for j in fixed] + J, len(a), p)
    moving = [j for j in targets if expr[j]]
    cols = {t for j in moving for t in expr[j]}
    cone = [j for j in range(len(a)) if set(expr[j]) & cols]
    if mode == "cone":
        W = cone
    elif mode == "closure":
        # the cone with every wire that a row meeting it reaches, from the cone's first internal
        # wire on (and every declared target), to a fixpoint: wires that move only at second order (a product of two cone
        # wires with value 0) have no first-order expression, so the cone alone freezes them
        fx, lo = set(fixed), min(j for j in cone if j not in targets)
        supp = [set(l[1]) | set(r[1]) | set(o[1]) for l, r, o in rows]
        Ws = set(cone)
        while True:
            new = {j for s_ in supp if s_ & Ws for j in s_
                   if j not in fx and (j >= lo or j in targets)} - Ws
            if not new:
                break
            Ws |= new
        W = sorted(Ws)
    else:
        W = [j for j in range(len(a)) if expr[j]]
    return obj, p, rows, a, fixed, targets, digest, free, moving, W


def build(path, mode, out):
    obj, p, rows, a, fixed, targets, digest, free, moving, W = slice_set(path, mode)
    idx = {w: k + 1 for k, w in enumerate(W)}  # slice wire 0 is the constant 1
    Wset = set(W)
    srows = []
    for l, r, o in rows:
        if not (set(l[1]) | set(r[1]) | set(o[1])) & Wset:
            continue
        srow = {}
        for key, (const, coeff) in zip(("l", "r", "o"), (l, r, o)):
            c0, terms = const, {}
            for j, c in coeff.items():
                if j in idx:
                    terms[idx[j]] = (terms.get(idx[j], 0) + c) % p
                else:
                    c0 = (c0 + c * a[j]) % p
            if c0:
                terms[0] = (terms.get(0, 0) + c0) % p
            srow[key] = [{"wire": w, "coefficient": str(c)} for w, c in sorted(terms.items()) if c]
        srows.append(srow)
    sl = {"name": f"{obj['name']}-{mode}-slice", "gnark": obj.get("gnark"), "prime": str(p),
          "source_export": obj["name"], "source_sha256": digest, "mode": mode,
          "slice_wires": W, "names": ["1"] + [obj["names"][w] for w in W],
          "values": ["1"] + [str(a[w]) for w in W], "fixed": [0],
          "targets": [idx[t] for t in targets if t in idx], "rows": srows}
    Path(out).write_text(json.dumps(sl) + "\n")
    info = {"slice": sl["name"], "mode": mode, "circuit_rows": len(rows), "circuit_wires": len(a),
            "nullity": len(free), "moving_targets": moving, "slice_wires": len(W),
            "slice_rows": len(srows),
            "slice_nonzeros": sum(len(r[k]) for r in srows for k in ("l", "r", "o")),
            "slice_outputs": len(sl["targets"])}
    print(json.dumps(info))


def lift(path, slice_path, pair_path):
    obj, p, rows, a, fixed, targets, digest = load(path)[:7]
    sl = json.load(open(slice_path))
    pair = json.load(open(pair_path))
    W = sl["slice_wires"]
    rec = {"slice": sl["name"], "source_sha256_matches": sl["source_sha256"] == digest}
    full = []
    for side in ("a", "b"):
        x = list(a)
        for k, w in enumerate(W):
            x[w] = int(pair[side][k + 1])
        full.append(x)
    from certificate_checker import values
    rec["both_satisfy_circuit"] = all(not any(values(rows, x, p)) for x in full)
    rec["fixed_wires_equal_honest"] = all(x[j] == a[j] for x in full for j in fixed)
    rec["targets_differing"] = [obj["names"][t] for t in targets if full[0][t] != full[1][t]]
    rec["wires_differing"] = sum(u != v for u, v in zip(*full))
    rec["one_side_is_honest"] = any(x == a for x in full)
    print(json.dumps(rec))


if __name__ == "__main__":
    if sys.argv[1] == "build":
        build(sys.argv[2], sys.argv[3], sys.argv[4])
    else:
        lift(sys.argv[2], sys.argv[3], sys.argv[4])
