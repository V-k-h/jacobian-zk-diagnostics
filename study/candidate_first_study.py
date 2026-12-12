#!/usr/bin/env python3
"""Candidate-first evaluation on the Picus benchmark corpus: no solver-supplied witnesses.

The paper's corpus check (corpus_line_study.py) runs the diagnostic at the relational solver's own
counterexample witnesses. This study removes the solver from the loop. For each circuit:

  1. compile with circom --r1cs --wasm --sym --O0 (the Picus evaluation's optimisation level);
  2. generate witnesses with circom's own witness generator under fixed input strategies
     (random field elements, small integers, random bits, all zero, all one, all p-1), keeping
     those the generator accepts and that satisfy every compiled constraint;
  3. run the augmented-Jacobian diagnostic with the solver's query: declared outputs are the
     targets, every declared input (public and private) is conditioned;
  4. try to certify each flag with the affine-line test (complete search when the nullity is at
     most 2, kernel-basis directions otherwise); a certified line is a proof of non-uniqueness.

Labels are the Picus verdicts (local fork) recorded by corpus_line_study.py in
results/corpus-line-study.json; they are not recomputed here. Writes
results/candidate-first.json and prints a summary by label.

  python3 candidate_first_study.py --circom <circom> --bench <corpus>/benchmarks [--node node]
      [--seed N] [--out candidate-first.json]
"""
import argparse
import itertools
import json
import random
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
for _up in Path(__file__).resolve().parents:
    if (_up / "compose" / "r1cs_iden3.py").exists():
        sys.path.insert(0, str(_up / "compose"))
        break

import r1cs_iden3
from analyze import directions, echelon, jacobian
from certificate_checker import line_certificate
from corpus_line_study import diagnose, row_value, to_forms
from line_search import search as line_search

ROOT = Path(__file__).resolve().parent
STRATEGIES = ["random", "small", "bits", "zero", "one", "pm1"]


def header_counts(r1cs_path):
    raw = open(r1cs_path, "rb").read()
    off = 12
    while off < len(raw):
        ty, size = struct.unpack_from("<IQ", raw, off)
        off += 12
        if ty == 1:
            fs, = struct.unpack_from("<I", raw, off)
            n_wires, n_pub_out, n_pub_in, n_prv_in = struct.unpack_from("<IIII", raw, off + 4 + fs)
            return n_wires, n_pub_out, n_pub_in, n_prv_in
        off += size
    raise ValueError("no r1cs header")


def read_wtns(path):
    raw = open(path, "rb").read()
    assert raw[:4] == b"wtns", "not a wtns file"
    _version, n_sec = struct.unpack_from("<II", raw, 4)
    off, n8, n_w, vals = 12, None, None, None
    for _ in range(n_sec):
        ty, size = struct.unpack_from("<IQ", raw, off)
        off += 12
        if ty == 1:
            n8, = struct.unpack_from("<I", raw, off)
            n_w, = struct.unpack_from("<I", raw, off + 4 + n8)
        elif ty == 2:
            vals = [int.from_bytes(raw[off + i * n8: off + (i + 1) * n8], "little") for i in range(n_w)]
        off += size
    return vals


def input_names(sym_path, lo, hi):
    """Signal names whose witness index lies in [lo, hi): the declared inputs."""
    names = {}
    for line in open(sym_path):
        parts = line.strip().split(",", 3)
        if len(parts) == 4 and parts[3].startswith("main."):
            w = int(parts[1])
            if lo <= w < hi:
                names[w] = parts[3][len("main."):]
    return names


def build_input(names, values):
    """Nested JSON input from flat names like a, in[3], m[1][2]."""
    obj = {}
    for w, name in names.items():
        m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)((?:\[\d+\])*)$", name)
        if not m:
            return None                                  # sub-component or bus signal: skip
        base, idx = m.group(1), [int(x) for x in re.findall(r"\[(\d+)\]", m.group(2))]
        if not idx:
            obj[base] = str(values[w])
            continue
        cur = obj.setdefault(base, [])
        for k, i in enumerate(idx):
            while len(cur) <= i:
                cur.append([] if k < len(idx) - 1 else None)
            if k == len(idx) - 1:
                cur[i] = str(values[w])
            else:
                cur = cur[i]
    return obj


def strategy_values(strategy, wires, p, rng):
    if strategy == "random":
        return {w: rng.randrange(p) for w in wires}
    if strategy == "small":
        return {w: rng.randrange(16) for w in wires}
    if strategy == "bits":
        return {w: rng.randrange(2) for w in wires}
    return {w: {"zero": 0, "one": 1, "pm1": p - 1}[strategy] for w in wires}


def theorem_e(rows, w, fixed, outputs, p):
    """Lemma fullrank + Theorem langweil on the whole system at w (no redundancy identities).

    Certified when rank M(w) equals its number of rows (smooth point, unique absolutely
    irreducible component of dimension n - rows), a kernel vector moves an output, and the
    Lang-Weil conditions hold with delta = 2^(quadratic rows). Returns the bound p/(2 delta)
    with the outputs it certifies: {"bound": "p/(2 delta)", "targets": [...]}, or None. The bound
    holds only for an output that some kernel vector moves; the others get no certificate."""
    # Lemma lem:redundant with multiplier w = 1: a row that vanishes identically once the
    # conditioned coordinates are substituted lies in the ideal of the fixing rows, so it can
    # be dropped soundly. (Substituting x_i = u_i into g leaves g(u) = 0 as a polynomial, and
    # g - g|_{x_F=u} is in the ideal generated by the x_i - u_i.)
    fixed_set = set(fixed)
    def vanishes_after_substitution(row):
        forms = []
        for const, coeff in row:
            c = (const + sum(v * w[j] for j, v in coeff.items() if j in fixed_set)) % p
            forms.append((c, {j: v for j, v in coeff.items() if j not in fixed_set}))
        (lc, l), (rc, r), (oc, o) = forms
        poly = {}
        def add(k, v):
            poly[k] = (poly.get(k, 0) + v) % p
        add((), lc * rc - oc)
        for j, v in l.items(): add((j,), v * rc)
        for j, v in r.items(): add((j,), v * lc)
        for j, v in o.items(): add((j,), -v)
        for j1, v1 in l.items():
            for j2, v2 in r.items(): add(tuple(sorted((j1, j2))), v1 * v2)
        return not any(poly.values())
    kept = [r for r in rows if not vanishes_after_substitution(r)]
    M = [{j: 1} for j in fixed] + jacobian(kept, w, p)
    pivots, free, expr, _ = echelon(M, len(w), p)
    if len(pivots) != len(M):
        return None
    moving = [j for j in outputs if expr[j]]
    if not moving:
        return None
    m2 = sum(1 for (lc, l), (rc, r), _o in kept if l and r)
    delta, d = 2 ** m2, len(w) - len(M)
    # Lang-Weil conditions in integers: p >= 32 delta^(13/3) iff p^3 >= 32^3 delta^13
    if p ** 3 >= 32 ** 3 * delta ** 13 and p > 2 * (d + 1) * delta * delta:
        return {"bound": f"p/{2 * delta}", "targets": moving}
    return None


def certify(rows, w, fixed, outputs, p, nullity):
    """Try to certify a flag with an affine line. Returns (certified, complete_search)."""
    fx = {j: w[j] for j in fixed}
    if nullity <= 2:
        ls = line_search(rows, w, fx, outputs, p)
        return bool(ls.get("target_moving_line_exists")), bool(ls.get("complete"))
    M = [{j: 1} for j in fixed] + jacobian(rows, w, p)
    _, free, expr, _ = echelon(M, len(w), p)
    for v in directions(expr, free, len(w)):
        moving = [j for j in outputs if v[j]]
        if moving and line_certificate(rows, w, v, fx, moving[0], p) is not None:
            return True, False
    return False, False


def study_circuit(src, args, labels, rng):
    rec = {"set": src.parent.name, "circuit": src.stem,
           "label": labels.get((src.parent.name, src.stem), "unlabelled")}
    t_start = time.perf_counter()
    clock = {"generate": 0.0, "diagnose": 0.0}
    with tempfile.TemporaryDirectory() as td:
        rec["seconds"] = clock
        cp = subprocess.run([args.circom, "--r1cs", "--wasm", "--sym", "--O0", "-o", td, str(src)],
                            capture_output=True, text=True, timeout=300)
        r1cs = list(Path(td).glob("*.r1cs"))
        if cp.returncode or not r1cs:
            rec["status"] = "compile-failed"
            clock["total"] = time.perf_counter() - t_start
            return rec
        stem = r1cs[0].stem
        mon = r1cs1 = r1cs_iden3.load(str(r1cs[0]))
        p, rows = to_forms(mon)
        n_wires, n_out, n_pin, n_vin = header_counts(r1cs[0])
        outputs = list(range(1, 1 + n_out))
        inputs = list(range(1 + n_out, 1 + n_out + n_pin + n_vin))
        fixed = [0] + inputs
        rec.update(constraints=len(rows), wires=n_wires, outputs=n_out, inputs=len(inputs))
        if not outputs:
            rec["status"] = "no-outputs"
            clock["total"] = time.perf_counter() - t_start
            return rec
        names = input_names(Path(td) / f"{stem}.sym", inputs[0] if inputs else 0,
                            (inputs[-1] + 1) if inputs else 0)
        gen = Path(td) / f"{stem}_js" / "generate_witness.js"
        wasm = Path(td) / f"{stem}_js" / f"{stem}.wasm"
        rec["witnesses"] = []
        for strategy in STRATEGIES:
            vals = strategy_values(strategy, inputs, p, rng)
            inp = build_input(names, vals) if inputs else {}
            entry = {"strategy": strategy}
            if inp is None:
                entry["status"] = "input-shape-unsupported"
                rec["witnesses"].append(entry)
                continue
            ipath, wpath = Path(td) / "input.json", Path(td) / "w.wtns"
            ipath.write_text(json.dumps(inp))
            t0 = time.perf_counter()
            g = subprocess.run([args.node, str(gen), str(wasm), str(ipath), str(wpath)],
                               capture_output=True, text=True, timeout=120)
            clock["generate"] += time.perf_counter() - t0
            if g.returncode or not wpath.exists():
                entry["status"] = "generator-rejected"
                rec["witnesses"].append(entry)
                continue
            w = read_wtns(wpath)
            wpath.unlink()
            if len(w) != n_wires or w[0] != 1 or any(row_value(r, w, p) for r in rows):
                entry["status"] = "witness-does-not-satisfy"
                rec["witnesses"].append(entry)
                continue
            t0 = time.perf_counter()
            nullity, moving_out, r_t = diagnose(p, rows, w, fixed, outputs)
            entry.update(status="ok", nullity=nullity, moving_outputs=moving_out, rT=r_t)
            if moving_out:
                cert, complete = certify(rows, w, fixed, outputs, p, nullity)
                entry.update(line_certified=cert, line_search_complete=complete,
                             thmE=None if cert else theorem_e(rows, w, fixed, outputs, p))
            clock["diagnose"] += time.perf_counter() - t0
            rec["witnesses"].append(entry)
        # special-value sweep: every combination of {0, 1, p-1} over the inputs (sampled when
        # there are more than 6 inputs), through circom's own generator
        specials = [0, 1, p - 1]
        combos = (list(itertools.product(specials, repeat=len(inputs))) if len(inputs) <= 6
                  else [tuple(rng.choice(specials) for _ in inputs) for _ in range(200)])
        sweep = {"tried": 0, "generated": 0, "flagged": 0, "line_certified": 0, "thmE_certified": 0}
        for combo in combos:
            vals = dict(zip(inputs, combo))
            inp = build_input(names, vals) if inputs else {}
            if inp is None:
                break
            sweep["tried"] += 1
            ipath, wpath = Path(td) / "input.json", Path(td) / "w.wtns"
            ipath.write_text(json.dumps(inp))
            t0 = time.perf_counter()
            g = subprocess.run([args.node, str(gen), str(wasm), str(ipath), str(wpath)],
                               capture_output=True, text=True, timeout=120)
            clock["generate"] += time.perf_counter() - t0
            if g.returncode or not wpath.exists():
                continue
            w = read_wtns(wpath)
            wpath.unlink()
            if len(w) != n_wires or w[0] != 1 or any(row_value(r, w, p) for r in rows):
                continue
            sweep["generated"] += 1
            t0 = time.perf_counter()
            nullity, moving_out, r_t = diagnose(p, rows, w, fixed, outputs)
            if moving_out:
                sweep["flagged"] += 1
                cert, _ = certify(rows, w, fixed, outputs, p, nullity)
                te = None if cert else theorem_e(rows, w, fixed, outputs, p)
                sweep["line_certified"] += bool(cert)
                sweep["thmE_certified"] += bool(te)
                sweep.setdefault("first_flag", {"inputs": [str(x) for x in combo], "nullity": nullity,
                                                 "line_certified": cert, "thmE": te})
            clock["diagnose"] += time.perf_counter() - t0
        rec["special_sweep"] = sweep
        ok = [e for e in rec["witnesses"] if e.get("status") == "ok"]
        rec["generated"] = len(ok)
        rec["flagged_honest"] = any(e["moving_outputs"] for e in ok)
        rec["certified_honest"] = any(e.get("line_certified") or e.get("thmE") for e in ok)
        rec["flagged"] = rec["flagged_honest"] or sweep["flagged"] > 0
        rec["certified"] = rec["certified_honest"] or sweep["line_certified"] + sweep["thmE_certified"] > 0
        rec["status"] = "analysed" if ok or sweep["generated"] else "no-witness"
    clock["total"] = time.perf_counter() - t_start
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--circom", required=True)
    ap.add_argument("--bench", required=True)
    ap.add_argument("--node", default="node")
    ap.add_argument("--sets", default="circomlib-cff5ab6,motivating")
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--out", default="candidate-first.json", help="file name under results/")
    args = ap.parse_args()
    # corpus-line-study status "analysed" = a verified under-constrained pair (Picus cex re-checked)
    # (and a solver wall-clock timeout is labelled without naming the local solver build)
    rename = {"analysed": "underconstrained-verified", "picus-wall-timeout": "solver-timeout"}
    labels = {(r["set"], r["circuit"]): rename.get(r.get("status"), r.get("status"))
              for r in json.load(open(ROOT / "results" / "corpus-line-study.json"))}
    rng = random.Random(args.seed)
    results = []
    for setname in args.sets.split(","):
        for src in sorted((Path(args.bench) / setname).glob("*.circom")):
            rec = study_circuit(src, args, labels, rng)
            results.append(rec)
            print(f"{rec['set'][:9]:9} {rec['circuit'][:34]:34} {str(rec['label'])[:22]:22} "
                  f"{rec['status']:16} gen={rec.get('generated', '-')} flag={rec.get('flagged', '-')} "
                  f"cert={rec.get('certified', '-')} sweep={rec.get('special_sweep', {}).get('generated', '-')}/"
                  f"{rec.get('special_sweep', {}).get('tried', '-')}", flush=True)
    (ROOT / "results" / args.out).write_text(json.dumps(results, indent=1) + "\n")
    summary = {}
    for r in results:
        s = summary.setdefault(r["label"], {"n": 0, "analysed": 0, "flagged_honest": 0, "flagged": 0,
                                            "certified": 0})
        s["flagged_honest"] += bool(r.get("flagged_honest"))
        s["n"] += 1
        s["analysed"] += r["status"] == "analysed"
        s["flagged"] += bool(r.get("flagged"))
        s["certified"] += bool(r.get("certified"))
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
