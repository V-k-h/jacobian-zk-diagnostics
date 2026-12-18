#!/usr/bin/env python3
"""Block-local two-copy queries on top of the rank-drop fixpoint (prototype).

Grow a set W of wires that every two satisfying assignments agreeing on the conditioned wires F
also agree on. W starts as F plus the steps of Proposition globalunique that need no solver
(blocks with a constant determinant and rows linear in their wires, bit groups with an injective
recomposition). A further block B joins W when

    exists  W-values, (B, A) copy 1, (B, A) copy 2 :  rows(copy 1) and rows(copy 2) and B_1 != B_2

is unsat, where the rows are the circuit rows whose wires lie in W u B u A and A is a neighbourhood
of auxiliary wires, each copy free, grown hop by hop through the rows that touch B. Sound for any
choice of B and A: the rows used are a subset of the circuit, and two assignments that agree on F
agree on W by induction. Only the declared outputs have to end in W; a hint wire may stay free
(IsZero's inverse at in = 0).

When the query stays sat on the whole neighbourhood, the rows that compute the W-wires it uses
are added once (shared); a model of that query is completed forwards in each copy and the pair is
re-checked with the corpus check (both satisfy, same inputs, different outputs).

  python3 block_two_copy.py --circom <circom> --bench <picus>/benchmarks --only IsZero@comparators,...
"""
import argparse
import itertools
import json
import random
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rank_drop_locus as rdl  # noqa: E402
import fp_root_cert as fpr  # noqa: E402

PROTO_SETS = "circomlib-cff5ab6,motivating"


def form_poly(const, coeff, p):
    return rdl.padd({(): const % p} if const % p else {}, {(k,): c for k, c in coeff.items()}, p)


def smt_term(poly, name, p):
    terms = []
    for m, c in poly.items():
        fac = [f"(as ff{c % p} F)"] + [name(j) for j in m]
        terms.append(fac[0] if len(fac) == 1 else f"(ff.mul {' '.join(fac)})")
    if not terms:
        return "(as ff0 F)"
    return terms[0] if len(terms) == 1 else f"(ff.add {' '.join(terms)})"


def row_assert(row, name, p):
    L, R, O = row
    lhs = rdl.pmul(form_poly(*L, p), form_poly(*R, p), p)
    return f"(assert (= {smt_term(lhs, name, p)} {smt_term(form_poly(*O, p), name, p)}))"


def two_copy(rows, shared_rows, W, diff, p, timeout_s, one=0, consts=None):
    """cvc5 (QF_FF). Wires in W are shared by both copies; every other wire has a copy per side.
    rows: asserted in each copy. shared_rows: rows over W only, asserted once. diff: the copies
    differ on at least one of these wires. consts: {wire: value} for determined wires that take one
    value in every solution (asserted). Returns (status, model {(j, side): value}, seconds)."""
    def nm(side):
        return lambda j: f"s{j}" if j in W else f"c{side}_{j}"
    used = set()
    for r in list(rows) + list(shared_rows):
        used |= rdl.row_vars(r)
    used |= set(diff) | ({one} if one is not None else set())
    out = ["(set-logic QF_FF)", f"(define-sort F () (_ FiniteField {p}))"]
    for j in sorted(used):
        if j in W:
            out.append(f"(declare-const s{j} F)")
        else:
            out += [f"(declare-const c1_{j} F)", f"(declare-const c2_{j} F)"]
    if one is not None:          # the constant-one wire (circom: wire 0; gnark exports: as recorded)
        out.append(f"(assert (= {nm(1)(one)} (as ff1 F)))")
    for j, v in sorted((consts or {}).items()):
        if j in used and j in W and j != one:
            out.append(f"(assert (= s{j} (as ff{v % p} F)))")
    for r in shared_rows:
        out.append(row_assert(r, nm(1), p))
    for side in (1, 2):
        for r in rows:
            out.append(row_assert(r, nm(side), p))
    ne = [f"(not (= c1_{j} c2_{j}))" for j in sorted(diff)]
    out.append(f"(assert (or {' '.join(ne)}))" if len(ne) > 1 else f"(assert {ne[0]})")
    out += ["(check-sat)", "(get-model)"]
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as fh:
        fh.write("\n".join(out) + "\n")
    t0 = time.perf_counter()
    try:
        r = subprocess.run(["cvc5", "--produce-models", f"--tlimit={max(1, int(timeout_s * 1000))}", fh.name],
                           capture_output=True, text=True, timeout=timeout_s + 1)
        txt = r.stdout
    except subprocess.TimeoutExpired:
        txt = "timeout"
    Path(fh.name).unlink()
    secs = time.perf_counter() - t0
    status = txt.split("\n", 1)[0].strip() if txt else "error"
    if status != "sat":
        return (status if status in ("unsat", "unknown") else "timeout"), None, secs
    model = {}
    for kind, a, b, v in re.findall(r"define-fun (s|c)(\d+)_?(\d*) \(\) \(_ FiniteField \d+\) #f(\d+)m\d+", txt):
        if kind == "s":
            model[(int(a), 0)] = int(v)
        else:
            model[(int(b), int(a))] = int(v)
    return "sat", model, secs


def neighbourhoods(B, W, rows, touching, max_aux):
    """Hop-by-hop auxiliary sets: hop 0 uses only rows over W u B; hop k adds the wires of every
    row touching B or the previous auxiliary set. Yields (A, rows) until A stops growing."""
    A = set()
    hop = 0
    while True:
        S = W | B | A
        rs = sorted({i for j in B | A for i in touching.get(j, ())
                     if rdl.row_vars(rows[i]) <= S})
        yield hop, set(A), rs
        grow = set()
        for j in B | A:
            for i in touching.get(j, ()):
                grow |= rdl.row_vars(rows[i])
        grow -= W | B
        if grow <= A or len(A | grow) > max_aux:
            return
        A |= grow
        hop += 1


def shared_cone(Wused, W, F, rows, defining):
    """Rows over W that compute the shared wires the query uses, back to the conditioned wires."""
    picked, seen, want = set(), set(), list(Wused)
    while want:
        j = want.pop()
        if j in seen or j in F:
            continue
        seen.add(j)
        for i in defining.get(j, ()):
            if rdl.row_vars(rows[i]) <= W and i not in picked:
                picked.add(i)
                want.extend(rdl.row_vars(rows[i]))
    return sorted(picked)


def complete_copy(model, side, n, blocks, D, col_row, nfix, rows, p, rng, h, F):
    known = {j: v for (j, s), v in model.items() if s in (0, side)}
    for j in F:
        known.setdefault(j, h[j])
    for j in range(n):              # wires outside the block digraph (free at h): keep h
        if j not in D:
            known.setdefault(j, h[j])
    full, why = rdl.forward_complete(known, blocks, D, col_row, nfix, rows, p, rng, h)
    if full is None:
        return None, why
    return [full[j] for j in range(n)], "complete"


def analyse(src, args, rng):
    from tool_comparison import Circuit
    rec = {"circuit": src.stem}
    with tempfile.TemporaryDirectory() as td:
        circ = Circuit(src, args.circom, td)
        if not circ.ok:
            return dict(rec, status="compile-failed")
        # one budget per circuit from the compiled relation on (as for Picus): the honest witness,
        # the decomposition, every query and every pair completion count against it
        deadline = time.perf_counter() + args.budget
        h, _ = rdl.honest_witness(circ, args.node, rng)
        rec.update(rows=len(circ.rows), wires=circ.n, outputs=len(circ.outputs))
        if h is None:
            return dict(rec, status="no-honest-witness")
        names = {j: nm for nm, j in circ.wire.items()}
        ctx = {"name": src.stem, "p": circ.p, "rows": circ.rows, "h": h, "F": [0] + circ.inputs,
               "targets": list(circ.outputs), "names": names, "check_pair": circ.check_pair,
               "input_names": {w: circ.input_names[w] for w in circ.inputs}, "one": 0,
               "cert_rows": True, "source": None, "deadline": deadline}
        return fixpoint(rec, ctx, args, rng)


def analyse_export(path, args, rng):
    """An exported relation (analyze.py's format, e.g. the gnark exports): its witness is the
    honest witness, its fixed wires are conditioned, its targets are the outputs. A pair counts when
    both satisfy every row, agree on the fixed wires, and differ on a target."""
    from analyze import load
    obj, p, rows, h, fixed_map, targets, digest = load(path)
    deadline = time.perf_counter() + args.budget
    names = dict(enumerate(obj["names"]))
    fixed = sorted(fixed_map)
    n = len(h)
    sat = lambda x: not any(rdl.row_value(r, x, p) for r in rows)
    assert sat(h), "the export's witness must satisfy its rows"

    def check_pair(x, y):
        if not (sat(x) and sat(y)):
            return "pair-violates-constraints"
        if any(x[j] != y[j] for j in fixed):
            return "pair-disagrees-on-inputs"
        if all(x[t] == y[t] for t in targets):
            return "pair-equal-on-outputs"
        return "verified"
    rec = {"circuit": obj["name"], "export_sha256": digest, "rows": len(rows), "wires": n,
           "outputs": len(targets)}
    one = 0 if (0 in fixed_map and h[0] == 1) else None
    ctx = {"name": obj["name"], "p": p, "rows": rows, "h": h, "F": fixed, "targets": list(targets),
           "names": names, "check_pair": check_pair,
           "input_names": {j: names[j] for j in fixed if j != one}, "one": one,
           "cert_rows": False, "source": {"export": str(path), "sha256": digest}, "deadline": deadline}
    return fixpoint(rec, ctx, args, rng)


def bit_row_wire(row, p):
    """b with the row b(b - 1) = 0 up to scaling (each factor affine in b, roots {0, 1}), else None."""
    L, R, O = row
    if O[1] or O[0] % p or len(L[1]) != 1 or set(L[1]) != set(R[1]):
        return None
    (b,) = L[1]
    roots = sorted((-f[0] * pow(f[1][b], -1, p)) % p for f in (L, R))
    return b if roots == [0, 1] else None


def intlift_prepare(ctx, args, left, cache):
    """Groups, equality classes and the alias status of every full-width group (independent of W).
    Returns the wires whose two-copy queries wait for the integer-lift steps."""
    import intlift_bdd as ib
    p, rows, one = ctx["p"], ctx["rows"], ctx["one"]
    win = ib.infer_windows(rows, p, {one: (1, 1)} if one is not None else None)
    groups = ib.bit_groups(rows, p, win)
    uf, _, _ = ib.merge_copies(rows, p)
    bitrow = {}
    for i, r in enumerate(rows):
        b = bit_row_wire(r, p)
        if b is not None:
            bitrow.setdefault(b, i)
    groups = [g for g in groups if all(b in bitrow for _, b in g[2])]
    quad = []
    for i, (L, R, O) in enumerate(rows):
        if len(L[1]) == 1 and set(L[1]) == set(R[1]):
            quad.append((i, next(iter(L[1]))))
    cache.update(groups=groups, uf=uf, bitrow=bitrow, quad=quad, alias={}, root={}, pending={})
    n = len(ctx["h"])
    classes = {}
    for j in range(n):
        classes.setdefault(uf.find(j), set()).add(j)
    cls = lambda j: classes.get(uf.find(j), {j})
    pending = cache["pending"]
    for ri, v, ks in groups:
        if sum(1 << k for k, _ in ks) < p or left() <= 0:
            continue
        t = time.perf_counter()
        st, stt = ib.alias_query(rows, p, ks, ri, one,
                                 deadline=time.perf_counter() + min(args.intlift_timeout, left()),
                                 node_limit=args.intlift_nodes)
        cache["alias"][ri] = {"status": st, "seconds": round(time.perf_counter() - t, 3),
                              "nodes": stt.get("nodes"), "dropped_rows": stt.get("dropped")}
        if st == "unsat":
            pending[("group", ri)] = set().union(*(cls(b) for _, b in ks))
            if any(uf.find(x) == uf.find(v) for _, x in quad):
                pending[("root", uf.find(v))] = set(cls(v))
    cache["classes"] = cls
    cache["eq"] = [(i, *e) for i, r in enumerate(rows) if (e := ib.is_equality(r, p))]
    return pending


def close_equalities(W, cache, cert_steps):
    """Equality rows x = y with x determined determine y: a one-row two-copy step each."""
    grew, more = False, True
    while more:
        more = False
        C = cache.get("const")
        for i, a, b in cache["eq"]:
            if (a in W) != (b in W):
                x, y = (a, b) if a in W else (b, a)
                W.add(y)
                st = {"kind": "two-copy", "block": [y], "rows": [i], "shared_rows": []}
                if C is not None and x in C:
                    C.add(y)
                    st["constants"] = [x]
                cert_steps.append(st)
                grew = more = True
    return grew


def propagate_blocks(W, cache, cert_steps):
    """Proposition globalunique's solver-free step, rerun on the current W: a block linear in its
    wires, with a nonzero constant determinant, whose matched rows read only determined wires."""
    grew, more = False, True
    C = cache.get("const")
    while more:
        more = False
        for cols, rws, need in cache.get("linblocks", []):
            if cols <= W or not need <= W:
                continue
            new = cols - W
            W |= cols
            cert_steps.append({"kind": "block", "columns": sorted(cols), "rows": rws})
            if C is not None and need <= C:
                C |= new
            grew = more = True
        for cols, rws, need, det, order in cache.get("fpblocks", []):
            if cols <= W or not need <= W or tuple(order) in cache.setdefault("fp_tried", set()):
                continue
            cache["fp_tried"].add(tuple(order))
            col_row, nfix, rows, fixedset, p, fp_time, one = cache["fpctx"]
            cond = {"columns": order, "det": det}
            cr = rdl.cone_rows(order, det, col_row, nfix, rows, fixedset)
            fc = rdl.fp_root_search(cond, cr, rows, col_row, nfix, fixedset, p, fp_time, one)
            if not fc:
                continue
            new = cols - W
            W |= cols
            cert_steps.append({"kind": "block", "columns": sorted(cols), "rows": rws})
            cache["refutations"].append({"columns": sorted(cols), "type": "fp-root", "rows": fc["rows"],
                                         **fpr.serialize({k: v for k, v in fc.items() if k != "rows"})})
            if C is not None and need <= C:
                C |= new
            grew = more = True
    return grew


def ec_round(ctx, W, args, cache, cert_steps, steps, defrow):
    """Group-law steps (ec_labels.py): plan once the constants include a base point, then emit the
    planned label steps in order (ec-base and ec-select once their constants are derived); an
    addition, doubling or Montgomery-to-Edwards map whose inputs are determined is emitted again
    with "join", letting its outputs join W."""
    import ec_labels as ecl
    C = cache.get("const")
    if C is None or not args.ec:
        return False
    A, B, order = (int(x) for x in args.ec.split(","))
    st = cache.setdefault("ec", {"plan": None, "at": -1, "next": 0, "emitted": set(), "joins": [],
                                 "provided": set()})
    sig = ecl.base_signature(ctx["rows"], ctx["p"], ctx["one"], A, B, C)
    if st["plan"] is None or sig != st.get("sig"):    # a new base point became constant
        plan, info = ecl.plan(ctx["rows"], ctx["p"], ctx["one"], ctx["h"], defrow, order, A, B, set(C))
        st.update(plan=[x for x in plan if _ec_id(x) not in st["emitted"]], sig=sig, info=info)
    grew = False
    outer = True
    while outer:
        outer = False
        emitted_now = True
        while emitted_now:                     # label steps: each once its labels and constants exist
            emitted_now = False
            rest = []
            for x in st["plan"]:
                if (x["kind"] in ("ec-base", "ec-select") and not set(x["needs"]) <= C) or \
                        not all(r in st["provided"] for r in x["_req"]):
                    rest.append(x)
                    continue
                y = {k: v for k, v in x.items() if k not in ("needs", "_req", "_prov")}
                if y["kind"] != "ec-m2e":
                    cert_steps.append(y)
                if y["kind"] in ("ec-add", "ec-dbl", "ec-m2e"):
                    st["joins"].append(y)
                if x["_prov"] is not None:
                    st["provided"].add(x["_prov"])
                st["emitted"].add(_ec_id(y))
                emitted_now = True
            st["plan"] = rest
        more = True
        while more:                            # joins whose inputs are determined
            more = False
            for x in st["joins"]:
                ins = set(x["in1"]) | set(x["in2"]) if x["kind"] == "ec-add" else set(x["in"])
                outs = set(x["out"]) | ({x["lam"]} if "lam" in x else set()) | ({x["sq"]} if "sq" in x else set())
                if outs <= W or not ins <= W:
                    continue
                W |= outs
                if ins <= C:
                    C |= outs
                cert_steps.append(dict(x, join=True))
                steps.append({"ec": x["kind"][3:], "block": sorted(outs)})
                grew = more = outer = True
                close_equalities(W, cache, cert_steps)
                propagate_blocks(W, cache, cert_steps)
        if outer:
            sig = ecl.base_signature(ctx["rows"], ctx["p"], ctx["one"], A, B, C)
            if sig != st.get("sig"):
                plan, info = ecl.plan(ctx["rows"], ctx["p"], ctx["one"], ctx["h"], defrow, order, A, B, set(C))
                st.update(plan=[x for x in plan if _ec_id(x) not in st["emitted"]], sig=sig, info=info)
    st["next"] = len(st["emitted"])
    if st["plan"]:
        x = st["plan"][0]
        st["blocked"] = {"kind": x["kind"], "point": x.get("point") or x.get("out"),
                         "missing_constants": sorted(set(x.get("needs", [])) - C)[:20],
                         "missing_in_W": sorted(set(x.get("needs", [])) - W)[:20],
                         "labels_missing": sum(r not in st["provided"] for r in x["_req"])}
    else:
        st.pop("blocked", None)
    if grew:
        cache["ec_used"] = True
    return grew


def _ec_id(s):
    return (s["kind"], tuple(s.get("point") or s.get("out") or ()))


def intlift_round(ctx, W, args, left, cache, cert_steps, steps, final=False):
    """One round of the integer-lift steps; True if W grew.  An other-root query runs once when its
    quadratic row becomes usable, and once more (final=True) when the fixpoint stalls."""
    import intlift_bdd as ib
    p, rows, one = ctx["p"], ctx["rows"], ctx["one"]
    uf, bitrow = cache["uf"], cache["bitrow"]
    grew = close_equalities(W, cache, cert_steps)
    grew |= propagate_blocks(W, cache, cert_steps)
    grew |= close_equalities(W, cache, cert_steps)
    for ri, v, ks in cache["groups"]:
        bits = [b for _, b in ks]
        if v not in W or set(bits) <= W:
            continue
        if sum(1 << k for k, _ in ks) < p:
            kind = "bits"
        else:
            a = cache["alias"].get(ri)
            if not a or a["status"] != "unsat":
                continue
            kind = "bdd-alias"
        W |= set(bits)
        cache["pending"].pop(("group", ri), None)
        st = {"kind": kind, "bits": bits, "bit_rows": [bitrow[b] for b in bits], "recomposition_row": ri}
        if kind == "bdd-alias":
            st["exponents"] = [k for k, _ in ks]
        cert_steps.append(st)
        steps.append({"intlift": kind, "bits": len(bits), "row": ri,
                      **({"seconds": cache["alias"][ri]["seconds"]} if kind == "bdd-alias" else {})})
        grew = True
    for qi, x in cache["quad"]:
        if x in W or left() <= 0:
            continue
        link = ib.quadratic_link(rows[qi], x, W | ({one} if one is not None else set()), p)
        if link is None:
            continue
        for ri, v, ks in cache["groups"]:
            if uf.find(v) != uf.find(x) or {b for _, b in ks} <= W:
                continue
            key = (qi, ri)
            prev = cache["root"].get(key)
            if prev is not None and not (final and prev[1] < len(W) and prev[2] < 2):
                continue
            t = time.perf_counter()
            shared = set(W) | ({one} if one is not None else set())
            res, stt = ib.other_root_query(rows, p, shared, ks, ri, link, one,
                                           deadline=time.perf_counter() + min(args.intlift_timeout, left()),
                                           node_limit=args.intlift_nodes)
            secs = round(time.perf_counter() - t, 3)
            cache["root"][key] = (res, len(W), (prev[2] + 1) if prev else 1)
            if res != "unsat":
                continue
            cache["pending"].pop(("root", uf.find(x)), None)
            cls = {j for j in range(len(ctx["h"])) if uf.find(j) == uf.find(x)} - W
            eq = [i for i, r in enumerate(rows) if (e := ib.is_equality(r, p)) and set(e) & (cls | {x})]
            W |= cls | {x}
            cert_steps.append({"kind": "bdd-other-root", "wire": x, "block": sorted(cls | {x}),
                               "quadratic_row": qi, "link": str(link), "recomposition_row": ri,
                               "bits": [b for _, b in ks], "exponents": [k for k, _ in ks],
                               "bit_rows": [bitrow[b] for _, b in ks], "equality_rows": eq})
            steps.append({"intlift": "other-root", "wire": ctx["names"].get(x, x), "block": len(cls | {x}),
                          "seconds": secs, "nodes": stt.get("nodes")})
            grew = True
            break
    if grew:
        close_equalities(W, cache, cert_steps)
        propagate_blocks(W, cache, cert_steps)
        intlift_round(ctx, W, args, left, cache, cert_steps, steps)     # newly reachable groups
    return grew


def fixpoint(rec, ctx, args, rng):  # noqa: C901
    p, rows, h, F, targets = ctx["p"], ctx["rows"], ctx["h"], ctx["F"], ctx["targets"]
    names, one = ctx["names"], ctx["one"]
    left = lambda: ctx["deadline"] - time.perf_counter()
    n = len(h)
    Fset = set(F)
    nfix = len(F)
    nullity, _, _ = rdl.diagnose(p, rows, h, F, targets)
    M = rdl.entries(rows, F)
    if nullity:
        sel, cols = rdl.pivot_minor(M, h, n, p)
        blocks, col_sel, D = rdl.dm_blocks([M[i] for i in sel], n, cols)
    else:
        sel = rdl.independent_rows(M, h, n, p)
        blocks, col_sel, D = rdl.dm_blocks([M[i] for i in sel], n)
    if blocks is None:
        return dict(rec, status="no-perfect-matching")
    col_row = {j: sel[i] for j, i in col_sel.items()}
    rec["honest_nullity"] = nullity
    # W0: Proposition globalunique without any solver call (non-constant determinants unknown)
    status = []
    for b in blocks:
        sub = [[rdl.entry_poly(M, col_row[c], k, p) for k in b] for c in b]
        det = rdl.pdet(sub, p) if len(b) <= args.max_block else {("?",): 1}
        if not all(m == () for m in det):
            status.append({"columns": b, "solver": "not-run"})
    ok0, why0 = rdl.global_uniqueness(M, sel, rows, nfix, Fset, blocks, col_row, D, status, p, one)
    W = set(F)
    for st in rdl.LAST_STEPS:
        W |= set(st.get("columns") or st.get("bits") or [])
    rec["W0"] = len(W - Fset)
    const = set()                 # determined wires with one value in every solution (--constants)
    if args.constants:
        const = {one} if one is not None and one in Fset else set()
        for st in rdl.LAST_STEPS:
            if st["kind"] == "block":
                need = set().union(*(rdl.row_vars(rows[i]) for i in st["rows"])) - set(st["columns"])
                if need <= const:
                    const |= set(st["columns"])
            elif st["kind"] == "bits":
                need = rdl.row_vars(rows[st["recomposition_row"]]) - set(st["bits"])
                if need <= const:
                    const |= set(st["bits"])
        rec["W0_constant"] = len(const)
    cv = lambda: {j: h[j] for j in const} if args.constants else None
    touching, defining = {}, {}
    for i, r in enumerate(rows):
        for j in rdl.row_vars(r):
            touching.setdefault(j, []).append(i)
            defining.setdefault(j, []).append(i)
    C = nx.condensation(D, scc=[set(b) for b in blocks])
    order = [sorted(C.nodes[x]["members"]) for x in reversed(list(nx.topological_sort(C)))]
    covered = set().union(*map(set, blocks))
    uncovered = sorted(set(range(n)) - covered - Fset)   # free at h (maximal-minor mode)
    order += [[j] for j in uncovered]
    rec["uncovered_wires"] = len(uncovered)
    steps, candidates, qstats, timeouts, refutations = [], {}, [], [], []
    cert_steps = [dict(st) for st in rdl.LAST_STEPS]     # Proposition globalunique, solver-free
    t0 = time.perf_counter()
    progress = not args.no_queries
    il_cache, pending = {}, {}
    if args.intlift and progress:
        pending = intlift_prepare(ctx, args, left, il_cache)
        if args.constants:
            il_cache["const"] = const
        lb, fpb = [], []
        for bl in blocks:
            if len(bl) > args.max_block or any(col_row[c] < nfix for c in bl):
                continue              # fixed wires are matched to their fixing rows
            rws = [col_row[c] - nfix for c in bl]
            bs = set(bl)
            if any(set(rows[i][0][1]) & bs and set(rows[i][1][1]) & bs for i in rws):
                continue
            det = rdl.pdet([[rdl.entry_poly(M, col_row[c], k, p) for k in bl] for c in bl], p)
            need = set().union(*(rdl.row_vars(rows[i]) for i in rws)) - bs - ({one} if one is not None else set())
            if all(m == () for m in det) and det.get((), 0) % p:
                lb.append((bs, rws, need))
            elif getattr(args, "fp_certs", False) and det:
                fpb.append((bs, rws, need, det, list(bl)))
        il_cache["linblocks"] = lb
        il_cache["fpblocks"] = fpb
        il_cache["fpctx"] = (col_row, nfix, rows, Fset, p, getattr(args, "fp_time", 20.0), one)
        il_cache["refutations"] = refutations
        rec["intlift_alias"] = {str(k): v for k, v in il_cache["alias"].items()}
    phases = [(0, min(5.0, args.timeout)), (None, args.timeout)] if args.intlift else [(None, args.timeout)]
    defrow = {w: col_row[w] - nfix for w in col_row if col_row[w] >= nfix}
    while progress and left() > 0 and not (args.intlift and all(t in W for t in targets)):
        progress = False
        if args.intlift and intlift_round(ctx, W, args, left, il_cache, cert_steps, steps):
            progress = True
        if args.intlift and getattr(args, "ec", "") and ec_round(ctx, W, args, il_cache, cert_steps, steps, defrow):
            progress = True
            continue
        for max_hop, qtimeout in phases:
          for b in order:
            if left() <= 0:
                rec["budget_exhausted"] = True
                break
            if args.intlift and all(t in W for t in targets):
                break                 # every target determined
            B = set(b) - W
            if not B:
                continue
            if args.intlift and B <= set().union(*pending.values()) if pending else False:
                continue              # waits for an integer-lift step
            last = None
            whole = ("whole", set(range(n)) - W - B, list(range(len(rows))))
            if args.whole:
                hoods = [whole]
            elif args.hybrid >= 0:     # at most hybrid + 1 local hops, then the whole system
                hoods = [hd for hd in neighbourhoods(B, W, rows, touching, args.max_aux)
                         if hd[0] <= args.hybrid] + [whole]
            else:
                hoods = neighbourhoods(B, W, rows, touching, args.max_aux)
            if max_hop is not None and not args.whole:
                hoods = list(itertools.islice(hoods, 1))      # cheap pass: rows over W u B only
            for hop, A, rs in hoods:
                if not rs and any(touching.get(j) for j in B):
                    continue                  # a wire no row mentions is queried with no rows
                if left() <= 0:
                    rec["budget_exhausted"] = True
                    break
                st, model, secs = two_copy([rows[i] for i in rs], [], W, B, p, min(qtimeout, left()), one,
                                           cv())
                qstats.append((len(rs), st, secs))
                last = (hop, A, rs, st, model, secs)
                if st == "unsat":
                    break
            if last is None:
                continue
            hop, A, rs, st, model, secs = last
            if st == "timeout" and args.dump_undetermined:
                timeouts.append({"block": [names.get(j, f"w{j}") for j in sorted(B)], "hop": hop,
                                 "rows": len(rs), "phase": "cheap" if max_hop is not None else "full"})
            cone = []
            if st == "sat":       # add the shared cone of the W-wires the query reads
                Wused = {j for i in rs for j in rdl.row_vars(rows[i])} & W
                cone = [] if hop == "whole" else shared_cone(Wused, W, Fset, rows, defining)
                if cone and left() > 0:
                    st, model, secs2 = two_copy([rows[i] for i in rs], [rows[i] for i in cone],
                                                W, B, p, min(qtimeout, left()), one, cv())
                    qstats.append((len(rs) + len(cone), st, secs2))
                    secs += secs2
                if st == "sat":
                    candidates[tuple(sorted(B))] = {"block": sorted(B), "hop": hop, "aux": len(A),
                                                    "rows": len(rs), "cone": len(cone), "model": model}
            if st == "unsat":
                readW = {j for i in list(rs) + list(cone) for j in rdl.row_vars(rows[i])} & W
                used_c = sorted(readW & const)
                if args.constants and readW <= const:
                    const |= B
                W |= B
                steps.append({"block": sorted(B), "hop": hop, "aux": len(A), "rows": len(rs),
                              "shared_rows": len(cone), "seconds": round(secs, 3)})
                cert_steps.append({"kind": "two-copy", "block": sorted(B), "rows": list(rs),
                                   "shared_rows": list(cone),
                                   **({"constants": used_c} if args.constants and used_c else {})})
                progress = True
                if args.intlift:
                    intlift_round(ctx, W, args, left, il_cache, cert_steps, steps)
                    if getattr(args, "ec", ""):
                        ec_round(ctx, W, args, il_cache, cert_steps, steps, defrow)
        if args.intlift and not progress and left() > 0:
            if intlift_round(ctx, W, args, left, il_cache, cert_steps, steps, final=True):
                progress = True
            elif pending and set().union(*pending.values()) - W:
                pending.clear()       # nothing left for the integer lift: query the waiting blocks
                progress = True

    if "ec" in il_cache:
        e = il_cache["ec"]
        rec["ec"] = {"info": e.get("info"), "unemitted": len(e["plan"] or []),
                     "emitted": len(e["emitted"]), "blocked": e.get("blocked")}
        if rec["ec"]["blocked"]:
            bl = dict(rec["ec"]["blocked"])
            for k in ("lam",):
                if k in bl:
                    bl[k] = names.get(bl[k], bl[k])
            if "inputs_missing" in bl:
                bl["inputs_missing"] = [names.get(j, j) for j in bl["inputs_missing"]]
            if bl.get("point"):
                bl["point"] = [names.get(j, j) for j in bl["point"]]
            for k in ("missing_constants", "missing_in_W"):
                if k in bl:
                    bl[k] = [names.get(j, j) for j in bl[k]]
            rec["ec"]["blocked"] = bl
    rec["two_copy_steps"] = [dict(s) for s in steps]
    rec["variant"] = "whole" if args.whole else f"hybrid{args.hybrid}" if args.hybrid >= 0 else "local"
    rec["queries"] = {"count": len(qstats), "max_rows": max((q[0] for q in qstats), default=0),
                      "mean_rows": round(sum(q[0] for q in qstats) / len(qstats), 1) if qstats else 0,
                      "solver_seconds": round(sum(q[2] for q in qstats), 3),
                      "by_status": {k: sum(q[1] == k for q in qstats) for k in ("unsat", "sat", "unknown", "timeout")},
                      "fixpoint_seconds": round(time.perf_counter() - t0, 3)}
    outs_det = [o for o in targets if o in W]
    rec["outputs_determined"] = f"{len(outs_det)}/{len(targets)}"
    rec["proved_outputs_unique"] = len(outs_det) == len(targets)
    und = sorted(names.get(j, f"w{j}") for j in set(range(n)) - W)
    rec["undetermined_count"] = len(und)
    rec["undetermined_wires"] = und[:12] if not args.dump_undetermined else und
    if args.dump_undetermined:
        rec["timeout_blocks"] = timeouts
    # discrete pairs from the remaining sat models
    pairs = []
    for c in candidates.values():
        if set(c["block"]) <= W:
            continue
        if left() <= 0:
            rec["budget_exhausted"] = True
            pairs.append({"block": [names.get(j, f"w{j}") for j in c["block"]], "hop": c["hop"],
                          "aux": c["aux"], "rows": c["rows"], "cone": c["cone"],
                          "pair_check": "not completed: budget"})
            continue
        xs = []
        for side in (1, 2):
            x, why = complete_copy(c["model"], side, n, blocks, D, col_row, nfix, rows, p, rng, h, F)
            if x is None:
                break
            xs.append(x)
        verdict = ctx["check_pair"](*xs) if len(xs) == 2 else f"completion: {why}"
        pairs.append({"block": [names.get(j, f"w{j}") for j in c["block"]], "hop": c["hop"],
                      "aux": c["aux"], "rows": c["rows"], "cone": c["cone"], "pair_check": verdict,
                      **({"inputs": {nm: str(xs[0][w]) for w, nm in ctx["input_names"].items()},
                          "outputs_1": [str(xs[0][o]) for o in targets],
                          "outputs_2": [str(xs[1][o]) for o in targets]}
                         if verdict == "verified" else {})})
    rec["pairs"] = pairs
    if args.cert_dir and rec["proved_outputs_unique"]:
        def ser(row):
            return [[str(fm[0]), {str(k): str(v) for k, v in fm[1].items()}] for fm in row]
        cert = {"certificate": "output uniqueness (block two-copy)", "relation": ctx["name"],
                "prime": str(p), "wires": n, "fixed": sorted(Fset),
                "one": None if ctx["cert_rows"] else one,
                "targets": list(targets), "steps": cert_steps, "refutations": list(refutations),
                **({"ec": dict(zip(("A", "B", "order"), args.ec.split(",")))}
                   if il_cache.get("ec_used") or any(c["kind"].startswith("ec-") for c in cert_steps) else {})}
        if args.constants:
            cert["witness"] = [str(x) for x in h]
        if ctx["cert_rows"]:
            cert["rows"] = [ser(r) for r in rows]
        else:
            cert["source"] = ctx["source"]
        Path(args.cert_dir).mkdir(parents=True, exist_ok=True)
        Path(args.cert_dir, f"{ctx['name']}.twocopy.cert.json").write_text(json.dumps(cert) + "\n")
        rec["certificate"] = {"steps": len(cert_steps),
                              "two_copy": sum(st["kind"] == "two-copy" for st in cert_steps)}
    rec["status"] = ("unique" if rec["proved_outputs_unique"] else
                     "pair" if any(q["pair_check"] == "verified" for q in pairs) else "open")
    rec["budget_seconds_used"] = round(args.budget - left(), 3)
    return rec




def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--circom", default="circom")
    ap.add_argument("--bench", default="")
    ap.add_argument("--node", default="node")
    ap.add_argument("--sets", default=PROTO_SETS)
    ap.add_argument("--only", default="")
    ap.add_argument("--corpus", action="store_true",
                    help="the detection-study population (analysed in results/candidate-first.json)")
    ap.add_argument("--skip", default="")
    ap.add_argument("--timeout", type=float, default=30.0)
    ap.add_argument("--budget", type=float, default=600.0, help="seconds per circuit for the fixpoint")
    ap.add_argument("--max-aux", type=int, default=400)
    ap.add_argument("--max-block", type=int, default=8)
    ap.add_argument("--cert-dir", default="", help="write a certificate for every output-uniqueness proof")
    ap.add_argument("--hybrid", type=int, default=-1,
                    help="local hops 0..H, then one query over all rows (default: local only)")
    ap.add_argument("--whole", action="store_true",
                    help="ablation: every query uses all rows in both copies (no neighbourhood)")
    ap.add_argument("--no-queries", action="store_true",
                    help="ablation: the solver-free steps of Proposition globalunique only")
    ap.add_argument("--fp-certs", action="store_true",
                    help="with --intlift: a block linear in its wires whose determinant is not constant joins "
                         "when an F_p-root certificate (fp_root_cert.py) shows the determinant never vanishes")
    ap.add_argument("--fp-time", type=float, default=20.0, help="seconds per F_p-root search")
    ap.add_argument("--ec", default="",
                    help="with --intlift --constants: group-law steps for Montgomery curve B y^2 = x^3 + A x^2 + x, "
                         "given as A,B,ORDER (ORDER the prime order of the base points; checked by the checker)")
    ap.add_argument("--dump-undetermined", action="store_true",
                    help="record every undetermined wire and every block whose last query timed out")
    ap.add_argument("--intlift", action="store_true",
                    help="integer-lift steps: full-width bit groups (BDD alias query), other roots of "
                         "quadratic group values, injective bit groups reached in the fixpoint")
    ap.add_argument("--constants", action="store_true",
                    help="determined wires whose determining rows read only such wires take the honest "
                         "witness value in every solution; assert it in the queries")
    ap.add_argument("--intlift-timeout", type=float, default=120.0, help="seconds per BDD query")
    ap.add_argument("--intlift-nodes", type=int, default=30_000_000, help="BDD node limit per query")
    ap.add_argument("--seed", type=int, default=20261212)
    ap.add_argument("--out", default="")
    ap.add_argument("--export", default="", help="comma-separated exported relations instead of circom")
    args = ap.parse_args()
    rng = random.Random(args.seed)
    if args.export:
        results = []
        for path in args.export.split(","):
            t0 = time.perf_counter()
            try:
                rec = analyse_export(path, args, rng)
            except Exception as exc:
                rec = {"circuit": Path(path).stem, "status": f"error: {type(exc).__name__}: {exc}"[:300]}
            rec["seconds"] = round(time.perf_counter() - t0, 2)
            results.append(rec)
            print(json.dumps({k: rec.get(k) for k in ("circuit", "status", "outputs_determined", "W0",
                                                       "budget_exhausted", "seconds")}), flush=True)
            for q in rec.get("pairs", []):
                print("    pair", json.dumps(q)[:600], flush=True)
        if args.out:
            Path(args.out).write_text(json.dumps(results, indent=1) + "\n")
        return
    only = set(filter(None, args.only.split(",")))
    if args.corpus:
        cf = json.load(open(Path(__file__).resolve().parent / "results/candidate-first.json"))
        only |= {r["circuit"] for r in cf if r.get("status") == "analysed"}
    skip = set(filter(None, args.skip.split(",")))
    results = []
    for setname in args.sets.split(","):
        for src in sorted((Path(args.bench) / setname).glob("*.circom")):
            if src.stem not in only or src.stem in skip:
                continue
            t0 = time.perf_counter()
            try:
                rec = dict(analyse(src, args, rng), set=setname)
            except Exception as exc:
                rec = {"circuit": src.stem, "set": setname, "status": f"error: {type(exc).__name__}: {exc}"[:300]}
            rec["seconds"] = round(time.perf_counter() - t0, 2)
            results.append(rec)
            print(json.dumps({k: rec.get(k) for k in ("circuit", "status", "outputs_determined", "W0",
                                                       "budget_exhausted", "seconds")}), flush=True)
            for s in rec.get("two_copy_steps", []):
                print("    step", json.dumps(s), flush=True)
            for q in rec.get("pairs", []):
                print("    pair", json.dumps(q)[:400], flush=True)
    if args.out:
        Path(args.out).write_text(json.dumps(results, indent=1) + "\n")


if __name__ == "__main__":
    import threading
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1 << 29)
    t = threading.Thread(target=main)
    t.start()
    t.join()
