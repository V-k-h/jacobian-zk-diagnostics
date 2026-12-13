#!/usr/bin/env python3
"""The full pipeline and its parts under one budget per circuit, against Picus and zkFuzz.

    pipeline_ablation.py run BENCH OUTDIR [--budget 90]
    pipeline_ablation.py summarize OUT.json OUTDIR

Population: the 66 corpus circuits of the matched comparison (results/candidate-first.json,
analysed). Every arm gets the same budget per circuit, counted from the compiled relation on (the
honest witness, the decomposition, every solver call and every pair completion count), one circuit
at a time on one machine, 20 s per solver query, 6 GiB:

  propagation  the solver-free steps of Proposition globalunique (block_two_copy.py --no-queries)
  two-copy     those steps plus block-local two-copy queries and their re-checked pairs
               (block_two_copy.py)
  determinants the rank-drop locus: block determinants solved on their cones, re-checked pairs,
               second roots, and Proposition globalunique (rank_drop_locus.py)
  full         determinants first; if they leave the circuit open, two-copy in the budget left,
               measured from the wall clock of the determinant run (compilation included)

A circuit counts as decided by an arm when it proves the declared outputs unique or exhibits a pair
that passes the corpus check (both satisfy every row, same inputs, different outputs) within the
budget. A witness at which the Jacobian is rank-deficient counts only if the pointwise diagnostic
flags and certifies it there (results/candidate-first.json, the honest-witness columns). Picus and
zkFuzz are the 90 s runs of tool_comparison.py on the same machine (results/tool-comparison-90-*).
"""
import argparse
import collections
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CAP, QUERY = "6G", "20"


def population():
    cf = json.load(open(HERE / "results/candidate-first.json"))
    return [r for r in cf if r.get("status") == "analysed"]


def one(tool, bench, st, stem, budget, out, extra=()):
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={CAP}",
           "timeout", str(int(budget) + 30), sys.executable, str(HERE / tool),
           "--circom", "circom", "--bench", str(bench), "--sets", st, "--only", stem, "--timeout", QUERY,
           "--budget", str(budget), "--out", str(out), *extra]
    t0 = time.perf_counter()
    r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
    wall = time.perf_counter() - t0
    try:
        rec = json.load(open(out))[0]
    except (OSError, ValueError, IndexError):
        rec = {"set": st, "circuit": stem, "status": f"killed or failed (exit {r.returncode})"}
    rec["wall_seconds"] = round(wall, 3)
    Path(out).write_text(json.dumps([rec]) + "\n")
    return rec


def decided_det(rec, budget):
    if rec.get("status") != "analysed":
        return None
    t = [rec.get("first_pair_seconds"), rec.get("proof_seconds")]
    t = [x for x in t if x is not None and x <= budget]
    if not t:
        return None
    return "pair" if rec.get("first_pair_seconds") is not None and rec["first_pair_seconds"] == min(t) else "unique"


def decided_tc(rec):
    return rec.get("status") if rec.get("status") in ("unique", "pair") else None


def run(bench, outdir, budget, arms=("propagation", "two-copy", "determinants", "full")):
    out = Path(outdir)
    for d in ("propagation", "two-copy", "determinants", "full-two-copy"):
        (out / d).mkdir(parents=True, exist_ok=True)
    for r in population():
        st, stem = r["set"], r["circuit"]
        f = lambda d: out / d / f"{st}__{stem}.json"
        if "propagation" in arms and not f("propagation").exists():
            one("block_two_copy.py", bench, st, stem, budget, f("propagation"), ["--no-queries"])
        if "two-copy" in arms and not f("two-copy").exists():
            one("block_two_copy.py", bench, st, stem, budget, f("two-copy"))
        if not f("determinants").exists():
            one("rank_drop_locus.py", bench, st, stem, budget, f("determinants"))
        det = json.load(open(f("determinants")))[0]
        if "full" in arms and not f("full-two-copy").exists() and not decided_det(det, budget):
            rest = budget - det["wall_seconds"]
            if rest > 1:
                one("block_two_copy.py", bench, st, stem, rest, f("full-two-copy"))
            else:
                f("full-two-copy").write_text(json.dumps([{"status": "no budget left"}]) + "\n")
        print(stem, flush=True)
    print("ALL DONE", flush=True)


def summarize(outfile, outdir, budget):
    out = Path(outdir)
    # the baselines rerun one circuit at a time (-solo), as the arms here; else the concurrent runs
    res = lambda stem: HERE / "results" / (stem + "-solo.json" if (HERE / "results" / (stem + "-solo.json")).exists()
                                          else stem + ".json")
    picus = {(r["set"], r["circuit"]): r for r in json.load(open(res("tool-comparison-90-picus")))["results"]}
    fuzz = {}
    for s in (1, 2, 3):
        for r in json.load(open(res(f"tool-comparison-90-zkfuzz-s{s}")))["results"]:
            fuzz.setdefault((r["set"], r["circuit"]), []).append(r)
    rows = []
    for r in population():
        k = (r["set"], r["circuit"])
        f = lambda d: out / d / f"{k[0]}__{k[1]}.json"
        load = lambda d: json.load(open(f(d)))[0] if f(d).exists() else {}
        prop, tc, det, ftc = load("propagation"), load("two-copy"), load("determinants"), load("full-two-copy")
        pointwise = "pair" if r.get("flagged_honest") and r.get("certified_honest") else None
        v = {"propagation": decided_tc(prop) if decided_tc(prop) == "unique" else None,
             "two-copy": decided_tc(tc),
             "determinants": decided_det(det, budget) or (pointwise if det.get("status") == "rank-deficient-at-honest-witness" else None)}
        v["full"] = v["determinants"] or decided_tc(ftc)
        pk = picus.get(k, {}).get("90", {}).get("picus", {})
        v["picus"] = "unique" if pk.get("verdict") == "safe" else "pair" if pk.get("check") == "verified" else None
        zs = [z.get("90", {}).get("zkfuzz", [{}])[0] for z in fuzz.get(k, [])]
        v["zkfuzz (all seeds)"] = "pair" if zs and all(z.get("check") == "verified" for z in zs) else None
        secs = {"propagation": prop.get("wall_seconds"), "two-copy": tc.get("wall_seconds"),
                "determinants": det.get("wall_seconds"),
                "full": (det.get("wall_seconds") or 0) + (ftc.get("wall_seconds") or 0),
                "picus": pk.get("seconds"),
                "zkfuzz (all seeds)": sum((z.get("seconds") or 0) for z in zs) / max(1, len(zs))}
        rows.append({"set": k[0], "circuit": k[1], "label": r["label"], "verdicts": v, "seconds": secs})
    arms = ["propagation", "two-copy", "determinants", "full", "picus", "zkfuzz (all seeds)"]
    table = {}
    for arm in arms:
        by = collections.defaultdict(collections.Counter)
        for row in rows:
            by[row["label"]][row["verdicts"][arm] or "open"] += 1
        table[arm] = {lab: dict(c) for lab, c in by.items()}
        table[arm]["decided"] = sum(1 for row in rows if row["verdicts"][arm])
        table[arm]["wall_seconds"] = round(sum(row["seconds"].get(arm) or 0 for row in rows), 1) if arm in rows[0]["seconds"] else None
    only = {f"{a} not {b}": [row["circuit"] for row in rows if row["verdicts"][a] and not row["verdicts"][b]]
            for a in arms for b in arms if a != b}
    clash = [row["circuit"] for row in rows if {"unique", "pair"} <= set(row["verdicts"].values())]
    res = {"budget": budget, "population": len(rows), "table": table, "decided_by_one_not_other": only,
           "contradictions": clash, "circuits": rows}
    Path(outfile).write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps({"table": table, "contradictions": clash}, indent=1))
    for k, v in only.items():
        if v and ("full" in k or "picus" in k):
            print(k, len(v), v)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("run"); a.add_argument("bench"); a.add_argument("outdir")
    s = sub.add_parser("summarize"); s.add_argument("out"); s.add_argument("outdir")
    for x in (a, s):
        x.add_argument("--budget", type=float, default=90.0)
    a.add_argument("--arms", default="propagation,two-copy,determinants,full",
                   help="comma-separated; the determinant run is always made (full reuses it)")
    args = ap.parse_args()
    if args.cmd == "run":
        run(args.bench, args.outdir, args.budget, tuple(args.arms.split(",")))
    else:
        summarize(args.out, args.outdir, args.budget)


if __name__ == "__main__":
    main()
