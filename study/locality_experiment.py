#!/usr/bin/env python3
"""Does locality matter? Block-local two-copy queries against whole-system queries and Picus.

    locality_experiment.py run BENCH OUTDIR VARIANT [--workers 2] [--budget 120]
    locality_experiment.py picus BENCH PICUS OUTDIR [--workers 2] [--budget 120]
    locality_experiment.py summarize OUT.json DIR [DIR ...]

The population is every circuit of the Picus benchmark distribution (the 21 sets beyond the corpus)
that the rank-drop locus reached with an honest witness: analysed, rank-deficient at the witness, or
stopped by its 20-minute limit (results/rank-drop-locus-picus-bench.json.gz). VARIANT is `local`
(hop neighbourhoods only), `whole` (every query over all rows, as Picus forms its queries) or
`hybrid1` (two local hops, then all rows). Every run has the same budget per circuit, 20 s per
solver query, and a 6 GiB memory cap; upstream Picus gets the same budget and cap. Every pair, from
either tool, is re-checked by the same evaluation (both satisfy, same inputs, different outputs).
"""
import argparse, collections, gzip, json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CAP, QUERY = "6G", "20"
POP = {"analysed", "rank-deficient-at-honest-witness", "killed or failed (exit 124)",
       "killed or failed (exit 143)"}


def population():
    d = json.load(gzip.open(HERE / "results/rank-drop-locus-picus-bench.json.gz"))
    return [(r["set"], r["circuit"]) for r in d["circuits"] if r["status"] in POP]


def out_name(outdir, st, stem):
    return Path(outdir) / f"{st.replace('/', '--')}__{stem}.json"


def pool(jobs, workers, one):
    with ThreadPoolExecutor(workers) as ex:
        list(ex.map(one, jobs))
    print("ALL DONE", len(jobs), flush=True)


def run(bench, outdir, variant, workers, budget, circom):
    Path(outdir).mkdir(parents=True, exist_ok=True)
    flag = {"local": [], "whole": ["--whole"], "hybrid1": ["--hybrid", "1"]}[variant]

    def one(job):
        st, stem = job
        out = out_name(outdir, st, stem)
        if out.exists():
            return
        cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={CAP}",
               "timeout", str(int(budget) + 300), sys.executable, str(HERE / "block_two_copy.py"),
               "--circom", circom, "--bench", str(bench), "--sets", st, "--only", stem,
               "--timeout", QUERY, "--budget", str(budget), "--out", str(out)] + flag
        r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
        if not out.exists():
            out.write_text(json.dumps([{"set": st, "circuit": stem, "variant": variant,
                                        "status": f"killed or failed (exit {r.returncode})"}]) + "\n")
        print(variant, st, stem, flush=True)

    pool(population(), workers, one)


def picus_one(bench, picus, st, stem, out, budget, circom):
    from tool_comparison import Circuit, run_picus
    rec = {"set": st, "circuit": stem, "variant": "picus"}
    with tempfile.TemporaryDirectory() as td:
        circ = Circuit(Path(bench) / st / f"{stem}.circom", circom, td)
        if not circ.ok:
            rec["status"] = "compile-failed"
        else:
            rec["rows"] = len(circ.rows)
            pk = run_picus(circ, picus, budget, dict(os.environ), CAP)
            rec.update(picus=pk, seconds=pk.get("seconds"))
            v, chk = pk.get("verdict"), pk.get("check")
            rec["status"] = ("unique" if v == "safe" else "pair" if chk == "verified" else
                             "cex-not-verified" if v == "underconstrained" else "open")
    Path(out).write_text(json.dumps([rec]) + "\n")


def picus(bench, picus_dir, outdir, workers, budget, circom):
    import shutil
    if not shutil.which("racket"):
        sys.exit("racket is not on PATH (run-picus calls it): every Picus run would exit 127")
    Path(outdir).mkdir(parents=True, exist_ok=True)
    head = subprocess.run(["git", "-C", picus_dir, "rev-parse", "--short", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    (Path(outdir) / "META").write_text(json.dumps({"picus_commit": head, "budget": budget}) + "\n")

    def one(job):
        st, stem = job
        out = out_name(outdir, st, stem)
        if out.exists():
            return
        cmd = ["timeout", str(int(budget) + 300), sys.executable, str(HERE / __file__), "picus-one",
               str(bench), picus_dir, st, stem, str(out), "--budget", str(budget), "--circom", circom]
        r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
        if not out.exists():
            out.write_text(json.dumps([{"set": st, "circuit": stem, "variant": "picus",
                                        "status": f"killed or failed (exit {r.returncode})"}]) + "\n")
        print("picus", st, stem, flush=True)

    pool(population(), workers, one)


def summarize(out, dirs, budget=120.0):
    """A verdict counts only if it was reached within the budget: Picus is killed at the budget,
    and a run of ours whose last query or pair completion ended past it (budget_seconds_used, at most
    about a second over) is counted as open, so both tools are held to the same cutoff."""
    table = collections.defaultdict(dict)
    for d in dirs:
        for f in sorted(Path(d).glob("*.json")):
            for r in json.load(open(f)):
                v = r.get("variant") or Path(d).name
                st = r.get("status", "")
                if st in ("unique", "pair") and (r.get("budget_seconds_used") or 0) > budget:
                    st = "open"
                table[(r["set"], r["circuit"])][v] = {
                    "status": st if st in ("unique", "pair", "open", "cex-not-verified") else "not-run: " + st,
                    "seconds": r.get("seconds"), "queries": r.get("queries"),
                    "budget_exhausted": r.get("budget_exhausted")}
    variants = sorted({v for row in table.values() for v in row})
    counts = {v: collections.Counter(row[v]["status"] if v in row else "missing" for row in table.values())
              for v in variants}
    decided = lambda row, v: v in row and row[v]["status"] in ("unique", "pair")
    only = {f"{a} not {b}": sorted(f"{k[0]}/{k[1]}" for k, row in table.items()
                                   if decided(row, a) and not decided(row, b))
            for a in variants for b in variants if a != b}
    clash = sorted(f"{k[0]}/{k[1]}" for k, row in table.items()
                   if {row[v]["status"] for v in variants if v in row} >= {"unique", "pair"})
    res = {"population": len(table), "counts": {v: dict(c) for v, c in counts.items()},
           "decided_by_one_not_other": only, "contradictions": clash,
           "circuits": [{"set": k[0], "circuit": k[1], **row} for k, row in sorted(table.items())]}
    Path(out).write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps({k: res[k] for k in ("population", "counts", "contradictions")}, indent=1))
    for k, v in only.items():
        print(k, len(v), v[:12])


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("run"); a.add_argument("bench"); a.add_argument("outdir"); a.add_argument("variant")
    b = sub.add_parser("picus"); b.add_argument("bench"); b.add_argument("picus"); b.add_argument("outdir")
    c = sub.add_parser("picus-one"); c.add_argument("bench"); c.add_argument("picus"); c.add_argument("set")
    c.add_argument("stem"); c.add_argument("out")
    s = sub.add_parser("summarize"); s.add_argument("out"); s.add_argument("dirs", nargs="+")
    s.add_argument("--budget", type=float, default=120.0)
    for x in (a, b, c):
        x.add_argument("--budget", type=float, default=120.0)
        x.add_argument("--circom", default="circom")
    for x in (a, b):
        x.add_argument("--workers", type=int, default=2)
    args = ap.parse_args()
    if args.cmd == "run":
        run(args.bench, args.outdir, args.variant, args.workers, args.budget, args.circom)
    elif args.cmd == "picus":
        picus(args.bench, args.picus, args.outdir, args.workers, args.budget, args.circom)
    elif args.cmd == "picus-one":
        picus_one(args.bench, args.picus, args.set, args.stem, args.out, args.budget, args.circom)
    else:
        summarize(args.out, args.dirs, args.budget)


if __name__ == "__main__":
    main()
