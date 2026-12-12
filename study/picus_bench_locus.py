#!/usr/bin/env python3
"""The rank-drop locus on every circuit of the Picus benchmark distribution.

    picus_bench_locus.py run BENCH OUTDIR SET[,SET...] [--workers 4] [--minor]
    picus_bench_locus.py rerun-minor BENCH FIRSTDIR OUTDIR [--workers 4]
    picus_bench_locus.py summarize BENCH FIRSTDIR MINORDIR OUT.json

`run` starts one rank_drop_locus.py process per circuit file, each under a 6 GiB memory cap
(systemd-run --scope) and a 20-minute wall limit, with 20 s per degeneracy condition and at most
150,000 rows.  `rerun-minor` repeats, in maximal-minor mode, every circuit the first pass left
rank-deficient at its honest witness.  `summarize` merges both passes into one record per circuit
(without solver stderr, which carries local paths) and the counts quoted in the paper.
"""
import argparse, collections, glob, gzip, json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CAP, WALL, COND, ROWS = "6G", "1200", "20", "150000"


def out_name(outdir, st, stem):
    return Path(outdir) / f"{st.replace('/', '--')}__{stem}.json"


def launch(bench, outdir, jobs, workers, minor, circom):
    Path(outdir).mkdir(parents=True, exist_ok=True)

    def one(job):
        st, stem = job
        out = out_name(outdir, st, stem)
        if out.exists():
            return
        cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={CAP}", "timeout", WALL,
               sys.executable, str(HERE / "rank_drop_locus.py"), "--circom", circom, "--bench", str(bench),
               "--sets", st, "--only", stem, "--timeout", COND, "--max-rows", ROWS, "--out", str(out)]
        if minor:
            cmd.insert(-2, "--minor")
        r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
        if not out.exists():
            out.write_text(json.dumps([{"set": st, "circuit": stem,
                                        "status": f"killed or failed (exit {r.returncode})"}]) + "\n")
        print(st, stem, flush=True)

    with ThreadPoolExecutor(workers) as ex:
        list(ex.map(one, jobs))
    print("ALL DONE", len(jobs), flush=True)


def records(d):
    return [r for f in sorted(glob.glob(str(Path(d) / "*.json"))) for r in json.load(open(f))]


def has_main(bench, r):
    src = Path(bench) / r["set"] / (r["circuit"] + ".circom")
    return src.exists() and "component main" in src.read_text(errors="ignore")


def summarize(first, minor, out, bench):
    recs = records(first)
    mrecs = {(r["set"], r["circuit"]): r for r in records(minor)} if minor else {}
    rows, count = [], collections.Counter()
    for r in recs:
        r = {k: v for k, v in r.items() if k != "stderr_tail"}
        if r["status"] == "compile-failed" and not has_main(bench, r):
            count["include file (no main component)"] += 1
            continue
        m = mrecs.get((r["set"], r["circuit"]))
        if m is not None:
            r["minor_mode"] = {k: v for k, v in m.items() if k not in ("stderr_tail", "set", "circuit")}
        gu = (r.get("global_uniqueness") or {}).get("proved")
        pairs = bool(r.get("discrete_pairs")) or any(c.get("pair_check") == "verified"
                                                     for c in r.get("conditions", []))
        if r["status"] == "analysed":
            count["analysed"] += 1
            count["analysed: proved globally unique"] += bool(gu)
            count["analysed: verified pair"] += pairs
        else:
            count[r["status"]] += 1
            if r.get("honest_rT"):
                count["rank-deficient with r_T > 0 (flagged at the honest witness)"] += 1
            if m is not None:
                count[f"minor mode: {m['status']}"] += 1
                if (m.get("global_uniqueness") or {}).get("proved"):
                    count["minor mode: proved globally unique on the component"] += 1
                if m.get("discrete_pairs") or any(c.get("pair_check") == "verified"
                                                  for c in m.get("conditions", [])):
                    count["minor mode: verified pair"] += 1
        rows.append(r)
    count["entry circuits"] = len(rows)
    with (gzip.open(out, "wt") if str(out).endswith(".gz") else open(out, "w")) as fh:
        json.dump({"counts": dict(sorted(count.items())), "circuits": rows}, fh, indent=1)
    for k, v in sorted(count.items()):
        print(f"{v:5d}  {k}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("run"); a.add_argument("bench"); a.add_argument("outdir"); a.add_argument("sets")
    a.add_argument("--workers", type=int, default=4); a.add_argument("--minor", action="store_true")
    a.add_argument("--circom", default="circom")
    b = sub.add_parser("rerun-minor"); b.add_argument("bench"); b.add_argument("first"); b.add_argument("outdir")
    b.add_argument("--workers", type=int, default=4); b.add_argument("--circom", default="circom")
    c = sub.add_parser("summarize"); c.add_argument("bench"); c.add_argument("first"); c.add_argument("minor")
    c.add_argument("out")
    args = ap.parse_args()
    if args.cmd == "run":
        jobs = [(st, src.stem) for st in args.sets.split(",")
                for src in sorted((Path(args.bench) / st).glob("*.circom"))]
        launch(args.bench, args.outdir, jobs, args.workers, args.minor, args.circom)
    elif args.cmd == "rerun-minor":
        jobs = sorted({(r["set"], Path(f).name.split("__", 1)[1][:-5])
                       for f in glob.glob(str(Path(args.first) / "*.json")) for r in json.load(open(f))
                       if r["status"] == "rank-deficient-at-honest-witness"})
        launch(args.bench, args.outdir, jobs, args.workers, True, args.circom)
    else:
        summarize(args.first, args.minor, args.out, args.bench)


if __name__ == "__main__":
    main()
