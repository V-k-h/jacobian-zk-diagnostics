#!/usr/bin/env python3
"""ConsCS (Jiang, Peng, Chu, Luo, ICSE 2025) on the 66 corpus circuits, under the budget of the
ablation: one circuit at a time, 90 s, 6 GiB, the same circom --O0 compilation.

    conscs_comparison.py CONSCS_DIR CONSCS_PYTHON BENCH [--budget 90] [--out FILE]

CONSCS_DIR is a checkout of https://github.com/jinan789/ConsCS (analyze_circuit.py, full framework:
flags 111, BPG depth 4); CONSCS_PYTHON an interpreter with its pinned sympy 1.11.1 and z3-solver
4.12.1. ConsCS's verdicts are its own claims, as Picus's are; a counterexample counts only if it
passes the corpus check of tool_comparison.py (both assignments satisfy every row, agree on every
declared input, and differ on a declared output).
"""
import argparse
import ast
import json
import re
import tempfile
from pathlib import Path

from tool_comparison import Circuit, run_budgeted

HERE = Path(__file__).resolve().parent


def population():
    cf = json.load(open(HERE / "results/candidate-first.json"))
    return [r for r in cf if r.get("status") == "analysed"]


def parse_log(text):
    res = re.search(r"\*\* result: (.*)", text)
    cex = re.search(r"\*\* counterexample: (.*)", text)
    return (res.group(1).strip() if res else None), (cex.group(1).strip() if cex else None)


def check_cex(circ, cex_text):
    """ConsCS records {target: (assignment, assignment)} with wire -> value, the constant wire
    omitted. Returns the corpus check's verdict on the first pair."""
    try:
        cex = ast.literal_eval(cex_text)
    except (ValueError, SyntaxError):
        return "unparsed counterexample"
    if not cex:
        return "no counterexample"
    a_map, b_map = next(iter(cex.values()))
    vec = lambda m: [1] + [int(m.get(j, 0)) % circ.p for j in range(1, circ.n)]
    missing = [j for j in range(1, circ.n) if j not in a_map or j not in b_map]
    if missing:
        return f"incomplete assignment ({len(missing)} wires)"
    return circ.check_pair(vec(a_map), vec(b_map))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("conscs")
    ap.add_argument("python")
    ap.add_argument("bench")
    ap.add_argument("--budget", type=float, default=90.0)
    ap.add_argument("--mem", default="6G")
    ap.add_argument("--only", default="")
    ap.add_argument("--out", default="conscs-90.json")
    args = ap.parse_args()
    only = set(filter(None, args.only.split(",")))
    out = []
    for r in population():
        st, stem = r["set"], r["circuit"]
        if only and stem not in only:
            continue
        rec = {"set": st, "circuit": stem, "label": r["label"]}
        with tempfile.TemporaryDirectory() as td:
            circ = Circuit(Path(args.bench) / st / f"{stem}.circom", "circom", td)
            if not circ.ok:
                out.append(dict(rec, status="compile-failed"))
                continue
            log, logc = Path(td) / "conscs.log", Path(td) / "conscs-contrib.log"
            cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={args.mem}",
                   args.python, str(Path(args.conscs) / "analyze_circuit.py"), str(circ.r1cs),
                   str(log), str(logc), "111", "4"]
            rc, _, secs = run_budgeted(cmd, args.budget, cwd=args.conscs, marker=str(circ.r1cs))
            rec.update(seconds=round(secs, 3), exit_code=rc)
            text = log.read_text() if log.exists() else ""
            result, cex_text = parse_log(text)
            rec["result"] = (("error (ConsCS raised an exception)" if result == "" else result)
                             if rc is not None else "timeout (killed at the budget)")
            if rc is not None and result and "UNDER" in result:
                rec["check"] = check_cex(circ, cex_text or "")
            verdict = rec["result"] or ""
            rec["status"] = ("unique" if verdict.startswith("CONSTRAINED") else
                             "pair" if rec.get("check") == "verified" else
                             "cex-not-verified" if "UNDER" in verdict else "open")
        out.append(rec)
        print(json.dumps({k: rec.get(k) for k in ("circuit", "label", "status", "result", "check", "seconds")}),
              flush=True)
    (HERE / "results" / args.out).write_text(json.dumps({"budget": args.budget, "results": out}, indent=1) + "\n")


if __name__ == "__main__":
    main()
