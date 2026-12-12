#!/usr/bin/env python3
"""Summarise tool_comparison.py outputs by solver label (Table matched in the paper).

  python3 tool_comparison_summary.py results/tool-comparison-*.json

A tool detects a circuit at a budget when it returns a counterexample that passes the independent
check; zkFuzz counts are given as (detected by at least one seed, by all seeds). Picus proofs of
safety are counted separately. Invalid counterexamples (failing the check) are listed.
"""
import json
import sys
from collections import defaultdict


def main():
    recs = defaultdict(dict)
    for f in sys.argv[1:]:
        for r in json.load(open(f))["results"]:
            cur = recs[(r["set"], r["circuit"])]
            for k, v in r.items():
                if k == "matched" or k.isdigit():
                    e = cur.setdefault(k, {"budget_seconds": v["budget_seconds"], "zkfuzz": []})
                    if "picus" in v:
                        e["picus"] = v["picus"]
                    e["zkfuzz"] += v.get("zkfuzz", [])
                else:
                    cur[k] = v
    budgets = sorted({b for r in recs.values() for b in r if b == "matched" or b.isdigit()},
                     key=lambda b: (b != "matched", b))
    labels = ["safe", "underconstrained-verified", "solver-timeout", "cex-does-not-verify", "unknown"]
    table = {}
    invalid = []
    for (st, c), r in sorted(recs.items()):
        lab = r["label"]
        if lab == "underconstrained-verified" and r.get("constraints") == 0:
            lab = "underconstrained-verified (zero constraints)"
        row = table.setdefault(lab, defaultdict(int))
        row["n"] += 1
        row["diag_flagged"] += r["diagnostic"]["flagged"]
        row["diag_proved"] += r["diagnostic"]["certified"]
        for b in budgets:
            e = r.get(b, {})
            pk = e.get("picus")
            if pk:
                row[f"picus_{b}_detect"] += pk.get("check") == "verified"
                row[f"picus_{b}_safe"] += pk.get("verdict") == "safe"
                row[f"picus_{b}_timeout"] += pk.get("verdict") == "timeout"
                if pk.get("verdict") == "underconstrained" and pk.get("check") != "verified":
                    invalid.append(("picus", b, c, pk.get("check")))
            zk = e.get("zkfuzz", [])
            if zk:
                ok = [z.get("check") == "verified" for z in zk]
                row[f"zkfuzz_{b}_any"] += any(ok)
                row[f"zkfuzz_{b}_all"] += all(ok)
                for z in zk:
                    if z["verdict"].startswith("UnderConstrained") and z.get("check") != "verified":
                        invalid.append(("zkfuzz", b, c, z.get("check"), z["seed"]))
                    if not z["verdict"].startswith("UnderConstrained") and z["verdict"] not in ("timeout", "no-counterexample"):
                        invalid.append(("zkfuzz-other-flag", b, c, z["verdict"], z["seed"]))
    order = labels + sorted(set(table) - set(labels))
    for lab in order:
        if lab in table:
            print(lab, dict(table[lab]))
    print("not counted (failed the independent check, or another flag):")
    for x in invalid:
        print("  ", x)
    tot = defaultdict(float)
    for r in recs.values():
        for b in budgets:
            e = r.get(b, {})
            if "picus" in e:
                tot[f"picus_{b}_s"] += e["picus"]["seconds"]
            for z in e.get("zkfuzz", []):
                tot[f"zkfuzz_{b}_s"] += z["seconds"]
        tot["diag_s"] += r["diagnostic"]["seconds"]
    print("total seconds:", {k: round(v, 1) for k, v in tot.items()})


if __name__ == "__main__":
    main()
