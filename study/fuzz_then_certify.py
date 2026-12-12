#!/usr/bin/env python3
"""The diagnostic at a fuzzer's witnesses: zkFuzz finds a pair, rank and the certificates classify it.

For every circuit on which tool_comparison.py recorded a verified zkFuzz counterexample, zkFuzz is
rerun with the recorded seed on a scratch copy of the source, the pair (circom's honest witness a,
zkFuzz's assignment b) is re-checked exactly as in tool_comparison.py, and the study's diagnostic
runs at both witnesses with the solver's query (declared outputs as targets, every declared input
conditioned):

  rank      nullity and r_T over the outputs at a and at b;
  line      the affine-line certificate (complete search when the nullity is at most 2, kernel-basis
            directions otherwise) at a and at b;
  Thm E     Theorem langweil when no line is certified;
  b - a     whether the difference is a tangent vector at a, and whether it spans a certified line.

A certified line or a Theorem E bound turns the fuzzer's two values into at least p/(2 delta)
values (p, for a line) of a moving output.

  python3 fuzz_then_certify.py --circom <circom> --bench <corpus>/benchmarks --zkfuzz <bin> \\
      results/tool-comparison-matched.json [more comparison files]
"""
import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from candidate_first_study import certify, theorem_e
from corpus_line_study import diagnose, line_direction_status
from tool_comparison import Circuit

ROOT = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--circom", required=True)
    ap.add_argument("--bench", required=True)
    ap.add_argument("--zkfuzz", required=True)
    ap.add_argument("--node", default="node")
    ap.add_argument("comparisons", nargs="+")
    args = ap.parse_args()

    found = {}
    for f in args.comparisons:
        for r in json.load(open(f))["results"]:
            for k, e in r.items():
                if isinstance(e, dict) and "zkfuzz" in e:
                    for z in e["zkfuzz"]:
                        if z.get("check") == "verified":
                            found.setdefault((r["set"], r["circuit"]), (r["label"], z["seed"]))
    out = []
    with tempfile.TemporaryDirectory() as work:
        for d in sorted({s for s, _ in found}) + ["libs"]:
            shutil.copytree(Path(args.bench) / d, Path(work) / d)
        for (setname, name), (label, seed) in sorted(found.items()):
            src = Path(args.bench) / setname / f"{name}.circom"
            copy = Path(work) / setname / src.name
            rec = {"set": setname, "circuit": name, "label": label, "seed": seed}
            with tempfile.TemporaryDirectory() as td:
                circ = Circuit(src, args.circom, td)
                cfg = Path(td) / "cfg.json"
                cfg.write_text(json.dumps({"seed": seed}))
                subprocess.run([str(Path(args.zkfuzz).resolve()), "--path_to_mutation_setting", str(cfg),
                                "--save_output", str(copy)], cwd=copy.parent, capture_output=True,
                               timeout=300)
                cex_files = sorted(copy.parent.glob(copy.name + "_*_counterexample.json"))
                if not cex_files:
                    rec["status"] = "not-reproduced"
                    out.append(rec)
                    continue
                cex = json.loads(cex_files[0].read_text())
                for c in cex_files:
                    c.unlink()
                b, miss = circ.from_names(cex["7_assignment"])
                a = circ.honest(b, args.node) if not miss else None
                rec["check"] = "incomplete-assignment" if miss else (
                    "honest-generation-failed" if a is None else circ.check_pair(a, b))
                if rec["check"] != "verified":
                    out.append(rec)
                    continue
                p, rows, outputs = circ.p, circ.rows, circ.outputs
                fixed = [0] + circ.inputs
                rec["constraints"] = len(rows)
                rec["outputs_differing"] = sum(a[j] != b[j] for j in outputs)
                for tag, w in (("a", a), ("b", b)):
                    nullity, moving, r_t = diagnose(p, rows, w, fixed, outputs)
                    ent = {"nullity": nullity, "moving_outputs": moving, "rT": r_t}
                    if moving:
                        cert, complete = certify(rows, w, fixed, outputs, p, nullity)
                        ent.update(line_certified=cert, line_search_complete=complete,
                                   thmE=None if cert else theorem_e(rows, w, fixed, outputs, p))
                    rec[tag] = ent
                v = [(y - x) % p for x, y in zip(a, b)]
                rec["difference_at_a"] = line_direction_status(p, rows, a, v, fixed, outputs)
                rec["proved_many_values"] = (rec["difference_at_a"] == "certified-line" or any(
                    rec[t].get("line_certified") or rec[t].get("thmE") for t in ("a", "b")))
                rec["status"] = "analysed"
            out.append(rec)
            print(json.dumps(rec), flush=True)
    (ROOT / "results" / "fuzz-then-certify.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
