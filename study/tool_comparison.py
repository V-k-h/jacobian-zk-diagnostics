#!/usr/bin/env python3
"""Matched-budget comparison on the Picus benchmark corpus: the diagnostic, upstream Picus, zkFuzz.

The population is the one of Table candidatefirst: every circuit of the motivating and
circomlib-cff5ab6 sets that compiles at --O0 and declares outputs. Each tool gets the same
wall-clock budget per circuit and is killed (with its process group) when the budget runs out:

  matched  the diagnostic's own wall-clock time on that circuit (compile, witness generation,
           rank, certification), read from results/candidate-first.json;
  90       the budget behind the corpus labels.

Tools:
  picus    upstream Picus (Veridise/Picus, commit recorded in the output) with cvc5, run on the
           same --O0 .r1cs file the diagnostic analyses (per-query SMT timeout min(B, 20 s));
  zkfuzz   zkFuzz (program-mutation fuzzer, commit recorded), run on a scratch copy of the
           source, one campaign per seed.

No tool's verdict is taken on trust. A counterexample is counted only after an independent
check against the compiled constraints: both assignments satisfy every row, they agree on every
declared input, and they differ on a declared output. For zkFuzz, whose report carries one
mutated assignment, the honest assignment is produced by circom's own witness generator on the
same inputs. A safe verdict is not re-checked (it is the tool's claim) and is reported as such.

  python3 tool_comparison.py --circom <circom> --bench <corpus>/benchmarks \\
      --picus <Picus checkout> --zkfuzz <zkfuzz binary> [--budgets matched,90] [--seeds 1,2,3]
"""
import argparse
import json
import os
import shutil
import signal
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
from candidate_first_study import build_input, header_counts, read_wtns
from corpus_line_study import row_value, to_forms

ROOT = Path(__file__).resolve().parent


def git_head(path):
    r = subprocess.run(["git", "-C", str(path), "rev-parse", "--short", "HEAD"],
                       capture_output=True, text=True)
    return r.stdout.strip() or "unknown"


def kill_marked(marker):
    """SIGKILL every process whose command line contains marker. Picus starts cvc5 outside its
    own process group, so killing the group alone leaves the solver running."""
    for d in Path("/proc").iterdir():
        if d.name.isdigit() and int(d.name) != os.getpid():
            try:
                if marker in (d / "cmdline").read_bytes().decode(errors="replace"):
                    os.kill(int(d.name), signal.SIGKILL)
            except (OSError, ProcessLookupError):
                pass


def run_budgeted(cmd, budget, cwd, env=None, marker=None):
    """Run cmd in its own process group; at the budget kill the group and every process whose
    command line contains marker. Returns (returncode or None on timeout, stdout, seconds)."""
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=budget)
        return proc.returncode, out, time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        if marker:
            kill_marked(marker)
        out, _ = proc.communicate()
        return None, out, time.perf_counter() - t0
    finally:
        if marker:
            kill_marked(marker)


class Circuit:
    """One compiled corpus circuit: rows, wire classes, the name -> wire map, the generator."""

    def __init__(self, src, circom, td):
        self.src, self.td = src, Path(td)
        # CIRCOM_OPT (--O0 by default, as in the paper) selects circom's simplification level
        opt = os.environ.get("CIRCOM_OPT", "--O0")
        assert opt in ("--O0", "--O1", "--O2"), opt
        cp = subprocess.run([circom, "--r1cs", "--wasm", "--sym", opt, "-o", td, str(src)],
                            capture_output=True, text=True, timeout=300)
        r1cs = list(self.td.glob("*.r1cs"))
        self.ok = cp.returncode == 0 and bool(r1cs)
        if not self.ok:
            return
        self.r1cs = r1cs[0]
        stem = self.r1cs.stem
        self.p, self.rows = to_forms(r1cs_iden3.load(str(self.r1cs)))
        self.n, n_out, n_pin, n_vin = header_counts(self.r1cs)
        self.outputs = list(range(1, 1 + n_out))
        self.inputs = list(range(1 + n_out, 1 + n_out + n_pin + n_vin))
        self.wire = {}
        for line in open(self.td / f"{stem}.sym"):
            parts = line.strip().split(",", 3)
            if len(parts) == 4 and int(parts[1]) >= 0:
                self.wire[parts[3]] = int(parts[1])
        self.input_names = {w: nm[len("main."):] for nm, w in self.wire.items() if w in self.inputs}
        self.gen = self.td / f"{stem}_js" / "generate_witness.js"
        self.wasm = self.td / f"{stem}_js" / f"{stem}.wasm"

    def satisfies(self, a):
        return len(a) == self.n and a[0] == 1 and not any(row_value(r, a, self.p) for r in self.rows)

    def from_names(self, assignment):
        """Assignment by signal name -> wire vector; returns (vector, number of unassigned wires)."""
        vals = {0: 1}
        for nm, v in assignment.items():
            if nm in self.wire:
                vals[self.wire[nm]] = int(v) % self.p
        missing = [j for j in range(self.n) if j not in vals]
        return [vals.get(j, 0) for j in range(self.n)], len(missing)

    def honest(self, a, node):
        """circom's own witness for the inputs of a (None if the generator rejects them)."""
        inp = build_input(self.input_names, {w: a[w] for w in self.inputs}) if self.inputs else {}
        if inp is None:
            return None
        ipath, wpath = self.td / "cmp-input.json", self.td / "cmp.wtns"
        ipath.write_text(json.dumps(inp))
        g = subprocess.run([node, str(self.gen), str(self.wasm), str(ipath), str(wpath)],
                           capture_output=True, text=True, timeout=120)
        if g.returncode or not wpath.exists():
            return None
        w = read_wtns(wpath)
        wpath.unlink()
        return w

    def check_pair(self, a, b):
        """The independent check every counted counterexample must pass."""
        if not (self.satisfies(a) and self.satisfies(b)):
            return "pair-violates-constraints"
        if any(a[j] != b[j] for j in self.inputs):
            return "pair-disagrees-on-inputs"
        if all(a[j] == b[j] for j in self.outputs):
            return "pair-equal-on-outputs"
        return "verified"


# ---- upstream Picus ----------------------------------------------------------------------

def parse_picus(log_path, circ):
    verdict, section = "no-verdict", None
    first, second = {}, {}
    if not log_path.exists():
        return verdict, None, None
    for line in open(log_path):
        try:
            msg = json.loads(line).get("msg", "")
        except json.JSONDecodeError:
            continue
        if "The circuit is underconstrained" in msg:
            verdict = "underconstrained"
        elif "The circuit is properly constrained" in msg:
            verdict = "safe"
        elif "Cannot determine" in msg:
            verdict = "unknown"
        elif msg.strip() == "inputs:":
            section = "inputs"
        elif msg.strip().startswith("first "):
            section = "first"
        elif msg.strip().startswith("second "):
            section = "second"
        elif ": " in msg and section:
            nm, _, v = msg.strip().rpartition(": ")
            if v.lstrip("-").isdigit():
                if section in ("inputs", "first"):
                    first[nm] = v
                if section in ("inputs", "second"):
                    second[nm] = v
    if verdict != "underconstrained":
        return verdict, None, None
    return verdict, first, second


def run_picus(circ, picus_dir, budget, env, mem=None):
    log = circ.td / "picus.jsonl"
    if log.exists():
        log.unlink()
    per_query = max(1000, int(min(budget, 20) * 1000))
    # a private TMPDIR for Picus's working directory, so a kill can find its solver processes
    tmp = Path(tempfile.mkdtemp(prefix="picus-run-", dir=circ.td))
    # with mem, Picus runs in its own memory-capped scope, so an out-of-memory kill ends this
    # circuit's run (recorded with its exit code) and not the harness
    cap = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={mem}"] if mem else []
    rc, out, secs = run_budgeted(cap + [str(Path(picus_dir) / "run-picus"), "--json", str(log),
                                        "--timeout", str(per_query), str(circ.r1cs)],
                                 budget, cwd=circ.td, env=dict(env, TMPDIR=str(tmp)), marker=str(tmp))
    shutil.rmtree(tmp, ignore_errors=True)
    rec = {"seconds": round(secs, 3)}
    if rc is None:
        rec["verdict"] = "timeout"
        return rec
    verdict, first, second = parse_picus(log, circ)
    rec["verdict"] = verdict
    rec["exit_code"] = rc
    if verdict == "underconstrained":
        a, miss_a = circ.from_names(first)
        b, miss_b = circ.from_names(second)
        rec["unprinted_wires"] = [miss_a, miss_b]
        rec["check"] = ("incomplete-assignment" if miss_a or miss_b else circ.check_pair(a, b))
    return rec


# ---- zkFuzz ------------------------------------------------------------------------------

def run_zkfuzz(circ, zkfuzz, src_copy, budget, seed, node):
    cfg = circ.td / f"zkfuzz-seed{seed}.json"
    cfg.write_text(json.dumps({"seed": seed}))
    before = set(src_copy.parent.glob(src_copy.name + "_*_counterexample.json"))
    rc, out, secs = run_budgeted([zkfuzz, "--path_to_mutation_setting", str(cfg), "--save_output",
                                  str(src_copy)], budget, cwd=src_copy.parent)
    rec = {"seed": seed, "seconds": round(secs, 3)}
    found = sorted(set(src_copy.parent.glob(src_copy.name + "_*_counterexample.json")) - before)
    if found:
        cex = json.loads(found[0].read_text())
        for f in found:
            f.unlink()
        flag = cex.get("5_flag", {}).get("1_type", "unknown-flag")
        rec["verdict"] = flag
        if flag.startswith("UnderConstrained"):
            b, miss = circ.from_names(cex.get("7_assignment", {}))
            rec["unassigned_wires"] = miss
            if miss:
                rec["check"] = "incomplete-assignment"
            else:
                a = circ.honest(b, node)
                rec["check"] = ("honest-generation-failed" if a is None else circ.check_pair(a, b))
        return rec
    if rc is None:
        rec["verdict"] = "timeout"
    else:
        rec["verdict"] = "no-counterexample" if "No Counter Example Found" in out else f"exit-{rc}"
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--circom", required=True)
    ap.add_argument("--bench", required=True)
    ap.add_argument("--picus", required=True, help="upstream Picus checkout (run-picus)")
    ap.add_argument("--zkfuzz", required=True, help="zkfuzz binary")
    ap.add_argument("--node", default="node")
    ap.add_argument("--sets", default="circomlib-cff5ab6,motivating")
    ap.add_argument("--budgets", default="matched,90")
    ap.add_argument("--seeds", default="1,2,3")
    ap.add_argument("--tools", default="picus,zkfuzz")
    ap.add_argument("--only", default="")
    ap.add_argument("--out", default="tool-comparison.json")
    ap.add_argument("--picus-mem", default="", help="memory cap per Picus run, e.g. 16G")
    args = ap.parse_args()

    cf = {(r["set"], r["circuit"]): r for r in json.load(open(ROOT / "results" / "candidate-first.json"))}
    seeds = [int(s) for s in args.seeds.split(",")]
    tools = args.tools.split(",")
    env = dict(os.environ)
    zk_bin = str(Path(args.zkfuzz).resolve())
    meta = {"picus_commit": git_head(args.picus), "zkfuzz_commit": git_head(Path(zk_bin).parents[2]),
            "budgets": args.budgets, "seeds": seeds, "platform": os.uname().release,
            "picus_memory_cap": args.picus_mem or None,
            "cvc5": subprocess.run(["cvc5", "--version"], capture_output=True, text=True).stdout.splitlines()[0]}
    results = []
    with tempfile.TemporaryDirectory() as work:
        # zkFuzz writes its report next to the source: run it on a scratch copy of the corpus
        for d in args.sets.split(",") + ["libs"]:
            shutil.copytree(Path(args.bench) / d, Path(work) / "bench" / d)
        for setname in args.sets.split(","):
            for src in sorted((Path(args.bench) / setname).glob("*.circom")):
                if args.only and src.stem not in args.only.split(","):
                    continue
                base = cf.get((setname, src.stem))
                if not base or base.get("status") != "analysed":
                    continue
                rec = {"set": setname, "circuit": src.stem, "label": base["label"],
                       "diagnostic": {"flagged": base["flagged"], "certified": base["certified"],
                                      "seconds": round(base.get("seconds", {}).get("total", -1), 3)}}
                with tempfile.TemporaryDirectory() as td:
                    circ = Circuit(src, args.circom, td)
                    assert circ.ok, src
                    rec["constraints"] = len(circ.rows)
                    for bname in args.budgets.split(","):
                        budget = base["seconds"]["total"] if bname == "matched" else float(bname)
                        entry = {"budget_seconds": round(budget, 3)}
                        if "picus" in tools:
                            entry["picus"] = run_picus(circ, args.picus, budget, env, args.picus_mem or None)
                        if "zkfuzz" in tools:
                            entry["zkfuzz"] = [run_zkfuzz(circ, zk_bin, Path(work) / "bench" / setname / src.name,
                                                          budget, s, args.node) for s in seeds]
                        rec[bname] = entry
                results.append(rec)
                line = f"{setname[:9]:9} {src.stem[:30]:30} {rec['label'][:22]:22} diag={base['flagged']}/{base['certified']}"
                for bname in args.budgets.split(","):
                    e = rec[bname]
                    pk = e.get("picus", {})
                    zk = e.get("zkfuzz", [])
                    line += (f" | {bname}: picus={pk.get('verdict', '-')}/{pk.get('check', '-')}"
                             f" zkfuzz={[z.get('check', z['verdict']) for z in zk]}")
                print(line, flush=True)
    out = {"meta": meta, "results": results}
    (ROOT / "results" / args.out).write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
