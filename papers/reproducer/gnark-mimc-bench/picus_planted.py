#!/usr/bin/env python3
"""Upstream Picus on the gnark scale instances (clean and planted), under a wall-clock budget.

Each exported instance (<dir>/<name>.r1cs.json, from run_all.sh) is converted to Picus's .sr1cs
form by compose/gnark_to_sr1cs.py with the diagnostic's query: every declared input is an input,
every internal wire an output, so Picus decides whether the inputs determine all internal wires.
Picus is killed with its process group at the budget. A counterexample is counted only after an
independent check: both assignments satisfy every constraint, agree on the declared inputs, and
differ somewhere. The record carries the number of differing wires.

Usage: picus_planted.py <export dir> <Picus checkout> <budget seconds> <instance>... > picus.jsonl
"""
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "compose"))
import gnark_to_sr1cs  # noqa: E402


def kill_marked(marker):
    for d in Path("/proc").iterdir():
        if d.name.isdigit() and int(d.name) != os.getpid():
            try:
                if marker in (d / "cmdline").read_bytes().decode(errors="replace"):
                    os.kill(int(d.name), signal.SIGKILL)
            except (OSError, ProcessLookupError):
                pass


def load(path):
    d = json.load(open(path))
    p = int(d["prime"])
    rows = []
    for c in d["constraints"]:
        rows.append(tuple({int(w): int(co) % p for co, w in c[s]} for s in ("L", "R", "O")))
    return d, p, rows


def satisfies(rows, a, p):
    for L, R, O in rows:
        lv = sum(c * a[w] for w, c in L.items()) % p
        rv = sum(c * a[w] for w, c in R.items()) % p
        ov = sum(c * a[w] for w, c in O.items()) % p
        if (lv * rv - ov) % p:
            return False
    return True


def parse(log):
    verdict, section, first, second = "no-verdict", None, {}, {}
    if not log.exists():
        return verdict, first, second
    for line in open(log):
        try:
            msg = json.loads(line).get("msg", "").strip()
        except json.JSONDecodeError:
            continue
        if "The circuit is underconstrained" in msg:
            verdict = "underconstrained"
        elif "The circuit is properly constrained" in msg:
            verdict = "safe"
        elif "Cannot determine" in msg:
            verdict = "unknown"
        elif msg == "inputs:":
            section = "inputs"
        elif msg.startswith("first "):
            section = "first"
        elif msg.startswith("second "):
            section = "second"
        else:
            m = re.match(r"^(\d+): (\d+)$", msg)
            if m and section:
                w, v = int(m.group(1)), int(m.group(2))
                if section in ("inputs", "first"):
                    first[w] = v
                if section in ("inputs", "second"):
                    second[w] = v
    return verdict, first, second


def main():
    exp, picus, budget, names = Path(sys.argv[1]), Path(sys.argv[2]), float(sys.argv[3]), sys.argv[4:]
    for name in names:
        d, p, rows = load(exp / f"{name}.r1cs.json")
        n, nfix = d["n_wires"], d["n_public"] + d["n_secret"]
        rec = {"instance": name, "constraints": len(rows), "wires": n, "budget_seconds": budget}
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / f"{name}.sr1cs"
            src.write_text(gnark_to_sr1cs.convert(d))
            log = Path(td) / "log.jsonl"
            # a private TMPDIR for Picus's working directory: at the budget every process whose
            # command line names it is killed (Picus starts cvc5 outside its process group)
            tmp = Path(td) / "tmp"
            tmp.mkdir()
            t0 = time.perf_counter()
            errf = open(Path(td) / "stderr.txt", "w")
            proc = subprocess.Popen([str(picus / "run-picus"), "--json", str(log), "--timeout", "20000",
                                     str(src)], cwd=td, stdout=subprocess.DEVNULL, stderr=errf,
                                    start_new_session=True, env=dict(os.environ, TMPDIR=str(tmp)))
            try:
                proc.wait(timeout=budget)
                timed_out = False
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                timed_out = True
            rec["seconds"] = round(time.perf_counter() - t0, 3)
            kill_marked(str(tmp))
            if timed_out:
                rec["verdict"] = "timeout"
            else:
                verdict, first, second = parse(log)
                rec["verdict"] = verdict
                rec["exit_code"] = proc.returncode
                if verdict == "no-verdict":
                    errf.close()
                    tail = (Path(td) / "stderr.txt").read_text().strip().splitlines()[-3:]
                    msgs = [json.loads(x).get("msg", "") for x in open(log)] if log.exists() else []
                    rec["last_messages"] = [m[:200] for m in msgs[-3:]] + [t[:200] for t in tail]
                if verdict == "underconstrained":
                    a = [1] + [first.get(i, None) for i in range(1, n)]
                    b = [1] + [second.get(i, None) for i in range(1, n)]
                    missing = sum(x is None for x in a) + sum(x is None for x in b)
                    rec["unprinted"] = missing
                    if missing:
                        rec["check"] = "incomplete-assignment"
                    elif not (satisfies(rows, a, p) and satisfies(rows, b, p)):
                        rec["check"] = "pair-violates-constraints"
                    elif any(a[j] != b[j] for j in range(nfix)):
                        rec["check"] = "pair-disagrees-on-inputs"
                    else:
                        rec["check"] = "verified"
                        rec["wires_differing"] = sum(x != y for x, y in zip(a, b))
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
