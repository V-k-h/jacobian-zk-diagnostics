#!/usr/bin/env python3
"""Upstream Picus on advisory item 9 (the BLS12-377 pairing check of gnark v0.15.x, and the patched
v0.16.2 release), with the diagnostic's query.

Each export (exporter-advisory-bls12377 or exporter-advisory-v0162 output) becomes a .sr1cs file:
the declared inputs (the fixed wires other than the constant wire 0) are inputs, the twelve
coordinates of the pairing value (the export's targets) are outputs, and every other wire is
unconstrained by the query. Picus therefore decides whether P and Q determine the pairing value,
which is the question r_T answers. At the budget Picus is killed with its solver processes (it
starts cvc5 outside its process group, so every process whose command line names the run's private
directory is killed). With a memory cap such as 16G, Picus runs in a systemd scope with that
MemoryMax; with `none` (a Slurm job, whose cgroup caps memory) it runs directly. The peak resident
memory of Picus and its cvc5 processes is sampled once a second. A reported counterexample counts
only if both assignments agree on the inputs and differ on an output; when Picus prints every wire,
both must also satisfy every constraint.

The script is self-contained (standard library only) so that it runs unchanged on a cluster.

With PICUS_SAVE_PAIRS=<dir>, a reported pair is also written to <dir>/<export>.pair.json.

Usage: picus_advisory.py <Picus checkout> <budget seconds> <memory cap|none> <export.json>...
       > out.jsonl
"""
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path


def git_head(path):
    r = subprocess.run(["git", "-C", str(path), "rev-parse", "--short", "HEAD"],
                       capture_output=True, text=True)
    return r.stdout.strip() or "unknown"


def kill_marked(marker):
    for d in Path("/proc").iterdir():
        if d.name.isdigit() and int(d.name) != os.getpid():
            try:
                if marker in (d / "cmdline").read_bytes().decode(errors="replace"):
                    os.kill(int(d.name), signal.SIGKILL)
            except (OSError, ProcessLookupError):
                pass


def run_budgeted(cmd, budget, cwd, env, marker):
    """Run cmd in its own process group; at the budget kill the group and every process whose
    command line contains marker. Returns (returncode or None on timeout, output, seconds)."""
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=budget)
        return proc.returncode, out, time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        kill_marked(marker)
        out, _ = proc.communicate()
        return None, out, time.perf_counter() - t0
    finally:
        kill_marked(marker)


def load(path):
    d = json.load(open(path))
    p = int(d["prime"])
    rows = [tuple({int(t["wire"]): int(t["coefficient"]) % p for t in r[s]} for s in ("l", "r", "o"))
            for r in d["rows"]]
    return d, p, rows


def satisfies(rows, a, p):
    for L, R, O in rows:
        lv = sum(c * a[w] for w, c in L.items()) % p
        rv = sum(c * a[w] for w, c in R.items()) % p
        ov = sum(c * a[w] for w, c in O.items()) % p
        if (lv * rv - ov) % p:
            return False
    return True


def to_sr1cs(d, p, rows):
    out = [f"(prime-number {p})"]
    out += [f"(in {w})" for w in d["fixed"] if w != 0]
    out += [f"(out {w})" for w in d["targets"]]

    def blk(form):
        return "[" + " ".join(f"({c} {w})" for w, c in sorted(form.items())) + "]"

    out += [f"(constraint {blk(L)} {blk(R)} {blk(O)})" for L, R, O in rows]
    return "\n".join(out) + "\n"


def parse(log):
    """Picus's JSON log: the verdict and, for a counterexample, the two printed assignments."""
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


def peak_rss(marker, stop, box):
    """Largest total resident memory (GiB) of the processes whose command line contains marker."""
    while not stop.is_set():
        total = 0
        for d in Path("/proc").iterdir():
            if not d.name.isdigit():
                continue
            try:
                if marker not in (d / "cmdline").read_bytes().decode(errors="replace"):
                    continue
                for line in open(d / "status"):
                    if line.startswith("VmRSS:"):
                        total += int(line.split()[1])
            except OSError:
                pass
        box[0] = max(box[0], total / 2**20)
        stop.wait(1.0)


def main():
    picus, budget, mem, files = Path(sys.argv[1]), float(sys.argv[2]), sys.argv[3], sys.argv[4:]
    per_query = max(1000, int(min(budget, 20) * 1000))
    tool = {"picus": git_head(picus),
            "cvc5": subprocess.run(["cvc5", "--version"], capture_output=True,
                                   text=True).stdout.splitlines()[0],
            "host": os.uname().nodename}
    for f in files:
        d, p, rows = load(f)
        n, fixed, targets = len(d["values"]), d["fixed"], d["targets"]
        honest = [int(v) for v in d["values"]]
        rec = {"export": d["name"], "gnark": d["gnark"], "constraints": len(rows), "wires": n,
               "nonzeros": sum(len(L) + len(R) + len(O) for L, R, O in rows),
               "prime_bits": p.bit_length(), "inputs": [w for w in fixed if w != 0],
               "outputs": targets, "budget_seconds": budget, "query_timeout_ms": per_query,
               "memory_cap": mem, **tool}
        with tempfile.TemporaryDirectory(prefix="picus-adv-") as td:
            td = Path(td)
            src = td / f"{d['name']}.sr1cs"
            src.write_text(to_sr1cs(d, p, rows))
            log, tmp = td / "log.jsonl", td / "tmp"
            tmp.mkdir()
            stop, box = threading.Event(), [0.0]
            sampler = threading.Thread(target=peak_rss, args=(str(td), stop, box), daemon=True)
            sampler.start()
            cap = [] if mem == "none" else ["systemd-run", "--user", "--scope", "-q", "-p",
                                            f"MemoryMax={mem}"]
            rc, out, secs = run_budgeted(cap + [str(picus / "run-picus"), "--json", str(log),
                                                "--timeout", str(per_query), str(src)],
                                         budget, cwd=td, env=dict(os.environ, TMPDIR=str(tmp)),
                                         marker=str(td))
            stop.set()
            sampler.join()
            rec["seconds"] = round(secs, 3)
            rec["peak_rss_gib"] = round(box[0], 2)
            msgs = [json.loads(x).get("msg", "") for x in open(log)] if log.exists() else []
            rec["log_messages"] = len(msgs)
            rec["last_messages"] = [m[:200] for m in msgs[-3:]]
            if rc is None:
                rec["verdict"] = "timeout"
            else:
                verdict, first, second = parse(log)
                rec["verdict"], rec["exit_code"] = verdict, rc
                if verdict == "no-verdict":
                    rec["output_tail"] = (out or "").strip().splitlines()[-3:]
                if verdict == "underconstrained":
                    a = [first.get(i) for i in range(n)]
                    b = [second.get(i) for i in range(n)]
                    a[0] = b[0] = 1
                    rec["printed_wires"] = [sum(x is not None for x in a), sum(x is not None for x in b)]
                    if any(a[w] is None or a[w] != b[w] for w in fixed):
                        rec["check"] = "pair-disagrees-on-inputs"
                    elif not any(a[t] != b[t] for t in targets):
                        rec["check"] = "outputs-agree"
                    elif None in a or None in b:
                        rec["check"] = "outputs-differ-assignment-incomplete"
                    elif satisfies(rows, a, p) and satisfies(rows, b, p):
                        rec["check"] = "verified"
                    else:
                        rec["check"] = "pair-violates-constraints"
                    rec["inputs_equal_this_witness"] = all(a[w] == honest[w] for w in fixed)
                    if os.environ.get("PICUS_SAVE_PAIRS"):  # for rank_slice.py lift
                        out = Path(os.environ["PICUS_SAVE_PAIRS"]) / f"{d['name']}.pair.json"
                        out.write_text(json.dumps({"export": d["name"], "a": a, "b": b}) + "\n")
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
