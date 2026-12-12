"""Convert a gnark-mimc-bench export (r1cs.json + wit.json) to the analyze.py export format:
declared inputs (and the ONE wire 0) conditioned, every internal wire a target."""
import json, sys
r1cs, wit, out, name = sys.argv[1:5]
d = json.load(open(r1cs)); w = json.load(open(wit))
p = int(d["prime"]); n = d["n_wires"]; nfix = d["n_public"] + d["n_secret"]
def terms(side): return [{"wire": int(wi), "coefficient": str(int(c) % p)} for c, wi in side]
e = {"name": name, "gnark": "gnark-mimc-bench", "prime": str(p),
     "names": [f"w{j}" for j in range(n)], "values": [str(int(v) % p) for v in w["values"][:n]],
     "fixed": list(range(nfix)), "targets": list(range(nfix, n)),
     "rows": [{"l": terms(c["L"]), "r": terms(c["R"]), "o": terms(c["O"])} for c in d["constraints"]]}
json.dump(e, open(out, "w"))
print(name, "rows", len(e["rows"]), "wires", n, "fixed", nfix)
