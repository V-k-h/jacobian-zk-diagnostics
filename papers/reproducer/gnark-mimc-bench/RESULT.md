# Public scale benchmark (MiMCChain family)

Circuit: `frontends/gnark/bench_public.go` `MiMCChain`, N chained MiMC permutations of a
single public input X on BN254 (gnark v0.14.0, 330 constraints per permutation), final digest
deliberately unpinned so the solver fills every internal round wire from X alone. Ground truth:
**all internal wires DETERMINED**. Uses only gnark's standard library, so the circuit,
the exported instances, and this driver are all reproducible from public source.

Pipeline (from the repository root):

    cd frontends/gnark && GOWORK=off go build -o /tmp/zksm-gnark .
    for n in 3 20 60 120 200; do
      GNARK_MIMC=$n /tmp/zksm-gnark mimcchain      /tmp/bench-c$n.r1cs.json
      GNARK_MIMC=$n /tmp/zksm-gnark witness mimcchain /tmp/bench-c$n.wit.json
    done
    python3 papers/reproducer/gnark-mimc-bench/bench_one.py /tmp/bench-c$n.r1cs.json /tmp/bench-c$n.wit.json [dense]

Each row = one process (clean per-instance peak RSS). "rank" = the sparse elimination call;
"total" = load + full witness verification + Jacobian assembly + rank.

## One command for every row

    papers/reproducer/gnark-mimc-bench/run_all.sh /some/scratch/dir

builds the exporter, exports every clean and planted instance, runs each measurement three times
in its own process (memory-capped with systemd-run where available) and appends one JSON line per
run to `<dir>/results.jsonl`. The run behind the paper's tables is `results-2026-12-11.jsonl`;
the tables report medians of the three runs.

Machine for all tables below (measured 2026-12-11): Intel Core i7-12700, 32 GB, Linux 7.0,
CPython 3.14.7, Go 1.25.12, gnark v0.14.0. The elimination is single-threaded Python.

Earlier tables (2026-09-10, Apple M4 Pro) timed `undetermined_wires`, which assembles M(a) a
second time inside the rank timing. `bench_one.py` now times `sparse_support` on the rows it has
already assembled, so "rank" is elimination plus kernel-support recovery only.

## Sparse backend (paper Table: scale)

| N   | constraints | wires  | Jac nnz | rank (s) | total (s) | peak RSS (MiB) | verdict |
|-----|-------------|--------|---------|----------|-----------|----------------|---------|
| 3   | 990         | 992    | 2,978   | 0.004    | 0.010     | 15             | all determined |
| 20  | 6,600       | 6,602  | 20,182  | 0.032    | 0.071     | 36             | all determined |
| 60  | 19,800      | 19,802 | 62,942  | 0.098    | 0.222     | 87             | all determined |
| 120 | 39,600      | 39,602 | 133,082 | 0.264    | 0.526     | 167            | all determined |
| 200 | 66,000      | 66,002 | 237,802 | 0.490    | 1.021     | 280            | all determined |

## Dense baseline (pure-Python elimination, same machine)

| N | constraints | rank (s) | peak RSS (MiB) |
|---|-------------|----------|----------------|
| 1 | 330         | 0.669    | 13             |
| 3 | 990         | 16.024   | 25             |

At 990 constraints the dense baseline is more than three orders of magnitude slower than sparse
(16.0 s vs 4 ms) and grows cubically; it was not run at the larger sizes.

Also measured in the same harness: the gnark-scalarmul case-study R1CS (2,396 constraints,
honest witness), rank 0.013 s, total 0.025 s, 20 MiB, all determined.

Near-linear scaling here reflects the low fill-in of this chain-structured Jacobian under
Markowitz pivoting; fill-in is circuit-dependent, so this is an observation about the family,
not a general guarantee (the paper says exactly this).

## Topology-diverse public instances (paper Table: topo)

| Instance                      | circuit name / env        | constraints | Jac nnz | rank (s) | total (s) | RSS (MiB) | verdict |
|-------------------------------|---------------------------|-------------|---------|----------|-----------|-----------|---------|
| Merkle path depth 5 (MiMC)    | merklepath GNARK_MERKLE_K=5  | 3,647    | 26,497  | 0.073    | 0.109     | 35        | all determined |
| EdDSA verify                  | eddsaverify               | 7,675       | 29,112  | 0.093    | 0.143     | 42        | all determined |
| Merkle path depth 20 (MiMC)   | merklepath GNARK_MERKLE_K=20 | 13,592   | 269,459 | 0.622    | 0.933     | 235       | all determined |
| MiMC tree, 64 leaves          | mimctree GNARK_TREE_K=6   | 41,580      | 239,213 | 0.452    | 0.834     | 239       | all determined |

The EdDSA assignment signs with a fresh random key, so its Jacobian nnz varies slightly between
exports (28,913 in the 2026-09-10 run). The depth-20 Merkle path has more Jacobian nnz and a
slower rank than the 3x-larger MiMC tree: elimination cost tracks structure/fill-in, not
constraint count.

## Planted defects (paper Table: planted)

`GNARK_PLANT=1` (see `frontends/gnark/bench_planted.go`) routes the output of one hash call
through an unconstrained hint that returns its input plus `GNARK_PLANT_DELTA`: the middle
permutation of the chain, the first leaf pair of the tree, the node half-way up the Merkle path.
The honest witness uses delta 0; a second witness is solved with delta 7 for the same inputs.
`bench_one.py --second` checks that witness against every constraint and against the declared
inputs, and compares the wires on which the two differ (non-unique, independently of the
Jacobian) with the undetermined set the diagnostic reports at the honest witness.

| Instance             | constraints | Jac nnz | rank (s) | nullity | undetermined | differing |
|----------------------|-------------|---------|----------|---------|--------------|-----------|
| MiMCChain N=3        | 990         | 2,974   | 0.005    | 1       | 331          | 331 (equal set) |
| MiMCChain N=20       | 6,600       | 19,984  | 0.033    | 1       | 2,971        | 2,971 (equal set) |
| MiMCChain N=60       | 19,800      | 61,144  | 0.103    | 1       | 9,571        | 9,571 (equal set) |
| MiMCChain N=120      | 39,600      | 125,884 | 0.269    | 1       | 19,471       | 19,471 (equal set) |
| MiMCChain N=200      | 66,000      | 217,804 | 0.481    | 1       | 32,671       | 32,671 (equal set) |
| MiMC tree, 64 leaves | 41,580      | 235,883 | 0.453    | 1       | 3,301        | 3,301 (equal set) |
| MiMCChain N=200, 10 plants (every 20th hash)  | 66,000 | 201,802 | 0.485 | 10  | 59,410 | 59,410 (equal set) |
| MiMCChain N=200, 100 plants (every 2nd hash)  | 66,000 | 198,202 | 0.477 | 100 | 65,440 | 65,440 (equal set) |
| Merkle path depth 5  | 3,647       | 19,377  | 0.040    | 0       | 0            | delta-7 witness fails the root check |
| Merkle path depth 20 | 13,592      | 156,188 | 0.301    | 0       | 0            | delta-7 witness fails the root check |

Sizes check out: the chain plant frees the hint wire plus every wire of the downstream
permutations (N=200: 1 + 99 x 330 = 32,671); the tree plant frees the hint wire and the five
hashes above it (1 + 5 x 660 = 3,301); GNARK_PLANT_EVERY=k plants every k-th hash (k=20:
10 hint wires + 180 x 330 = 59,410; k=2: 100 + 198 x 330 = 65,440).

The Merkle plants are NOT caught by the circuit. With (leaf, path, root) conditioned the plant sits
upstream of the root assertion, which leaves its output finitely many values, so the diagnostic
reports all rigid, which is correct for that query. But the plant breaks membership soundness:
setting the hint to the genuine mid-node proves membership of a leaf that is not in the tree. That
is acceptance of a false statement (the advisory's items 2 and 7 class), which a fixed-input query
cannot see.

The planted R1CS has fewer nnz than the clean one because gnark carries each MiMC digest forward
as a growing linear combination of all earlier round outputs; the hint wire replaces that
combination by a single wire, so the rows after the plant are shorter.

SHA-256 (gnark std sha2, 183,144 constraints) compiles but its witness cannot be solved outside a
proving backend: gnark's uints range tables use the commitment API ("placeholder function: to be
replaced by commitment computation"). Commitment-using circuits need witness export via a full
prover run, out of scope for this harness today.

## Upstream Picus on the same instances (paper Table: planted, column Picus)

`picus_planted.py` converts each export to `.sr1cs` (`compose/gnark_to_sr1cs.py`: declared inputs are
inputs, internal wires outputs, the diagnostic's query) and runs upstream Picus (Veridise/Picus
`138b151`, cvc5 1.3.1, `--timeout 20000`) under a 90 s wall-clock budget, killing Picus and its cvc5
processes at the budget. A counterexample is counted only after an independent check against the
constraints. Raw records: `picus-2026-12-11.jsonl`.

    python3 picus_planted.py <run_all.sh outdir> <Picus checkout> 90 chain3 chain3-plant ... > picus.jsonl

| Instance | clean | planted |
|---|---|---|
| chain N=3 (990) | safe, 1.2 s | counterexample, 6.5 s (verified; 331 wires differ = undetermined set) |
| chain N=20 (6,600) | safe, 1.5 s | timeout |
| chain N=60 (19,800) | safe, 2.5 s | timeout |
| chain N=120 (39,600) | safe, 6.2 s | timeout |
| chain N=200 (66,000) | safe, 19.6 s | timeout (also with 10 and 100 plants) |
| tree, 64 leaves (41,580) | safe, 18.1 s | timeout |
| Merkle depth 5 / 20 | timeout | timeout |
| EdDSA (7,675) | timeout | not run |
