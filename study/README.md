# Certificate study (2026-10-03)

Measured study behind the paper section "A measured certificate study on the deployed
gadget" (tab:certstudy): query-aware gnark v0.14.0 ScalarMul export (declared result
coordinates as targets), 20-variant hint-override sweep, complete affine-line search
(kernel dim <= 2), slice re-solve vs budgeted full-system solve ablation, and forged-hint
non-uniqueness pairs.

- exporter/: Go program (gnark v0.14.0) that regenerates every export deterministically.
  The 57 MB of witness/circuit JSON exports are NOT committed; run the exporter to
  recreate them (results/export-canonical-sha256.json pins their canonical digests, i.e. SHA-256 with the volatile timing/toolchain fields removed; python3 verify_exports.py checks a regeneration).
- results/: all measured outputs (timings are medians of 5 reps; environment pinned inside).
- certificate_checker.py: standalone stdlib reference checker (exhaustive F_3 self-check,
  720 projected-dimension cases, full F_257 line checks on the synthetic gadget).
- Every line certificate and forged pair was independently re-verified by direct
  substitution against all constraints before integration into the paper.

## Matched-budget comparison and patched controls (2026-12-11)

- candidate_first_study.py now records per-circuit wall clock (`seconds`: total, witness
  generation, diagnosis) and takes `--out`; results/candidate-first-seed2026121{2,3}.json are the
  two extra seeds (identical flags and certificates).
- tool_comparison.py: the detection-study population against upstream Picus (138b151, cvc5 1.3.1,
  on the same .r1cs) and zkFuzz (c58639d, three seeds), each under the diagnostic's own time per
  circuit (`matched`) and under 90 s, killed with their solver processes at the budget. Every
  counterexample is re-checked against the compiled constraints before it counts.
  tool_comparison_summary.py prints Table matched from results/tool-comparison-*.json.
  zkFuzz writes its report next to the source file, so the script runs it on a scratch copy.
- fuzz_then_certify.py: the diagnostic and certificates at both witnesses of every verified
  zkFuzz pair (results/fuzz-then-certify.json).
- exporter-patched `go run . modmul-limbs`: ModMul and ModMulCanonical at v0.16.2 with the public R
  bound limb by limb to the returned limbs (not by the emulated equality, whose congruence is itself a
  deferred check). In the commitment-as-advice relaxation ModMulCanonical is rigid (r_T = 0, nullity
  950) and ModMul has r_T = 8 (nullity 823); results/patched-modmul-limbs.json. The earlier r_T = 8 of
  ModMulCanonical (results/patched-modmul-advice.json) is the wrapper's relaxed equality check.
- stack_challenges.py: the Jacobian stacked over K challenges for a commit-and-prove relation (shared:
  conditioned wires, targets, committed wires; one copy of every other wire per challenge, the
  challenge conditioned in each). exporter-patched `go run . modmul-stack` (STACK_K=20 for twenty)
  exports the limb-wise ModMul at one statement under K challenges with the commitment metadata and
  the hiding mask (internal/hints.Randomize) replayed. results/stack-challenges-modmul.jsonl: r_T = 8
  for every K <= 20, nullity falling by two per challenge (the range-check lookups' challenge degree
  is of the order of the table size). With --membership, each LogUp query wire w (gnark logderivarg's
  row (gamma - w) * u = 1; multi-column queries are not matched, hence never pinned) gets the Jacobian
  row of table membership, dw = 0: ModMul's r_T falls from 8 to 0 at K = 1
  (results/stack-challenges-modmul-membership.jsonl).
- rank_drop_locus.py: rank-drop loci from Dulmage-Mendelsohn block determinants. At one honest
  witness with a nonsingular augmented Jacobian (or n rows independent there), every witness with
  first-order freedom satisfies det P = 0, and det P is the product of the block determinants. Each
  non-constant block determinant is solved with cvc5 on its backward cone; a solution is completed
  forwards twice with independent random free wires, and the pair is re-checked (both satisfy every
  row, same inputs, different outputs). `--bench` runs the corpus (results/rank-drop-locus-corpus.json;
  results/rank-drop-locus-circomlib-triage.json records the pair inputs of the solver-timeout hits),
  `--export` one exported relation (results/rank-drop-locus-item9.json: the item-9 relation of gnark
  v0.14.0 from the generic witness Q = [54321]G2, exported by `go run . generic` in
  exporter-advisory-bls12377).
- rank-drop-locus results: rank-drop-locus-corpus.json (65 corpus circuits, `--corpus --skip
  BabyPbk@babyjub`; BabyPbk alone exceeds 8 GiB after 4.3 h;
  global uniqueness for 38 safe circuits, 26 verified pairs, 24 with a rational-curve count);
  rank-drop-locus-item9-cluster.json (the 147 unresolved item-9 conditions with a one-hour limit
  each on a cluster node: all time out); rank-drop-locus-patched-pair-control.json (Pair and
  MillerLoop at v0.16.2 from a generic witness: Q = (0,0) is reached, no verified pair).
  rank-drop-locus-reproducer.json: the 20-constraint reproducer of Theorem locality from its honest
  witness: each y_i block has determinant s, solved at s = 0 in 0.3 s, re-checked pairs.
  op2_multiplicity_check.sage: the counterexample to closure-finiteness from F_p exclusion and the
  Cafure-Matera factor used in Open Problem 2.
- Uniqueness certificates: rank_drop_locus.py --cert-dir writes, for every global-uniqueness proof,
  the derivation (block steps with their matched rows; bit groups with their recomposition row) and,
  per non-constant block determinant, an extended-Euclid refutation A f + B det = 1 (valid over the
  algebraic closure) or the cvc5 verdict. check_uniqueness_cert.py replays a certificate with its own
  parser, determinant and polynomial arithmetic. results/certificates/: 46 certificates (38 corpus
  proofs; MiMC chains 990-66,000, the tree, both Merkle paths), all accepted; only BabyDbl and
  Pedersen_old rest on cvc5 (two BabyAdd-type conditions each, infeasible only over F_p). Scale
  certificates name their export; regenerate it with ../reproducer/gnark-mimc-bench/run_all.sh and
  to_export.py, and check with --exports DIR.
- rankdrop-rs/: the scale-critical core of rank_drop_locus.py in Rust (exact sparse elimination at the
  witness, Hopcroft-Karp matching, iterative Tarjan blocks, block determinants, and the uniqueness
  fixpoint for blocks with constant determinants and bit recompositions); it reproduces the Python
  blocks, conditions and verdicts on the scale instances and item 9. `cargo build --release`;
  `rankdrop <export.json> [max block]`. results/rankdrop-rs-scale.json: MiMC chains of 660,012 and
  1,650,032 constraints (exports by gnark-mimc-bench, GNARK_MIMC=2000 and 5000, and to_export.py)
  proved globally unique in 5.5 and 14 s. Upstream Picus on the 660,012-constraint chain:
  ../reproducer/gnark-mimc-bench/picus-2026-12-12-chain2000.jsonl (out of memory at 20 GiB after
  533 s). results/rankdrop-rs-agreement.json: Rust against Python on all eleven MiMC chain, tree and
  Merkle instances, planted ones included (same block histograms, conditions and verdicts; Python
  counts a block above the size cap as a condition, Rust as blocks_too_large).
- picus_bench_locus.py: the locus on every circuit of the Picus benchmark distribution
  (`run BENCH OUTDIR SETS`, one process per circuit, 6 GiB, 20 min, 20 s per condition, 150,000
  rows), the maximal-minor rerun of the circuits rank-deficient at their honest witness
  (`rerun-minor`), and the merged summary (`summarize`). results/rank-drop-locus-picus-bench.json.gz:
  the 21 circom sets of Picus 138b151 besides the corpus and pre-circomlib (buggy-mix's seven
  subsets as one), circom 2.2.3: 336 circuits with a main component, 187 analysed, 121 proved
  globally unique, 17 verified pairs and 13 flags at the honest witness (each a defect visible in the
  source or intended), the maximal-minor rerun of the 39 rank-deficient ones (no pair).
  results/rank-drop-locus-picus-precircomlib.json.gz: pre-circomlib-cff5ab6, circomlib with Picus's
  added preconditions, as a patched control for the corpus: no verified pair on any of its 73
  circuits; the 12 circomlib circuits with a corpus pair keep their satisfiable conditions, none of
  which completes to a pair; 38 proved globally unique, as in the corpus.
- block_two_copy.py: block-local two-copy queries on top of the rank-drop fixpoint (prototype). A
  block joins the determined set when cvc5 finds no two assignments that share it, satisfy the rows
  over it, the block and a hop neighbourhood, and differ on the block; only the outputs must end
  determined. `--whole` and `--hybrid H` are the ablations of locality_experiment.py; `--cert-dir`
  writes certificates that check_uniqueness_cert.py replays (`--solve` reruns every two-copy query
  from its own encoding; without it those steps count as trusted). results/block-two-copy-corpus.json
  (commit bfcb945, `--corpus --skip BabyPbk@babyjub --timeout 20 --budget 180`): no unique verdict on
  a defective circuit and no pair on a safe one; all 44 safe circuits proved (38 by the locus
  before); verified pairs on Decoder and VDBuggy, whose Picus counterexamples do not verify, on the
  Bits2Point and Point2Bits stubs, and on 5 more defects the locus also finds. With the locus, every
  circuit with a known defect has a verified pair, as do 7 of the 10 solver timeouts; three
  timeouts of unknown status (Num2Bits_strict, Bits2Point_Strict, Point2Bits_Strict) and BabyAdd
  stay open. results/certificates-twocopy/: certificates for the 44 safe corpus circuits (the same
  run with `--cert-dir`); `check_uniqueness_cert.py --solve` accepts all 44 (CHECK.jsonl): 36 need no
  solver, 8 carry 54 two-copy steps, among them BabyDbl and Pedersen_old, whose locus proofs trust
  cvc5 on their degeneracy conditions.
  The budget is strict and per circuit (`--budget`, from the compiled relation on: honest witness,
  decomposition, every query capped at the time left, every pair completion); `--export` runs the
  same fixpoint on an analyze.py-format relation; `--no-queries` keeps only the solver-free steps.
- intlift_bdd.py: integer lifting (windows [l, u] with u - l < p, each row becomes f = k p with k
  bounded by interval arithmetic) and exact evaluation of the lifted cone with binary decision
  diagrams over the free bits (two's-complement vectors; definitional, decomposition and constraint
  rules; rows that fit no rule or exceed the width are dropped, a relaxation). block_two_copy.py
  `--intlift` adds two fixpoint steps on top of it: alias (a recomposition v = sum 2^k b_k with v
  determined and sum 2^k >= p joins its bits when the other rows refute sum 2^k b_k >= p) and
  second root (a wire of a quadratic row joined by equality rows to a recomposition joins when two
  copies refute X + X' = -c1/c2 mod p with X != X'), plus equality closure and re-propagation of
  linear blocks; `--constants` asserts the honest values of input-free wires (checked by the
  checker against the certificate's witness). check_uniqueness_cert.py replays the steps
  `bdd-alias` and `bdd-other-root` with its own decision diagrams. The decomposition weights are the
  integers of the symmetric lift on which the quotient test {0} is run (taken mod p, a weight above
  p/2 asserts a different relation); test_intlift_bdd.py holds the regression tests.
  results/intlift-corpus.json (`--intlift --timeout 20 --budget 180`, one circuit per task, one core,
  16 GiB, cluster node; the 65 corpus circuits without BabyPbk): 47 unique (the 44 safe circuits and
  Num2Bits_strict, Point2Bits_Strict, Bits2Point_Strict in 4.5, 14 and 97 s), 10 pairs (Pedersen now
  also by two-copy), 8 open (all continuous defects the locus finds); results/intlift-strict.json:
  the three strict circuits at 1,800 s. results/certificates-intlift/: the 47 certificates;
  `check_uniqueness_cert.py --solve` accepts all 47 with no trusted step (CHECK.jsonl).
  results/intlift-babypbk.json: BabyPbk with `--intlift --constants --timeout 60 --budget 21600`
  (6 h, one core, cluster node; run before the decomposition-weight fix, but none of its 692 steps
  uses an integer-lift step): open, both outputs undetermined, 360 of 1,059 queries timed out at
  60 s (undetermined_wires lists only the first 12 names; rerun with --dump-undetermined for all).
- fp_root_cert.py: F_p-root refutations of degeneracy conditions infeasible over F_p but not over
  the algebraic closure: g = q0 det + sum q_i f_i with g a nonzero constant, univariate with
  gcd(g, v^p - v) = 1, or alpha m^2 + beta with -beta/alpha a non-residue (a small Buchberger
  algorithm with cofactor tracking on rows within 1-3 matched hops, then the cone; untrusted).
  `--fp-certs` in rank_drop_locus.py (conditions cvc5 does not settle, and in place of cvc5 verdicts
  in certificates) and in block_two_copy.py (a linear block with a non-constant determinant joins).
  check_uniqueness_cert.py verifies the identity, the gcd (v^p mod g by squaring) and Euler's
  criterion. results/rank-drop-locus-corpus-fp.json (desktop, `--corpus --skip BabyPbk@babyjub
  --timeout 20 --fp-certs`): BabyAdd now proved (39 proofs); results/certificates-fp/: 39
  certificates accepted, none trusted, 6 F_p-root refutations (BabyAdd, BabyDbl, Pedersen_old).
- ec_labels.py: group-law steps for Montgomery curves (circomlib fixed-base multiplication). Labels
  "(x, y) = [k] P with k in [lo, hi], not divisible by the prime order l" start at constant base points
  and pass through equality rows, doublings, additions and selections by a few bits (enumerated);
  an addition whose input labels keep k1 - k2 off the multiples of l has x1 != x2 at every solution
  and determines its outputs; a Montgomery-to-Edwards map is determined at points of odd order.
  block_two_copy.py `--ec A,B,ORDER` (with --intlift --constants) plans and emits the steps;
  check_uniqueness_cert.py replays them independently (its own curve arithmetic, row patterns,
  equality classes, enumeration) and requires Pocklington certificates for the field prime and the
  order (results/prime-certificates.json, made by make_pocklington.py with Sage; verified by the
  checker). results/fp-ec-corpus.json (cluster, `--intlift --constants --fp-certs --ec
  168698,1,l --timeout 20 --budget 180`, all 66 corpus circuits): 49 unique (the 44 safe, the three
  strict decompositions, BabyAdd 0.7 s, BabyPbk 132 s), 10 pairs, 7 open (continuous defects the
  determinant step exhibits); fp-ec-strict.json, fp-ec-babypbk.json; results/certificates-fp-ec/:
  the 49 corpus certificates, CHECK.jsonl for all 53 of the three runs, accepted with --solve, none
  trusted. BabyPbk: 680 additions and 85 doublings by group-law steps, 16 F_p-root refutations, one
  solver query; certificate of 9,185 steps replayed in 70 s.
- test_checker_soundness.py: the three gaps of the soundness review of these steps (17 Dec 2026),
  each with a certificate the earlier checker accepted for a relation that is not unique: a
  non-square block, wire 0 taken as constant without a declared constant-one wire, and a probable
  (not certified) prime order. All now rejected; controls accepted.
- rank_drop_locus.py `--degprop`: the degree-propagated rational-curve count (integer degree and
  pole bounds per downstream row, no expansion; numeric evaluation for the active/pinned split, pinned
  rows checked at bound + 1 parameters, every row checked at the sampled points, non-constancy from
  two parameters with different target values; every row must be matched).
  results/rank-drop-locus-degprop.json: all 26 corpus pairs certified, Segment and SegmentMulFix
  included (lower bounds of 209 and 219 bits); never below the exact count where both apply.
- babypbk_group_order.py: exact checks of the group-order argument for BabyPbk's fixed-base adders
  (BASE8 has prime order l; for every adder of both segments 0 < k1 - k2 < l, so the adder never
  receives equal points; opposite points are reachable only at the last adder of the first segment;
  `--witness` checks the 597 window-table constants). results/babypbk-group-order.json.
  babypbk_witness_checks.py: honest-witness dump and the exceptional-scalar check.
- locality_experiment.py: local, whole-system and hybrid two-copy queries and upstream Picus at one
  budget on the 245 benchmark-distribution circuits the locus reached with a witness. `summarize`
  counts a verdict only if it was reached within the budget (Picus is killed at it; ours may end a
  second past it). results/locality-120s.json (+ -runs.tar.gz: local, whole, Picus), 120 s and
  6 GiB each, 2 workers: local 153 (118 with no query), Picus 153, both 143, whole 148; block queries
  of at most 153 rows decide 7 that the whole-system ones do not, which decide 2 others; no
  conflicting verdict. The 29 whole-system runs over the 420 s watchdog are the largest circuits.
- pipeline_ablation.py: the procedure and its parts under one 90 s budget per circuit on the 66
  corpus circuits, one circuit at a time (propagation = `--no-queries`, two-copy, determinants =
  rank_drop_locus.py `--budget`, full = determinants then two-copy in the time left), summarized
  against the 90 s Picus and zkFuzz runs. results/pipeline-ablation-90.json (+ -runs.tar.gz):
  decided 36 / 53 / 53 / 61, Picus 52, zkFuzz 10; no conflicting verdict.
  results/pipeline-ablation-90-O1-O2.json: the determinant and full arms with CIRCOM_OPT=--O1 (58,
  all 44 safe; the two empty stubs lose their private inputs from the witness, EscalarMulAny does
  not complete) and --O2 (48; private inputs used only in linear rows leave the witness).
- results/rank-drop-locus-scalarmul.json: the query-aware ScalarMul export at S = 12345, 54321, 1
  (square, nonsingular, 265 singleton blocks, one 2,135-wire block from the fake-GLV check
  [s1]G + [s2]q = (0,1)) and S = 0 (rank-deficient at the honest witness).
- rank_slice.py: rank-delimited slices of an export for a solver (cone, closure, support) and the lift
  of a slice counterexample. results/picus-item9/slices/: Picus on the item-9 slices (90 s and 4 h);
  results/picus-item9/item3-vulnerable-1h.jsonl: Picus on the vulnerable item 3, 1 h.
- picus_advisory.py: upstream Picus (138b151, cvc5 1.3.1, 20 s per query) on advisory item 9 with
  the diagnostic's query (P, Q inputs; the twelve pairing coordinates outputs), vulnerable
  (exporter-advisory-bls12377, gnark v0.14.0) and patched (exporter-advisory-v0162). Standard
  library only, so it runs unchanged on a cluster. results/picus-item9/: item9-90s-desktop.jsonl
  (90 s, timeouts at 11.2 / 10.8 GiB) and item9-*-4h.jsonl (4-hour budget, 2 cores, 64 GiB on a
  cluster node: both exhaust the memory without a verdict after 62 / 63 min; sacct.txt), with the
  job and install scripts (account and scratch path generalised).
- exporter-advisory-v0162/: patched controls for advisory items 3, 7 and 9 at gnark v0.16.2;
  `python3 advisory_sweep.py <bls12377 dir> <v015 dir> <v0162 dir>` adds them to
  results/advisory-sweep.json; solve and Groth16 outcomes are appended to
  results/advisory-gadgets.log.
- ../reproducer/gnark-mimc-bench/picus_planted.py: upstream Picus on the scale and planted gnark
  instances (Table planted, column Picus).
