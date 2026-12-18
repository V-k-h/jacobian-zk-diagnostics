# Jacobian Diagnostics for Under-Constrained Zero-Knowledge Circuits

Reproduction code for the accompanying paper. Every measured
table and claim in the paper regenerates from this repository alone; the
industrial corpus mentioned in the paper is not required and not included.

## Requirements

- Python 3.9+ (standard library only for `make check` and every analysis engine
  of the pointwise diagnostic)
- Go ≥ 1.24 (gnark v0.14.0, v0.15.0 and v0.16.2 are fetched via the module
  system; each `go.sum` pins them)
- Lean 4 + Lake, optional, only for the kernel-checked certificates
  (`lean/lean-toolchain` pins the toolchain; mathlib v4.15.0 resolves via
  `lakefile.lean`)
- For the rank-drop loci (`make locus`): circom 2.2.3, the cvc5 1.3.1 Python
  bindings, networkx, and a checkout of the Picus benchmarks (Picus 138b151,
  `PICUS=<dir>`); Rust (cargo) for `study/rankdrop-rs`
- For the solver and fuzzer comparisons: Picus 138b151 with Racket 9.2 and
  cvc5 1.3.1, and zkFuzz c58639d (see `study/tool_comparison.py --help`)

## One command

```bash
make check     # dependency-free self-tests, controls, and uniqueness-certificate replay (~minutes)
make tables    # every measured table of the evaluation (Go + Python)
make study     # deployed-gadget certificate study (regenerates exports first)
make locus     # rank-drop loci on the corpus, with certificates (circom + cvc5)
bash run_all.sh   # = check + tables + study
```

or, fully containerized:

```bash
docker build -t jacobian-diagnostics . && docker run --rm jacobian-diagnostics
```

Optional extras: `make advisory` (the vulnerable/patched gnark advisory pairs,
including Groth16 prove-level checks) and `make lean` (kernel-checked
certificates; the first build compiles mathlib and takes a while).

## What reproduces what

| Paper object | Command / driver |
|---|---|
| Tables scale, topo, planted: MiMC chains 990–66,000 constraints, Merkle paths, EdDSA, MiMC tree, planted hints | `make tables` → `frontends/gnark` harness + `papers/reproducer/gnark-mimc-bench/bench_one.py`; `papers/reproducer/gnark-mimc-bench/run_all.sh` |
| Upstream Picus on the same instances | `papers/reproducer/gnark-mimc-bench/picus_planted.py` (outputs `picus-*.jsonl` beside it) |
| Table locality: ScalarMul 20-variant adversarial sweep; second witness | `make tables` → `harness adversarial scalarmul` + `compose/gnark_jacobian.py`; `papers/reproducer/gnark-scalarmul/second_witness_flagged.py` |
| PLONKish (SparseR1CS) end-to-end check | `make tables` → `harness plonk scalarmul` + unchanged diagnostic |
| Theorem D (witness locality) and Theorem E certificates on the synthetic reproducer | `make check` → `papers/reproducer/toy_hint_gadget.py` |
| Lemma (local redundancy) identities | `papers/reproducer/redundancy_identities.sage` |
| Taxonomy table | `make check` → `papers/reproducer/taxonomy_runs.py` |
| Reference checker self-tests (exhaustive F_3, full F_257 lines) | `make check` → `study/certificate_checker.py` |
| Table certstudy: line certificates, slice re-solve vs. full solve, forged pairs | `make study` → `study/line_search.py`, `study/solve_ablation.py`, `study/run_measurements.py` |
| Parabola certificates | `make study` → `study/parabola_certificate.py` |
| Gröbner elimination on the refused slices | `make study` → `study/groebner_slice.py` |
| Theorem E on the deployed ScalarMul slices | `study/theorem_e_slice.py`, `study/check_theorem_e_slices.sage` |
| Corpus check against a relational solver | `study/corpus_line_study.py --circom <bin> --picus <dir> --bench <dir>` (measured outputs under `study/results/`) |
| Table candidatefirst: detection without solver witnesses | `study/candidate_first_study.py` |
| Table matched: Picus and zkFuzz at matched budgets; fuzz-then-certify | `study/tool_comparison.py`, `study/tool_comparison_summary.py`, `study/fuzz_then_certify.py` |
| Section 11, Table rankdrop (left half), Figure 1: rank-drop loci on the corpus | `make locus` → `study/rank_drop_locus.py --corpus` |
| Proposition twocopy on the corpus: 44 safe circuits proved, Decoder and VDBuggy exhibited | `make twocopy` → `study/block_two_copy.py --corpus`, `study/check_uniqueness_cert.py --solve` |
| Table rankdrop (right half): the ablation under one 90 s budget; circom --O1/--O2 | `make ablation` → `study/pipeline_ablation.py` (`CIRCOM_OPT=--O1` for the other levels) |
| Section 11.1: integer lifting, F_p-root refutations, group-law labels (all 66 corpus circuits decided; BabyAdd, BabyPbk, the strict decompositions) | `make fpec` → `study/block_two_copy.py --intlift --constants --fp-certs --ec`, `study/check_uniqueness_cert.py --solve` |
| Section 11.1: degree-propagated counts (all 26 corpus pairs) | `study/rank_drop_locus.py --degprop` |
| Checker soundness controls (forged certificates rejected; Pocklington certificates) | `make check` → `study/test_checker_soundness.py`, `study/results/prime-certificates.json` |
| Table rankdrop, ConsCS column | `study/conscs_comparison.py <ConsCS checkout> <python> <benchmarks>` (ConsCS 23ec8a8 with sympy 1.11.1, z3-solver 4.12.1, pyyaml) |
| Section 11.1, the remaining Picus benchmarks: block-local vs whole-system queries vs Picus at 120 s | `make locality` → `study/locality_experiment.py` |
| Section 11.1, Limits: the query-aware ScalarMul export | `make study` → `study/rank_drop_locus.py --export` |
| Advisory item 9 from a generic witness; patched control | `study/exporter-advisory-bls12377` (`go run . generic`), `study/exporter-advisory-v0162`, `study/rank_drop_locus.py --export` |
| Picus on item 9 (90 s and 4 h) and on its slices | `study/picus_advisory.py`, `study/rank_slice.py` → `study/results/picus-item9/` |
| Uniqueness certificates (46) and their independent checker | `make check` → `study/check_uniqueness_cert.py` (the 8 scale certificates need the regenerated exports: `--exports DIR`) |
| Scale: MiMC chains of 660,012 and 1,650,032 constraints | `study/rankdrop-rs` (`cargo build --release`; `rankdrop <export.json>`) on exports from `papers/reproducer/gnark-mimc-bench` |
| The remaining Picus benchmark sets and the preconditioned circomlib control | `study/picus_bench_locus.py` |
| Table advisory and the patched controls | `make advisory` + `study/advisory_sweep.py`, `study/exporter-advisory-*` |
| Commitments and lookup membership (Open problem 4) | `study/exporter-patched` (`modmul-limbs`, `modmul-stack`) + `study/stack_challenges.py` |
| Open problem 2: closure-finiteness counterexample | `study/op2_multiplicity_check.sage` |
| Kernel-checked certificates: redundancy step, affine-line and parabola expansions, the block induction and recomposition lemma of the uniqueness proposition | `make lean` → `lean/RedundancyCert.lean`, `lean/AffineLineCert.lean`, `lean/RankDropUniqueness.lean` |

The corpus labels were first produced with a local fork of Picus (c4e95c6)
whose renamed identifiers read `picus` here; upstream Picus 138b151 reproduces
every label (`study/results/tool-comparison-90-picus.json`).

Pre-exported instances for the two case studies (`circuit.r1cs.json`, honest and
degenerate witnesses) are committed under `papers/reproducer/gnark-scalarmul/`
and `papers/reproducer/gnark-plonk/`, so those rows reproduce without Go. The
~50 MB of certificate-study exports and the scale exports are not committed;
`make study` and `papers/reproducer/gnark-mimc-bench/run_all.sh` regenerate
them, and `study/results/export-canonical-sha256.json` and the certificates'
SHA-256 fields pin them. All measured outputs behind the paper's numbers are
committed under `study/results/` for direct comparison; `study/README.md`
describes each.

## Layout

- `compose/gnark_jacobian.py`, the augmented-Jacobian diagnostic (exact sparse
  elimination over the circuit field); `gnark_sparse.py` is the elimination
  core; `r1cs_iden3.py` / `r1cs_to_iden3.py` convert between the JSON export
  format and iden3 binary `.r1cs`.
- `frontends/gnark/`, gnark v0.14.0 harness: circuit export, witness export,
  the adversarial hint-degeneracy sweep, and the PLONK (SparseR1CS) exporter.
  `thirdparty/dump.go` (build-ignored) exports any third-party gnark circuit
  into the same R1CS JSON.
- `papers/reproducer/`, per-table drivers and the dependency-free synthetic
  reproducer.
- `study/`, the measured studies: reference checker, affine-line search,
  parabola certificates, Gröbner slice elimination, solve ablation, the corpus,
  detection and matched-budget studies, the rank-drop loci with their
  certificate checker and Rust core, and the Go exporters for gnark v0.14.0,
  v0.15.0 and v0.16.2. `study/results/` holds every measured output cited in
  the paper.
- `lean/`, kernel-checked certificates: the determinacy certificate checker
  (`R1CSChecker.lean`), the local-redundancy differential step
  (`RedundancyCert.lean`), the affine-line/parabola expansions
  (`AffineLineCert.lean`), the multiplicity lemma (`Multiplicity.lean`), the
  block induction and power-of-two recomposition of the uniqueness proposition
  (`RankDropUniqueness.lean`), and generated demos. Check one in place with
  `cd lean && lake env lean GnarkFullDemo.lean`.

## Relation to the paper

Section names refer to the revised version. The scale, topology and planted
tables are Section "Exact sparse linear algebra at circuit scale"; the
adversarial sweep, the case study and the synthetic reproducer are Section
"Witness locality"; the rank-drop loci, their certificates and the benchmark
runs are Section "Rank-drop loci from one witness"; the certificate study, the
corpus check, the detection study and the matched-budget comparison are Section
"Toward certificates beyond pointwise rank"; the taxonomy, advisory and patched
tables are Section "Advisory mechanisms and query-aware evaluation".

## License

MIT (see `LICENSE`).
