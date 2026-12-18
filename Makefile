# One-command reproduction entry points. `make check` is dependency-free
# (Python 3 stdlib); everything else states its requirements.

.PHONY: check tables study advisory locus twocopy fpec ablation locality lean all

# Fast self-contained verification: no Go, no network. Runs the exhaustive
# F_3/F_257 self-tests of the reference checker, the parabola- and
# Groebner-certificate controls, the synthetic 20-constraint reproducer with
# its Theorem E certificate checks, the taxonomy runs, and the iden3 .r1cs
# round-trip tests.
check:
	python3 study/certificate_checker.py
	python3 -c "import sys; sys.path.insert(0,'study'); import parabola_certificate as m; m.controls()"
	python3 -c "import sys; sys.path.insert(0,'study'); import groebner_slice as m; m.controls()"
	python3 papers/reproducer/toy_hint_gadget.py
	python3 papers/reproducer/taxonomy_runs.py
	python3 study/check_uniqueness_cert.py study/results/certificates/*.cert.json.gz
	python3 study/check_uniqueness_cert.py study/results/certificates-fp/*.cert.json.gz
	python3 study/test_checker_soundness.py
	python3 study/test_intlift_bdd.py

# Every measured table of the main evaluation (requires Go; fetches gnark
# v0.14.0 through the module system on first run).
tables:
	bash papers/reproducer/run_all.sh

# The certificate study on the deployed ScalarMul gadget: regenerate the
# query-aware exports (gnark v0.14.0), then run the complete affine-line
# search, the parabola certificates, and the Groebner slice elimination.
study:
	cd study/exporter && go build -o /dev/null . && go run .
	cd study && python3 verify_exports.py
	cd study && STUDY_EXPORTS_DIR=exports python3 line_search.py
	cd study && STUDY_EXPORTS_DIR=exports python3 parabola_certificate.py
	cd study && STUDY_EXPORTS_DIR=exports python3 groebner_slice.py
	cd study && python3 run_measurements.py
	cd study && python3 solve_ablation.py
	cd study && for s in 12345 54321 1 0; do python3 rank_drop_locus.py --export exports/scalar_$${s}_honest.json; done

# The vulnerable/patched advisory pairs (GHSA-3mvx-pp85-pm65): ScalarMul under
# gnark v0.14.0 vs v0.16.2 including Groth16 prove-level checks, and the
# emulated ModMul gadget with the shifted-hint override.
advisory:
	cd study/exporter-patched && go run . prove
	cd study/exporter-patched && go run . advice
	cd study/exporter-patched && go run . modmul
	cd study/exporter-advisory && go run . export && go run . prove

# Rank-drop loci on the corpus (Section "Rank-drop loci from one witness"), with a uniqueness
# certificate for every proof. Needs circom 2.2.3, the cvc5 1.3.1 Python bindings, networkx, and
# the Picus 138b151 benchmarks (PICUS=<checkout>). BabyPbk is left out: it exceeds 8 GiB.
PICUS ?= ../picus
CIRCOM ?= circom
locus:
	cd study && python3 rank_drop_locus.py --circom $(CIRCOM) --bench $(PICUS)/benchmarks --corpus \
	  --skip BabyPbk@babyjub --cert-dir results/certificates --out results/rank-drop-locus-corpus.json
	python3 study/check_uniqueness_cert.py study/results/certificates/*.cert.json.gz

# Two-copy blocks (Proposition twocopy) on the corpus: all 44 safe circuits proved, with
# certificates that the checker accepts only after rerunning cvc5 on every two-copy step.
twocopy:
	cd study && python3 block_two_copy.py --circom $(CIRCOM) --bench $(PICUS)/benchmarks --corpus \
	  --skip BabyPbk@babyjub --timeout 20 --budget 180 --cert-dir results/certificates-twocopy \
	  --out results/block-two-copy-corpus.json
	python3 study/check_uniqueness_cert.py --solve study/results/certificates-twocopy/*.twocopy.cert.json.gz

# Section 11.1: integer lifting, F_p-root refutations and group-law labels decide every corpus
# circuit (49 uniqueness certificates, accepted with no trusted step), and the locus certificates
# with F_p-root refutations in place of cvc5 verdicts. BabyPbk takes about 132 s.
fpec:
	cd study && python3 block_two_copy.py --circom $(CIRCOM) --bench $(PICUS)/benchmarks --corpus \
	  --intlift --constants --fp-certs --ec 168698,1,2736030358979909402780800718157159386076813972158567259200215660948447373041 --timeout 20 --budget 180 \
	  --cert-dir results/certificates-fp-ec --out results/fp-ec-corpus.json
	python3 study/check_uniqueness_cert.py --solve study/results/certificates-fp-ec/*.cert.json.gz
	cd study && python3 rank_drop_locus.py --circom $(CIRCOM) --bench $(PICUS)/benchmarks --corpus \
	  --skip BabyPbk@babyjub --timeout 20 --fp-certs --cert-dir results/certificates-fp \
	  --out results/rank-drop-locus-corpus-fp.json
	python3 study/check_uniqueness_cert.py study/results/certificates-fp/*.cert.json.gz

# Table rankdrop, right half: the procedure and its parts under one 90 s budget per circuit, one
# circuit at a time, against the 90 s Picus and zkFuzz runs of study/tool_comparison.py.
ablation:
	cd study && python3 pipeline_ablation.py run $(PICUS)/benchmarks ablation-runs --budget 90
	cd study && python3 pipeline_ablation.py summarize results/pipeline-ablation-90.json ablation-runs

# Locality on the remaining Picus benchmark sets: block-local vs whole-system two-copy queries and
# upstream Picus (PICUS checkout with run-picus, racket on PATH), 120 s and 6 GiB each. Hours.
locality:
	cd study && python3 locality_experiment.py run $(PICUS)/benchmarks locality-runs/local local
	cd study && python3 locality_experiment.py run $(PICUS)/benchmarks locality-runs/whole whole
	cd study && python3 locality_experiment.py picus $(PICUS)/benchmarks $(PICUS) locality-runs/picus
	cd study && python3 locality_experiment.py summarize results/locality-120s.json \
	  locality-runs/local locality-runs/whole locality-runs/picus

# Kernel-checked certificates (requires elan/Lake; first build fetches and
# compiles mathlib v4.15.0, which takes a while).
lean:
	cd lean && lake build

all: check tables study
