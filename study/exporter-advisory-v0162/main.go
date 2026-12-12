// Patched controls for GHSA-3mvx-pp85-pm65 items 3, 7 and 9 at gnark v0.16.2, the release that
// fixes the advisory. Each case repeats the statement, the honest witness and the forging override
// of the vulnerable-release exporters (exporter-advisory-bls12377 for items 7 and 9 at v0.14.0,
// exporter-advisory-v015 for item 3 at v0.15.0) against the patched gadget:
//
//	item 9  Pair(P, Q) with Q = (0,0). v0.16.2 routes every line slope through
//	        divE2WithZeroGuard (slope := 0 when the denominator is 0). Witnesses: honest, the same
//	        div00One override as before (0/0 -> 1), and slopeShift, which adds 1 to the slope the
//	        guarded division returns, the override that still targets the hinted value.
//	item 7  PairingCheck with an all-zero residue witness. v0.16.2 asserts the residue witness is
//	        invertible. Witnesses: honest and zeroed, on the valid and the invalid statement.
//	item 3  Grumpkin GLV scalar multiplication. v0.16.2 binds the decomposition to the bits of S.
//	        Witnesses: honest, and the decomposition hint run on S' = 999999.
//
// Item 2 has no control: the torus pairing it concerns is not present in v0.16.x.
package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"time"

	"github.com/consensys/gnark-crypto/ecc"
	bls12377 "github.com/consensys/gnark-crypto/ecc/bls12-377"
	"github.com/consensys/gnark-crypto/ecc/grumpkin"
	"github.com/consensys/gnark/backend"
	"github.com/consensys/gnark/backend/groth16"
	"github.com/consensys/gnark/constraint"
	csbn "github.com/consensys/gnark/constraint/bn254"
	csbw6 "github.com/consensys/gnark/constraint/bw6-761"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	frontendcs "github.com/consensys/gnark/frontend/cs"
	"github.com/consensys/gnark/frontend/cs/r1cs"
	"github.com/consensys/gnark/std/algebra/native/fields_bls12377"
	sw "github.com/consensys/gnark/std/algebra/native/sw_bls12377"
	swg "github.com/consensys/gnark/std/algebra/native/sw_grumpkin"
)

const gnarkVersion = "v0.16.2"

// ---- items 7 and 9: native BLS12-377 pairing -----------------------------------------------

func gtVars(e sw.GT) []frontend.Variable {
	return []frontend.Variable{
		e.C0.B0.A0, e.C0.B0.A1, e.C0.B1.A0, e.C0.B1.A1, e.C0.B2.A0, e.C0.B2.A1,
		e.C1.B0.A0, e.C1.B0.A1, e.C1.B1.A0, e.C1.B1.A1, e.C1.B2.A0, e.C1.B2.A1,
	}
}

func gtFromBig(v []*big.Int) sw.GT {
	var e sw.GT
	e.C0.B0.A0, e.C0.B0.A1, e.C0.B1.A0, e.C0.B1.A1, e.C0.B2.A0, e.C0.B2.A1 = v[0], v[1], v[2], v[3], v[4], v[5]
	e.C1.B0.A0, e.C1.B0.A1, e.C1.B1.A0, e.C1.B1.A1, e.C1.B2.A0, e.C1.B2.A1 = v[6], v[7], v[8], v[9], v[10], v[11]
	return e
}

type pairSpy struct {
	P sw.G1Affine `gnark:",public"`
	Q sw.G2Affine `gnark:",public"`
}

var spied []*big.Int

func spyHint(_ *big.Int, in, out []*big.Int) error {
	spied = make([]*big.Int, len(in))
	for i, x := range in {
		spied[i] = new(big.Int).Set(x)
	}
	out[0].SetInt64(0)
	return nil
}

func (c *pairSpy) Define(api frontend.API) error {
	res, err := sw.Pair(api, []sw.G1Affine{c.P}, []sw.G2Affine{c.Q})
	if err != nil {
		return err
	}
	_, err = api.Compiler().NewHint(spyHint, 1, gtVars(res)...)
	return err
}

type pairOut struct {
	P   sw.G1Affine `gnark:",public"`
	Q   sw.G2Affine `gnark:",public"`
	Res sw.GT       `gnark:",public"`
}

func (c *pairOut) Define(api frontend.API) error {
	res, err := sw.Pair(api, []sw.G1Affine{c.P}, []sw.G2Affine{c.Q})
	if err != nil {
		return err
	}
	res.AssertIsEqual(api, c.Res)
	return nil
}

type check2 struct {
	P1, P2 sw.G1Affine `gnark:",public"`
	Q1, Q2 sw.G2Affine `gnark:",public"`
}

func (c *check2) Define(api frontend.API) error {
	return sw.PairingCheck(api, []sw.G1Affine{c.P1, c.P2}, []sw.G2Affine{c.Q1, c.Q2})
}

var (
	divE2ID        = solver.GetHintID(fields_bls12377.GetHints()[0]) // divE2Hint
	pairingCheckID = solver.GetHintID(sw.GetHints()[2])              // pairingCheckHint (v0.16.2 order)
)

func e2(in []*big.Int) (a, b bls12377.E2) {
	a.A0.SetBigInt(in[0])
	a.A1.SetBigInt(in[1])
	b.A0.SetBigInt(in[2])
	b.A1.SetBigInt(in[3])
	return
}

// div00One is divE2Hint except that 0/0 returns 1 (the v0.14.0 forging override, unchanged).
func div00One(_ *big.Int, in, out []*big.Int) error {
	a, b := e2(in)
	if b.IsZero() && a.IsZero() {
		out[0].SetInt64(1)
		out[1].SetInt64(0)
		return nil
	}
	var c bls12377.E2
	c.Inverse(&b).Mul(&c, &a)
	c.A0.BigInt(out[0])
	c.A1.BigInt(out[1])
	return nil
}

// slopeShift is divE2Hint plus 1 whenever the numerator is 0 and the denominator is 1: the call
// divE2WithZeroGuard makes in place of 0/0, so the override reaches every degenerate slope.
func slopeShift(_ *big.Int, in, out []*big.Int) error {
	a, b := e2(in)
	var c, one bls12377.E2
	one.SetOne()
	c.Inverse(&b).Mul(&c, &a)
	if a.IsZero() && b.Equal(&one) {
		c.A0.SetOne()
	}
	c.A0.BigInt(out[0])
	c.A1.BigInt(out[1])
	return nil
}

func zeroAll(_ *big.Int, _ []*big.Int, out []*big.Int) error {
	for _, o := range out {
		o.SetInt64(0)
	}
	return nil
}

// ---- item 3: Grumpkin GLV scalar multiplication --------------------------------------------

type grumpkinMul struct {
	S frontend.Variable `gnark:",public"`
	Q swg.G1Affine      `gnark:",public"`
	R swg.G1Affine      `gnark:",public"`
}

func (c *grumpkinMul) Define(api frontend.API) error {
	var res swg.G1Affine
	res.ScalarMul(api, c.Q, c.S)
	res.AssertIsEqual(api, c.R)
	return nil
}

// onOtherScalar runs a hint on S' wherever its inputs carry S.
func onOtherScalar(h solver.Hint, s, sPrime *big.Int) solver.Hint {
	return func(mod *big.Int, in, out []*big.Int) error {
		in2 := make([]*big.Int, len(in))
		hit := false
		for i, x := range in {
			in2[i] = x
			if x.Cmp(s) == 0 {
				in2[i], hit = sPrime, true
			}
		}
		if !hit {
			return fmt.Errorf("onOtherScalar: S not among the hint inputs")
		}
		return h(mod, in2, out)
	}
}

func adviceChallenge(v *big.Int) solver.Hint {
	return func(mod *big.Int, _ []*big.Int, outs []*big.Int) error {
		for _, x := range outs {
			x.Mod(v, mod)
		}
		return nil
	}
}

// ---- export ------------------------------------------------------------------------------

type Term struct {
	Wire  int    `json:"wire"`
	Coeff string `json:"coefficient"`
}
type Row struct {
	L []Term `json:"l"`
	R []Term `json:"r"`
	O []Term `json:"o"`
}
type Export struct {
	Name           string   `json:"name"`
	Source         string   `json:"source"`
	Scope          string   `json:"scope"`
	GoVersion      string   `json:"go_version"`
	Gnark          string   `json:"gnark"`
	Prime          string   `json:"prime"`
	Names          []string `json:"names"`
	Values         []string `json:"values"`
	Fixed          []int    `json:"fixed"`
	Targets        []int    `json:"targets"`
	Rows           []Row    `json:"rows"`
	Public         []string `json:"public_names"`
	Secret         []string `json:"secret_names"`
	Solved         bool     `json:"gnark_solve_passed"`
	CompileSeconds float64  `json:"compile_seconds"`
	SolveSeconds   float64  `json:"solve_seconds"`
}

type system struct {
	field     *big.Int
	ccs       constraint.ConstraintSystem
	compileS  float64
	public    []string
	secret    []string
	rows      []constraint.R1C
	coeff     func(constraint.Term) string
	solveVals func(frontend.Circuit, ...solver.Option) ([]string, error)
}

func compile(curve ecc.ID, c frontend.Circuit) *system {
	f := curve.ScalarField()
	t := time.Now()
	ccs, err := frontend.Compile(f, r1cs.NewBuilder, c)
	if err != nil {
		panic(err)
	}
	s := &system{field: f, ccs: ccs, compileS: time.Since(t).Seconds()}
	values := func(w []*big.Int) []string {
		out := make([]string, len(w))
		for i, v := range w {
			out[i] = v.String()
		}
		return out
	}
	switch sys := ccs.(type) {
	case *csbn.R1CS:
		s.public, s.secret, s.rows = sys.Public, sys.Secret, sys.GetR1Cs()
		s.coeff = func(t constraint.Term) string { return sys.ToBigInt(sys.GetCoefficient(t.CoeffID())).String() }
		s.solveVals = func(a frontend.Circuit, o ...solver.Option) ([]string, error) {
			w, err := frontend.NewWitness(a, f)
			if err != nil {
				return nil, err
			}
			raw, err := sys.Solve(w, o...)
			if err != nil {
				return nil, err
			}
			sol := raw.(*csbn.R1CSSolution)
			b := make([]*big.Int, len(sol.W))
			for i := range sol.W {
				b[i] = new(big.Int)
				sol.W[i].BigInt(b[i])
			}
			return values(b), nil
		}
	case *csbw6.R1CS:
		s.public, s.secret, s.rows = sys.Public, sys.Secret, sys.GetR1Cs()
		s.coeff = func(t constraint.Term) string { return sys.ToBigInt(sys.GetCoefficient(t.CoeffID())).String() }
		s.solveVals = func(a frontend.Circuit, o ...solver.Option) ([]string, error) {
			w, err := frontend.NewWitness(a, f)
			if err != nil {
				return nil, err
			}
			raw, err := sys.Solve(w, o...)
			if err != nil {
				return nil, err
			}
			sol := raw.(*csbw6.R1CSSolution)
			b := make([]*big.Int, len(sol.W))
			for i := range sol.W {
				b[i] = new(big.Int)
				sol.W[i].BigInt(b[i])
			}
			return values(b), nil
		}
	default:
		panic("unsupported system")
	}
	return s
}

func (s *system) export(name, source, scope string, assign frontend.Circuit, isTarget func(string) bool, opts ...solver.Option) {
	t := time.Now()
	vals, err := s.solveVals(assign, opts...)
	if err != nil {
		fmt.Printf("NOT SOLVED %s: %v\n", name, err)
		return
	}
	e := Export{Name: name, Source: source, Scope: scope, GoVersion: runtime.Version(), Gnark: gnarkVersion,
		Prime: s.field.String(), Public: s.public, Secret: s.secret, Solved: true, Values: vals,
		CompileSeconds: s.compileS, SolveSeconds: time.Since(t).Seconds(), Targets: []int{}}
	for i := range vals {
		nm := fmt.Sprintf("internal_%d", i)
		if i < len(s.public) {
			nm = s.public[i]
			if isTarget(nm) {
				e.Targets = append(e.Targets, i)
			} else {
				e.Fixed = append(e.Fixed, i)
			}
		} else if i < len(s.public)+len(s.secret) {
			nm = s.secret[i-len(s.public)]
		}
		e.Names = append(e.Names, nm)
	}
	terms := func(le constraint.LinearExpression) []Term {
		out := []Term{}
		for _, t := range le {
			idx := t.WireID()
			if t.IsConstant() {
				idx = -1
			}
			out = append(out, Term{Wire: idx, Coeff: s.coeff(t)})
		}
		return out
	}
	for _, r := range s.rows {
		e.Rows = append(e.Rows, Row{terms(r.L), terms(r.R), terms(r.O)})
	}
	data, err := json.Marshal(e)
	if err != nil {
		panic(err)
	}
	dir := os.Getenv("ADVISORY_EXPORT_DIR")
	if dir == "" {
		dir = "exports-advisory-v0162"
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		panic(err)
	}
	if err := os.WriteFile(filepath.Join(dir, name+".json"), append(data, '\n'), 0o644); err != nil {
		panic(err)
	}
	fmt.Printf("EXPORTED %s: constraints=%d wires=%d fixed=%d targets=%d\n", name, len(e.Rows), len(vals), len(e.Fixed), len(e.Targets))
}

// prove runs Groth16 setup, prove and verify on the unmodified circuit at deployed semantics:
// gnark computes any commitment itself, and only the hints named in opts are overridden.
func prove(name string, curve ecc.ID, circuit, assign frontend.Circuit, opts ...solver.Option) {
	f := curve.ScalarField()
	sys, err := frontend.Compile(f, r1cs.NewBuilder, circuit)
	if err != nil {
		fmt.Printf("PROVE %s: compile error: %v\n", name, err)
		return
	}
	pk, vk, err := groth16.Setup(sys)
	if err != nil {
		fmt.Printf("PROVE %s: setup error: %v\n", name, err)
		return
	}
	full, err := frontend.NewWitness(assign, f)
	if err != nil {
		fmt.Printf("PROVE %s: witness error: %v\n", name, err)
		return
	}
	proof, err := groth16.Prove(sys, pk, full, backend.WithSolverOptions(opts...))
	if err != nil {
		fmt.Printf("PROVE %s: prove REJECTED: %.140s\n", name, err.Error())
		return
	}
	public, _ := full.Public()
	fmt.Printf("PROVE %s: proof produced, verify error=%v\n", name, groth16.Verify(proof, vk, public))
}

func never(string) bool { return false }

func isRes(n string) bool { return strings.HasPrefix(n, "Res") }

func main() {
	doProve := len(os.Args) > 1 && os.Args[1] == "prove"
	_, _, g1, g2 := bls12377.Generators()
	var p bls12377.G1Affine
	p.ScalarMultiplication(&g1, big.NewInt(12345))

	// item 9
	src9 := "gnark v0.16.2 std/algebra/native/sw_bls12377 Pair, Q = (0,0) (GHSA-3mvx-pp85-pm65 item 9, patched)"
	P, Q := sw.NewG1Affine(p), sw.NewG2Affine(bls12377.G2Affine{})
	spySys := compile(ecc.BW6_761, &pairSpy{})
	outSys := compile(ecc.BW6_761, &pairOut{})
	for _, s := range []struct {
		name string
		opts []solver.Option
	}{
		{"item9-patched-honest", nil},
		{"item9-patched-div00-one", []solver.Option{solver.OverrideHint(divE2ID, div00One)}},
		{"item9-patched-slope-shift", []solver.Option{solver.OverrideHint(divE2ID, slopeShift)}},
	} {
		spied = nil
		if _, err := spySys.solveVals(&pairSpy{P: P, Q: Q}, append([]solver.Option{solver.WithHints(spyHint)}, s.opts...)...); err != nil || spied == nil {
			fmt.Printf("NOT SOLVED %s (value): %v\n", s.name, err)
			continue
		}
		fmt.Printf("%s: pairing value C0.B0.A0=%s (one: %v)\n", s.name, spied[0], spied[0].Cmp(big.NewInt(1)) == 0)
		outSys.export(s.name, src9, "P, Q conditioned; Res = Pair(P,Q) target", &pairOut{P: P, Q: Q, Res: gtFromBig(spied)}, isRes, s.opts...)
		if doProve {
			prove(s.name, ecc.BW6_761, &pairOut{}, &pairOut{P: P, Q: Q, Res: gtFromBig(spied)}, s.opts...)
		}
	}

	// item 7
	src7 := "gnark v0.16.2 std/algebra/native/sw_bls12377 PairingCheck (GHSA-3mvx-pp85-pm65 item 7, patched)"
	chk := compile(ecc.BW6_761, &check2{})
	var aG2 bls12377.G2Affine
	aG2.ScalarMultiplication(&g2, big.NewInt(12345))
	var negG1 bls12377.G1Affine
	negG1.Neg(&g1)
	valid := &check2{P1: sw.NewG1Affine(p), P2: sw.NewG1Affine(negG1), Q1: sw.NewG2Affine(g2), Q2: sw.NewG2Affine(aG2)}
	invalid := &check2{P1: sw.NewG1Affine(p), P2: sw.NewG1Affine(p), Q1: sw.NewG2Affine(g2), Q2: sw.NewG2Affine(g2)}
	zero := []solver.Option{solver.OverrideHint(pairingCheckID, zeroAll)}
	chk.export("item7-patched-valid-honest", src7, "P, Q conditioned; valid statement", valid, never)
	chk.export("item7-patched-valid-zero", src7, "P, Q conditioned; valid statement", valid, never, zero...)
	chk.export("item7-patched-invalid-honest", src7, "P, Q conditioned; invalid statement", invalid, never)
	chk.export("item7-patched-invalid-zero", src7, "P, Q conditioned; invalid statement", invalid, never, zero...)
	if doProve {
		prove("item7-patched-valid-honest", ecc.BW6_761, &check2{}, valid)
		prove("item7-patched-invalid-zero", ecc.BW6_761, &check2{}, invalid, zero...)
	}

	// item 3
	src3 := "gnark v0.16.2 std/algebra/native/sw_grumpkin ScalarMul (GLV) (GHSA-3mvx-pp85-pm65 item 3, patched)"
	_, gg := grumpkin.Generators()
	sVal, sPrime := big.NewInt(12345), big.NewInt(999999)
	var r, rPrime grumpkin.G1Affine
	r.ScalarMultiplication(&gg, sVal)
	rPrime.ScalarMultiplication(&gg, sPrime)
	pt := func(a grumpkin.G1Affine) swg.G1Affine { return swg.G1Affine{X: a.X.String(), Y: a.Y.String()} }
	gm := compile(ecc.BN254, &grumpkinMul{})
	advice := solver.OverrideHint(solver.GetHintID(frontendcs.Bsb22CommitmentComputePlaceholder),
		adviceChallenge(big.NewInt(1234567891011)))
	isR := func(n string) bool { return strings.HasPrefix(n, "R") }
	gm.export("item3-patched-honest", src3, "S, Q conditioned; R = [S]Q target", &grumpkinMul{S: sVal, Q: pt(gg), R: pt(r)}, isR, advice)
	h := swg.GetHints()
	forged := []solver.Option{advice, solver.OverrideHint(solver.GetHintID(h[0]), onOtherScalar(h[0], sVal, sPrime))}
	gm.export("item3-patched-forged", src3, "S, Q conditioned; decomposition hint run on S' = 999999",
		&grumpkinMul{S: sVal, Q: pt(gg), R: pt(rPrime)}, isR, forged...)
	if doProve {
		prove("item3-patched-honest", ecc.BN254, &grumpkinMul{}, &grumpkinMul{S: sVal, Q: pt(gg), R: pt(r)})
		prove("item3-patched-forged", ecc.BN254, &grumpkinMul{}, &grumpkinMul{S: sVal, Q: pt(gg), R: pt(rPrime)}, forged[1:]...)
	}
}
