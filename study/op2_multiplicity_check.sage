# Counterexample: the F_p-tests pass, yet the geometric fibre is infinite. p = 7, alpha = 3 (non-square mod 7)
p = 7; F = GF(p); alpha = F(3)
assert not alpha.is_square()
R.<s,t,z> = PolynomialRing(F)
gens = [s*(s-1), t^2 - alpha - (1-alpha)*s, s*z]
pts = [(a,b,c) for a in F for b in F for c in F if all(g(a,b,c) == 0 for g in gens)]
print("F_p points:", pts)
J = matrix([[g.derivative(v) for v in (s,t,z)] for g in gens])
print("Jacobian ranks at F_p points:", [J.subs(s=a,t=b,z=c).rank() for (a,b,c) in pts])
I = R.ideal(gens)
print("Krull dimension of V over the closure:", I.dimension())
K.<r> = GF(p^2); assert r^0 == 1
sq = K(alpha).sqrt()
for zz in [K(0), K(1), r, r+2]:
    print("over F_49: (0, sqrt(alpha), z=%s) satisfies:" % zz, all(g.change_ring(K)(0, sq, zz) == 0 for g in gens))
# Lang-Weil step: p >= 32 d^(13/3) and Cafure-Matera give |C(F_p)| >= p^r/2
for d in [2, 4, 16, 64]:
    pmin = ceil(32 * d^(13/3))
    for pp in [pmin, 10*pmin]:
        lower = 1 - (d-1)*(d-2)/sqrt(RR(pp)) - 5*d^(13/3)/RR(pp)
        assert lower >= 0.5, (d, pp, lower)
print("Cafure-Matera factor >= 1/2 at p >= 32 d^(13/3): checked for d in {2,4,16,64}")
