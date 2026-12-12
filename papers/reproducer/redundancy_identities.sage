# Deterministic check of the Lemma 7.2 (local-redundancy) certificate on the Theorem 9.1 gadget.
# Run: sage papers/reproducer/redundancy_identities.sage   (expects: identities exact: True; rank 15 of 15)
# Lemma 7.2 identities for the Thm 9.1 gadget, checked as exact polynomial identities over F_p (BN254 r).
p = 21888242871839275222246405745257275088548364400416034343698204186575808495617
R = PolynomialRing(GF(p), ['x','s'] + ['u%d'%i for i in range(1,6)] + ['y%d'%i for i in range(1,6)] + ['b%d'%j for j in range(1,9)])
x, s = R.gens()[0:2]; u = R.gens()[2:7]; y = R.gens()[7:12]; b = R.gens()[12:20]
ok = True
for i in range(5):   # (s-1)*[s(y_i-u_i)] = (y_i-u_i)*[s(s-1)]
    ok &= ((s-1)*(s*(y[i]-u[i])) - (y[i]-u[i])*(s*(s-1))) == 0
g = sum(2^j*b[j] for j in range(8)) - s            # weighted-sum row, b_j weight 2^(j-1) with 1-based j
w = (s-1)*prod(bj-1 for bj in b)
# explicit cofactors: w*b_j = q_j * b_j(b_j-1),  w*s = q_s * s(s-1)
qs = {}
for j in range(8):
    qs['b%d'%(j+1)] = 2^j*(s-1)*prod(b[k]-1 for k in range(8) if k != j)
qs['s'] = -prod(bj-1 for bj in b)
combo = sum(qs['b%d'%(j+1)]*b[j]*(b[j]-1) for j in range(8)) + qs['s']*s*(s-1)
ok &= (w*g - combo) == 0
pt = {s:0, **{bj:0 for bj in b}}
print("identities exact:", ok, "| w at degenerate witness:", w.subs(pt), "(nonzero)" if w.subs(pt) != 0 else "")
# retained rows: 5 chain + 8 bit + s(s-1) + conditioning e_x = 15; check rank 15 at a degenerate witness
xv = GF(p)(3); uv = [xv^2]; [uv.append(uv[-1]^2) for _ in range(4)]
vals = {x:xv, s:0, **{u[i]:uv[i] for i in range(5)}, **{y[i]:GF(p)(7+i) for i in range(5)}, **{bj:0 for bj in b}}
rows = [u[0]-x^2] + [u[i+1]-u[i]^2 for i in range(4)] + [bj*(bj-1) for bj in b] + [s*(s-1)]
M = matrix(GF(p), [[r.derivative(v).subs(vals) for v in R.gens()] for r in rows] + [[1 if v==x else 0 for v in R.gens()]])
print("rank of retained rows at degenerate witness:", M.rank(), "of", M.nrows())
