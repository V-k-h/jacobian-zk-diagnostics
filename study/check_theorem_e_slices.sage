# Independent Sage cross-check of theorem_e_slice.py: generators vanish at a_W, Jacobian rank = #generators,
# Krull dimension of the slice ideal (from a lex Groebner basis), and zero elimination ideal per target.
import os
import json, itertools
D = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else '.', 'results', 'theorem-e-slice-systems.json')))
def dim_from_lead(lms, n):
    # Krull dimension of R/I = max |S| with no leading monomial supported inside S
    best = 0
    for k in range(n, -1, -1):
        for Sset in itertools.combinations(range(n), k):
            if all(any(e and (i not in Sset) for i, e in enumerate(m)) for m in lms):
                return k
    return 0
for name, s in D.items():
    p = int(s['p']); F = GF(p); n = len(s['W'])
    tgt = [s['W'].index(t) for t in s['targets']]
    res = []
    for t in tgt:
        order = [k for k in range(n) if k != t] + [t]          # target last in lex
        R = PolynomialRing(F, ['z%d' % k for k in order], order='lex')
        zz = dict(zip(order, R.gens()))
        gens = [sum(F(c) * prod(zz[k]**e for k, e in enumerate(m)) for m, c in g) for g in s['gens']]
        pt_map = {zz[k]: F(s['aW'][k]) for k in range(n)}
        gb = R.ideal(gens).groebner_basis(algorithm='toy:buchberger2')
        uni = [g for g in gb if set(g.variables()) <= {zz[t]}]
        lms = [tuple(g.lm().exponents()[0]) for g in gb]
        res.append((t, len(gb), dim_from_lead(lms, n), uni == []))
        if t == tgt[0]:
            J = matrix(F, [[g.derivative(zz[k]).subs(pt_map) for k in range(n)] for g in gens])
            van = all(g.subs(pt_map) == 0 for g in gens)
    print(name, '| vanish', van, '| rank', J.rank(), 'of', len(gens),
          '| per target (t, |GB|, dim, elimination ideal zero):', res)
