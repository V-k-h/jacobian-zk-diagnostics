"""Nested Pocklington primality certificates (generated with Sage; verified independently by the
checker): n prime if n - 1 = F R with F^2 > n, F fully factored, and for each prime q | F a base a with
a^(n-1) = 1 (mod n) and gcd(a^((n-1)/q) - 1, n) = 1.  Primes below 2^40 are left to trial division."""
import json, sys
from sage.all import factor, Integer, gcd, power_mod, is_prime

SMALL = 1 << 40


def cert(n):
    n = Integer(n)
    assert is_prime(n)
    if n < SMALL:
        return {"n": str(n)}
    fac = factor(n - 1)
    out = {"n": str(n), "factors": []}
    for q, e in fac:
        a = 2
        while not (power_mod(a, n - 1, n) == 1 and gcd(power_mod(a, (n - 1) // q, n) - 1, n) == 1):
            a += 1
        out["factors"].append({"q": str(q), "e": int(e), "a": int(a), "cert": cert(q)})
    return out


if __name__ == "__main__":
    names = {"bn254_r": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
             "babyjubjub_l": 2736030358979909402780800718157159386076813972158567259200215660948447373041}
    json.dump({k: cert(v) for k, v in names.items()}, open(sys.argv[1], "w"), indent=1)
    print("ok")
