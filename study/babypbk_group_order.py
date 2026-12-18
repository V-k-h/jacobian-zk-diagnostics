#!/usr/bin/env python3
"""Numeric hypotheses of the group-order argument for circomlib's EscalarMulFix (BabyPbk).

EscalarMulFix(n, B) splits the scalar into segments of 249 bits; segment s, with base B_s and
nW windows of 3 bits a_0..a_{nW-1}, adds into an accumulator
    acc_0 = 2 * 8^nW * B_s      (dblLast: twice the out8 of the last window),
    acc_{i+1} = acc_i + (1 + a_i) 8^i B_s      (adders[i], a Montgomery addition).
At a solution where acc_i and the window output are the group multiples [k1] B_s, [k2] B_s
(true for i = 0 by the constant chains, and inductively while no addition is exceptional), the
degeneracy condition of adders[i], x1 = x2 together with its row lambda (x2 - x1) = y2 - y1, forces
P1 = P2, i.e. k1 = k2 (mod l), with l the order of B_s.  This script checks, with exact integers:
  (1) l is prime and BASE8 has order l (Edwards arithmetic on Baby Jubjub);
  (2) the segment and window structure for n = 253;
  (3) for every adders[i] of every segment and every a: 0 < k1 - k2 < l, so P1 = P2 never holds;
  (4) where k1 + k2 = l is reachable (P1 = -P2: the row reads 0 = -2 y1, no solution exists);
  (5) with --witness W.json (wire name -> value of an honest BabyPbk witness), that the circuit's
      window-table entries and dblLast are the claimed multiples, in Montgomery coordinates.
"""
import json
import sys

p = 21888242871839275222246405745257275088548364400416034343698204186575808495617
a_ed, d_ed = 168700, 168696
l = 2736030358979909402780800718157159386076813972158567259200215660948447373041
BASE8 = (5299619240641551281634865583518297030282874472190772894086521144482721001553,
         16950150798460657717958625567821834550301663161624707787222815936182638968203)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for b in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71):
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ed_add(P, Q):
    x1, y1 = P
    x2, y2 = Q
    t = d_ed * x1 * x2 * y1 * y2 % p
    x3 = (x1 * y2 + y1 * x2) * pow(1 + t, -1, p) % p
    y3 = (y1 * y2 - a_ed * x1 * x2) * pow(1 - t, -1, p) % p
    return x3, y3


def ed_mul(k, P):
    R, Q = (0, 1), P
    while k:
        if k & 1:
            R = ed_add(R, Q)
        Q = ed_add(Q, Q)
        k >>= 1
    return R


def to_mont(P):
    """circomlib Edwards2Montgomery: u = (1 + y) / (1 - y), v = u / x."""
    x, y = P
    u = (1 + y) * pow(1 - y, -1, p) % p
    return u, u * pow(x, -1, p) % p


def structure(n):
    nseg = (n - 1) // 246 + 1
    segs = []
    for s in range(nseg):
        nbits = 249 if s < nseg - 1 else n - (nseg - 1) * 249
        segs.append({"segment": s, "bits": nbits, "windows": (nbits - 1) // 3 + 1, "base_log2": 249 * s})
    return segs


def main():
    out = {}
    out["l_prime"] = is_prime(l)
    out["BASE8_on_curve"] = (a_ed * BASE8[0] ** 2 + BASE8[1] ** 2 - 1 - d_ed * BASE8[0] ** 2 * BASE8[1] ** 2) % p == 0
    out["BASE8_order_l"] = ed_mul(l, BASE8) == (0, 1) and BASE8 != (0, 1)
    segs = structure(253)
    out["segments"] = segs
    reach_minus = []
    ok_equal = True
    for sg in segs:
        nW = sg["windows"]
        top_bits = sg["bits"] - 3 * (nW - 1)     # bits that exist in the last window (others are 0)
        for i in range(nW):
            amax = 7 if i < nW - 1 else (1 << top_bits) - 1
            S = (8 ** i - 1) // 7                 # sum_{j<i} 8^j
            k1min, k1max = 2 * 8 ** nW + S, 2 * 8 ** nW + 8 * S
            k2min, k2max = 8 ** i, (1 + amax) * 8 ** i
            if not (0 < k1min - k2max and k1max - k2min < l):
                ok_equal = False
            if k1min + k2min <= l <= k1max + k2max:
                reach_minus.append({"segment": sg["segment"], "adder": i})
    out["adders_never_equal_points"] = ok_equal
    out["opposite_points_reachable_at"] = reach_minus
    if len(sys.argv) > 2 and sys.argv[1] == "--witness":
        w = json.load(open(sys.argv[2]))
        bad = []
        B = BASE8
        for sg in segs:
            base = ed_mul(1 << sg["base_log2"], B)
            nW = sg["windows"]
            pre = f"main.mulFix.segments[{sg['segment']}]"
            for i in range(nW):
                Pi = ed_mul(8 ** i, base)
                for m, comp in ((2, "dbl2"), (3, "adr3"), (4, "adr4"), (5, "adr5"), (6, "adr6"), (7, "adr7"), (8, "adr8")):
                    u, v = to_mont(ed_mul(m, Pi))
                    key = f"{pre}.windows[{i}].{comp}.out"
                    got = (int(w.get(key + "[0]", -1)), int(w.get(key + "[1]", -1)))
                    if got != (u, v):
                        bad.append(key)
            u, v = to_mont(ed_mul(2 * 8 ** nW, base))
            key = f"{pre}.dblLast.out"
            if (int(w.get(key + "[0]", -1)), int(w.get(key + "[1]", -1))) != (u, v):
                bad.append(key)
        out["table_constants_checked"] = sum(7 * sg["windows"] + 1 for sg in segs)
        out["table_constants_mismatched"] = bad[:10]
        out["table_constants_ok"] = not bad
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
