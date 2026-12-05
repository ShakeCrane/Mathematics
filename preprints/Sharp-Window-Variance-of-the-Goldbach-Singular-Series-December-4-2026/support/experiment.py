"""Exact rational and integer-interval verification for the Goldbach singular series
window variance manuscript. Uses Python standard library only; no float decisions."""
from fractions import Fraction as F
from math import prod, gcd, isqrt

def check_finite_product(ps):
    P = prod(ps)
    C = prod(F(p * (p - 2), (p - 1) ** 2) for p in ps)
    b = {1: F(1)}
    for p in ps:
        b.update({d * p: v / (p - 2) for d, v in list(b.items())})
    a = {}
    for d, x in b.items():
        for e, y in b.items():
            g = gcd(d, e)
            a[g] = a.get(g, F(0)) + C * C * x * y / (d * e)
    v = lambda H: sum(c * (H % g) * (g - H % g) for g, c in a.items())
    peak = (prod(1 + F(p + 1, (p - 1) ** 3) for p in ps) - 1) / 4
    vals = [v(H) for H in range(P)]
    assert max(vals) == peak and v((P - 1) // 2) == peak and v(0) == 0
    seq = [C * sum(x for d, x in b.items() if n % d == 0) - 1 for n in range(P)]
    assert sum(seq) == 0
    pref = [F(0)]
    for x in seq * 2:
        pref.append(pref[-1] + x)
    hs = range(P) if P <= 105 else [0, 1, 2, 3, 7, 15, 31, 105, (P - 1) // 2, (P + 1) // 2, P - 1]
    for H in hs:
        direct = sum((pref[m + H] - pref[m]) ** 2 for m in range(P)) / P
        assert direct == v(H), (ps, H, direct, v(H))
    print(
        'primes', ps, 'P', P, 'all formula windows', P, 'direct windows', len(hs),
        'peak', peak, 'approx', float(peak),
        'maximizers', [i for i, x in enumerate(vals) if x == peak], flush=True
    )

def check_signed_multiplicative():
    """Verify exact equivalence of direct period variance and random squarefree modulus
    law for a signed multiplicative Ramanujan family on P = 3 * 5 * 7 = 105."""
    ps = [3, 5, 7]
    alphas = {3: F(-1, 5), 5: F(3, 20), 7: F(-1, 20)}
    P = prod(ps)
    W = []
    for n in range(P):
        val = F(1)
        for p in ps:
            cp = (p - 1) if (n % p == 0) else -1
            val *= (F(1) + alphas[p] * cp)
        W.append(val)
    assert sum(W) == P
    wG = {1: F(1)}
    for p in ps:
        wp = alphas[p] ** 2
        nw = {}
        for g, wg in wG.items():
            nw[g] = wg * (1 - wp)
            nw[g * p] = wg * wp
        wG = nw
    pref = [F(0)]
    for x in W * 2:
        pref.append(pref[-1] + (x - 1))
    for H in range(1, 25):
        direct = sum((pref[m + H] - pref[m]) ** 2 for m in range(P)) / P
        rand_mod = sum(wg * (H % g) * (g - (H % g)) for g, wg in wG.items())
        assert direct == rand_mod, (H, direct, rand_mod)
    print('signed multiplicative identity (P=105, H=1..24): EXACT PASS', flush=True)

def check_infinite_bounds_and_second_gap():
    """Rigorous integer-interval and exact-rational certificate for:
    (1) enclosing M = (K-1)/4, and
    (2) the secondary range gap separating 15|H from (3|H, 5∤H) via P_17 = 255255."""
    y = 10000
    sieve = bytearray(b'\x01') * (y + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(y) + 1):
        if sieve[p]:
            sieve[p * p : y + 1 : p] = b'\x00' * ((y - p * p) // p + 1)
    odd_primes = [p for p in range(3, y + 1) if sieve[p]]

    # 1. Exact rational enclosure for M = (K-1)/4 using integer scale B = 10^24
    B = 10 ** 24
    K_lo_int = B
    K_hi_int = B
    for p in odd_primes:
        num = (p - 1) ** 3 + p + 1
        den = (p - 1) ** 3
        K_lo_int = (K_lo_int * num) // den
        K_hi_int = (K_hi_int * num + den - 1) // den
    # Tail > y: K_{>y} <= 1 / (1 - (1/(y-1) + 1/(y-1)^2)) = (y-1)^2 / ((y-1)^2 - y)
    k_rem_num = (y - 1) ** 2
    k_rem_den = (y - 1) ** 2 - y
    K_hi_full = (K_hi_int * k_rem_num + k_rem_den - 1) // k_rem_den
    M_lo = (F(K_lo_int, B) - 1) / 4
    M_hi = (F(K_hi_full, B) - 1) / 4
    assert M_lo > F(19235258, 10**8)
    assert M_hi < F(19239684, 10**8)
    print(
        'rigorous enclosing decimals for M: 0.19235258 < M < 0.19239684 '
        '(exact rational endpoint assertions; float display not used for decisions)', flush=True
    )

    # 2. Exact integer/rational certificate for the second range gap at P_17 = 255255
    plist = [3, 5, 7, 11, 13, 17]
    P = prod(plist)
    D = prod((p - 1) ** 4 for p in plist)
    w_int = {1: 1}
    for p in plist:
        m = (p - 1) ** 4
        nw = {}
        for g, wg in w_int.items():
            nw[g] = wg * (m - 1)
            nw[g * p] = wg
        w_int = nw
    assert sum(w_int.values()) == D
    g_list = [(g, wg) for g, wg in w_int.items() if g > 1]

    max_15 = 0
    max_H = 0
    for H in range(0, P, 15):
        v = 0
        for g, wg in g_list:
            r = H % g
            v += wg * r * (g - r)
        if v > max_15:
            max_15 = v
            max_H = H

    min_3_not5 = None
    min_H = 0
    for H in range(0, P, 3):
        if H % 5 == 0:
            continue
        v = 0
        for g, wg in g_list:
            r = H % g
            v += wg * r * (g - r)
        if min_3_not5 is None or v < min_3_not5:
            min_3_not5 = v
            min_H = H

    K_le17 = prod(F((p - 1) ** 3 + p + 1, (p - 1) ** 3) for p in plist)
    K_tail_hi = B
    J_tail_lo = B
    J_tail_hi = B
    for p in odd_primes:
        if p <= 17:
            continue
        k_num = (p - 1) ** 3 + p + 1
        k_den = (p - 1) ** 3
        K_tail_hi = (K_tail_hi * k_num + k_den - 1) // k_den
        j_num = (p - 1) ** 4 - 1
        j_den = (p - 1) ** 4
        J_tail_lo = (J_tail_lo * j_num) // j_den
        J_tail_hi = (J_tail_hi * j_num + j_den - 1) // j_den

    K_gt17_hi = (K_tail_hi * k_rem_num + k_rem_den - 1) // k_rem_den
    j_rem_num = 3 * (y - 1) ** 3 - 1
    j_rem_den = 3 * (y - 1) ** 3
    J_gt17_lo = (J_tail_lo * j_rem_num) // j_rem_den
    J_gt17_hi = J_tail_hi

    K_hi_cert = K_le17 * F(K_gt17_hi, B)
    J_lo_f = F(J_gt17_lo, B)
    J_hi_f = F(J_gt17_hi, B)
    E_gcd15_sq = F(105, 64)
    T17_cond15_hi = ((K_hi_cert - E_gcd15_sq) - J_lo_f * (K_le17 - E_gcd15_sq)) / 4
    sup_15_hi = J_hi_f * F(max_15, D) + T17_cond15_hi
    inf_3_not5_lo = J_lo_f * F(min_3_not5, D)
    assert inf_3_not5_lo > sup_15_hi, (sup_15_hi, inf_3_not5_lo)
    # Published decimal endpoints are outward-rounded exact rationals.
    scale = 10**10
    sup_upper = F(295877102, scale)
    inf_lower = F(297239946, scale)
    gap_lower = inf_lower - sup_upper
    assert sup_15_hi <= sup_upper, (sup_15_hi, sup_upper)
    assert inf_3_not5_lo >= inf_lower, (inf_3_not5_lo, inf_lower)
    assert gap_lower == F(1362844, scale)
    print(
        f'second gap certificate (P_17=255255, y={y}): '
        f'sup(15|H)<=0.0295877102 (at H={max_H}), '
        f'inf(3|H,5∤H)>=0.0297239946 (at H={min_H}), '
        f'certified width>=0.0001362844', flush=True
    )

if __name__ == '__main__':
    for ps in ([3], [3, 5], [3, 5, 7], [3, 5, 7, 11]):
        check_finite_product(ps)
    check_signed_multiplicative()
    check_infinite_bounds_and_second_gap()
    print('PASS', flush=True)
