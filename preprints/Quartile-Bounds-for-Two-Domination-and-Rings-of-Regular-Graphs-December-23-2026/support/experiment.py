"""Reproduce v1 and v2 tables with exact integer/rational arithmetic and test the graph constructions."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
from platform import python_implementation, python_version


def require(truth, label):
    if not truth:
        raise ArithmeticError(label)


def decimals(x, digits=9, up=False):
    if x < 0:
        return "-" + decimals(-x, digits, not up)
    scale = 10**digits
    n = -((-x * scale) // 1) if up else (x * scale) // 1
    return f"{n // scale}.{n % scale:0{digits}d}"


def tail(p, d):
    return (1 + (d - 1) * p) * (1 - p) ** d


def potential(p, d):
    return (d + 2 / p - 2) * (1 - p) ** d


def bounds(n, m, leaves, twos, p):
    return p * n + m * potential(p, 3) + (1 - p) * leaves + tail(p, 2) * twos


def g_out(p, d):
    return (1 - p) ** d + d * p * (1 - p) ** (d - 1)


def h_val(p, D, d):
    return g_out(p, d) - p if d <= D else (1 - p) * g_out(p, d)


def tail_hub(p, k):
    return (k + 2 * (1 - p) / p) * (1 - p) ** k


def p_ge1(p, z):
    return 1 - (1 - p) ** z


def p_ge2(p, z):
    return Q(0) if z == 0 else 1 - (1 - p) ** z - z * p * (1 - p) ** (z - 1)


def c1_coef(p, D, e):
    return Q(1) if e == 1 else Q(e, e - 1) * p_ge2(p, D - 1)


def ub_s0(p, D, M, d, e):
    r = d - e
    base = (1 - p) * (1 - p) ** r * c1_coef(p, D, e)
    if r >= 1:
        base += (1 - p) * p * (1 - p) ** (r - 1) * (r * p_ge2(p, D - 1) + M)
    return base


def ub_s1(p, D, d, e):
    if e == 0:
        return (1 - p) * (1 - p) ** (d - 1)
    return (1 - p) * (1 - p) ** (d - 1 - e) * p_ge2(p, D - 1)


def reductions():
    print("=== v1 reciprocal reductions (4 | n) ===")
    print("q   k   cap    linear test A*m <= B*n+C    max n")
    caps = [3, 4, 6, 15, 17, 17, 17, 17, 8, 5, 4, 3, 2, 2]
    for q, cap in enumerate(caps, 4):
        k = 3 if q <= 6 else 4 if q <= 10 else 5 if q <= 14 else 6
        A = k**3 * (q + 2) - (2 * k + 1) * (k - 1) ** 3
        B, C = k * k, 2 * (k - 1) * k * k
        possible = []
        for j in range(2, 7):
            p = Q(1, j)
            coeff = q + 2 - 4 * (q - 2) * p - potential(p, 3)
            if coeff > 0:
                possible.append((8 * p + 2 * (1 - p)) // coeff)
        require(min(possible) == cap, ("multiplicity cap", q))
        nmax = 4 * (q - 2) * cap + 8
        require(nmax <= 620, ("order cap", q))
        print(f"{q:2}  {k:2}  {cap:4}         {A:4} {B:4} {C:4}         {nmax:4}")
    for q, expected in [(16, [116, 120]), (17, [128])]:
        orders = [
            n
            for n in range(4, 8 * (q - 2) + 9, 4)
            if all(bounds(n, 2, 2, 0, Q(1, j)) >= 2 * (q + 2) for j in range(2, 7))
        ]
        require(orders == expected, ("reciprocal order list", q))
        print("q", q, "orders after reciprocal tests", orders)
    p = Q(2, 11)
    v16 = bounds(116, 2, 2, 0, p)
    require(v16 < 36, "q16")
    print("q=16 n=116 p=2/11 worst bound", v16, "< 36")
    p = Q(4, 23)
    for leaves in range(3):
        v = bounds(128, 2, leaves, 2 - leaves, p)
        print("q=17 n=128 p=4/23 leaves", leaves, "bound", v)
        require((v < 38) == (leaves < 2), "leaf count")
    gap = v - 38

    def saving(d):
        return (d - 1) * p * (1 - p) ** d

    print("gap", gap, decimals(gap), "rounded down")
    for label, value in [
        ("min single 2..35", min(map(saving, range(2, 36)))),
        ("shared at 36", tail(p, 36)),
        ("two at 40", 2 * saving(40)),
    ]:
        require(value > gap, label)
        print(label, decimals(value), "rounded down, exceeds gap")
    for p in [Q(1, k) for k in range(2, 7)] + [Q(2, 11), Q(4, 23)]:
        for d in range(128):
            require(potential(p, d) - potential(p, d + 1) == tail(p, d), (p, d))
    print("Telescoping checked at 7 parameters and degrees 0..127")


def rank_conventions():
    print("=== v2 rank conventions on Oliver's 11-vertex graph ===")
    degs = [1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8]
    n = len(degs)
    m = max(Counter(degs).values())
    a = sum(1 for d in degs if d <= 2)
    gamma2 = 6  # reported in PALOMAR-2026-12-15-000020-v1
    q_floor = degs[max(1, n // 4) - 1]
    q_ceil = degs[(n + 3) // 4 - 1]
    b_floor = m * (q_floor + a) - 1
    b_ceil = m * (q_ceil + a) - 1
    require((n, m, a, q_floor, q_ceil) == (11, 2, 2, 1, 3), "Oliver degree stats")
    require(b_floor == 5 < gamma2 and b_ceil == 9 >= gamma2, "rank separation")
    print(f"n={n} m={m} a={a} gamma2={gamma2}: q_floor=d_2={q_floor} -> bound {b_floor} (violation); q_ceil=d_3={q_ceil} -> bound {b_ceil} (slack {b_ceil - gamma2})")


def hub_mis_checks():
    print("=== v2 Hub+MIS+Bernoulli rational constants ===")
    # (label, p, D, K, M, s, claimed_C)
    configs = [
        ("HubMisP16", Q(1, 6), 9, 5, Q(2, 3), Q(0), Q(72151, 10000)),
        ("HubMisParam p=0.20", Q(1, 5), 7, 5, Q(1, 2), Q(0), Q(536892, 100000)),
        ("HubMisParam p=0.19", Q(19, 100), 7, 5, Q(1, 2), Q(0), Q(589409, 100000)),
        ("HubMisParam p=0.18", Q(9, 50), 8, 5, Q(11, 20), Q(0), Q(639713, 100000)),
        ("HubMisMid p=0.24", Q(6, 25), 5, 5, Q(9, 25), Q(0), Q(392042, 100000)),
        ("HubMisMid p=0.22", Q(11, 50), 6, 5, Q(9, 20), Q(0), Q(456120, 100000)),
        ("HubMisMid p=0.19 slack", Q(19, 100), 8, 5, Q(522, 1000), Q(1301, 100000), Q(581838, 100000)),
        ("HubMisSlack p=0.34", Q(17, 50), 3, 5, Q(225, 1000), Q(280, 10000), Q(191547, 100000)),
        ("HubMisSlack p=0.27", Q(27, 100), 4, 5, Q(288, 1000), Q(0), Q(314232, 100000)),
        ("HubMisSlack p=0.25", Q(1, 4), 5, 5, Q(352, 1000), Q(46, 10000), Q(360519, 100000)),
        ("HubMisSlack p=0.23", Q(23, 100), 6, 5, Q(437, 1000), Q(106, 10000), Q(418263, 100000)),
        ("HubMisSlack p=0.21", Q(21, 100), 7, 5, Q(483, 1000), Q(172, 10000), Q(490907, 100000)),
    ]
    for label, p, D, K, M, s, claimed in configs:
        for t in range(D):
            require(t * (p_ge1(p, D - 1 - t) - p_ge2(p, D - 1)) <= M, (label, "tri", t))
        for d in range(3, D + 1):
            require((1 - p) / K <= g_out(p, d) - p, (label, "hub_cost", d))
            for e in range(1, min(K - 1, d) + 1):
                rhs = g_out(p, d) - p + (s if d == D else 0)
                require(ub_s0(p, D, M, d, e) <= rhs, (label, "s0_lo", d, e))
            for e in range(min(K - 1, d - 1) + 1):
                rhs = g_out(p, d) - p + (s if d == D else 0)
                require(ub_s1(p, D, d, e) + (1 - p) / K <= rhs, (label, "s1_lo", d, e))
        const = sum(h_val(p, D, d) + (s if d == D else 0) for d in range(3, D + 1)) + tail_hub(p, D + 1)
        require(const <= claimed, (label, "const", const, claimed))
        p_str = "1/6" if p == Q(1, 6) else f"{float(p):.2f}"
        print(f"{label:24s} p={p_str:4s} D={D} K={K} s={float(s):.5f} exact_C<={decimals(const, 6, up=True)} <= {decimals(claimed, 6, up=True)}")

    # K=6 infinite tail vs finite-pivot d=15 at q=5, a=1
    p, D = Q(33, 100), 3
    C_inf = (g_out(p, 3) - p) + tail_hub(p, 4)
    C_inf_up = Q(2039477, 1000000)
    require(C_inf <= C_inf_up, "K6 inf const")
    # n <= 4*(3m + 1) = 12m + 4, target = 6m
    m_inf_req = (4 * p + (1 - p)) / (6 - 12 * p - C_inf_up)
    m_inf = int(m_inf_req) + 1
    require(m_inf == 3805, ("m_inf", m_inf, m_inf_req))

    H = Q(14276, 1000000)
    require((1 - p) * g_out(p, 15) <= H, "K6 H pivot")
    p_fin = p + H
    a_fin = 1 - p_fin
    C_fin = sum(h_val(p, D, d) - H for d in range(3, 15))
    require(p_fin == Q(344276, 1000000) and a_fin == Q(655724, 1000000), "K6 fin slope")
    require(C_fin <= Q(1821260, 1000000), ("K6 fin C", C_fin))
    C_fin_up = Q(1821260, 1000000)
    m_fin_req = (4 * p_fin + a_fin) / (6 - 12 * p_fin - C_fin_up)
    m_fin = int(m_fin_req) + 1
    require(m_fin == 43, ("m_fin", m_fin, m_fin_req))
    print(f"HubMisK6 p=0.33 D=3 K=6 inf:  C<={decimals(C_inf,6,up=True)} (claimed 2.039477) -> q=5,a=1 needs m>{decimals(m_inf_req,4)} => m>={m_inf}")
    print(f"HubMisK6 p=0.33 D=3 K=6 d=15: slope=0.344276 a_coef=0.655724 C<={decimals(C_fin,6,up=True)} (claimed 1.821260) -> q=5,a=1 needs m>{decimals(m_fin_req,4)} => m>={m_fin}")
    # Verify every Table 2 Hub+MIS region claim and BernUniversal p=37/100 at (q=4, a>=1, m>=5)
    def closes(p_val, c_up, q, m, a):
        n_max = 4 * (m * (q - 2) + a)
        return p_val * n_max + (1 - p_val) * a + c_up * m < m * (q + a)

    region_checks = [
        (Q(1, 6), Q(72151, 10000), [(18, 2, 0), (17, 2, 1)]),
        (Q(9, 50), Q(639713, 100000), [(16, 3, 1), (17, 2, 1)]),
        (Q(19, 100), Q(589409, 100000), [(15, 7, 1)]),
        (Q(1, 5), Q(536892, 100000), [(13, 4, 2), (12, 3, 3), (13, 3, 3), (14, 52, 1), (19, 2, 0), (15, 2, 4)]),
        (Q(19, 100), Q(581838, 100000), [(14, 26, 1), (15, 6, 1), (14, 3, 2), (15, 3, 2)]),
        (Q(11, 50), Q(456120, 100000), [(11, 7, 2), (11, 4, 3)]),
        (Q(6, 25), Q(392042, 100000), [(8, 4, 3), (9, 4, 3), (8, 11, 2), (9, 10, 2), (10, 9, 2)]),
        (Q(21, 100), Q(490907, 100000), [(12, 5, 2)]),
        (Q(23, 100), Q(418263, 100000), [(10, 8, 2)]),
        (Q(1, 4), Q(360519, 100000), [(8, 9, 2), (9, 9, 2), (4, 3, 4), (10, 3, 4)]),
        (Q(27, 100), Q(314232, 100000), [(7, 8, 2), (6, 4, 3), (7, 4, 3)]),
        (Q(17, 50), Q(191547, 100000), [(4, 3, 2)]),
        (Q(33, 100), Q(2039477, 1000000), [(6, 6, 2), (5, 3805, 1)]),
        (p_fin, C_fin_up, [(5, 43, 1), (5, 4, 2), (5, 3, 3)]),
    ]
    for p_val, c_up, tuples in region_checks:
        for q, m, a in tuples:
            require(closes(p_val, c_up, q, m, a), ("tab2_region", p_val, q, m, a))
    p_bern = Q(37, 100)
    c_bern = (1 - p_bern) ** 3 * (2 + p_bern) / p_bern
    require(closes(p_bern, c_bern, 4, 5, 1), "bern_q4_m5_a1")
    print(f"BernUniversal p=0.37: C={decimals(c_bern, 6, up=True)} -> q=4,a>=1,m>=5 closes (slope={decimals(8*p_bern+c_bern, 6, up=True)} < 5)")
    print("All Table 2 Hub+MIS region claims verified.")



def C_bin(n, k):
    return comb(max(n, 0), k)


def outside(h, k, d):
    return C_bin(h - d, k) + d * C_bin(h - d, k - 1)


def miss(h, k, d):
    return outside(h - 1, k, d)


def pool_check(a, h, k):
    """Independent transcription of the ten integer tests for a saturated prefix."""
    ratios = []
    for s in range(1, 11):
        n = h - s
        w = C_bin(n, k)
        loss, gain = w // 2000, w // 17

        def zero(r, u):
            t = n - 1 - r
            return max(0, C_bin(t, k) - outside(t, k, u))

        @lru_cache(None)
        def one(r, u):
            t = n - 1 - r
            b = C_bin(t, k - 1)
            return max(
                c * (b - C_bin(t - u + c, k - 1))
                + (r - c) * max(0, b - outside(t, k - 1, u - c))
                for c in range(min(u, r) + 1)
            )

        diff = [outside(n, k, d) - miss(n, k, d) for d in range(3, 8)]
        require(diff == sorted(diff, reverse=True) and min(diff) >= 0, diff)
        for d in range(3, h + 1):
            upper = miss(n, k, d)
            if d <= 7:
                upper -= gain
                require(C_bin(n - d, k) <= upper, ("low", d))
            for e in range(1, s + 1):
                u, v = 6 - (e - 1) // 2, 6 - max(0, e - 2) // 2
                r = max(0, d - e)
                t = max(0, d - 1 - e)
                b1 = min(C_bin(n - 1 - t, k), zero(t, u))
                b0 = (
                    C_bin(n - d, k) + one(r, 6)
                    if e == 1
                    else min(miss(n, k, r), zero(r, u) + zero(r, v) + one(r, u))
                )
                require(
                    max(b0, b1) <= upper + (e * loss if d >= 8 else 0),
                    ("local", a, h, k, s, d, e),
                )
        total = (
            (a + k) * w
            + sum(miss(n, k, 3 + i // 2) for i in range(h))
            + sum(diff[i // 2] for i in range(s))
            + 7 * s * loss
            - (10 - s) * gain
        )
        ratios.append(Q(total, w))
    require(max(ratios) < 34, (a, h, k, max(ratios)))
    return max(ratios)


def without_replacement():
    print("=== v2 hypergeometric without-replacement checks ===")
    v = sum(2 * miss(20, 7, d) for d in range(3, 14))
    require(v == 213928 and 11 * C_bin(20, 7) + v < 14 * C_bin(20, 7), "last quartile-three case")
    print(f"Q3 boundary: C(20,7)={C_bin(20,7)} sum_2g7={v} lhs={11*C_bin(20,7)+v} < rhs={14*C_bin(20,7)}")
    for a, target, k, last in [
        (0, 34, 20, 119),
        (1, 34, 20, 114),
        (2, 34, 19, 110),
        (3, 34, 19, 106),
        (2, 36, 20, 120),
        (3, 36, 20, 116),
        (4, 36, 19, 112),
    ]:
        first = (216 * target - 3250 - 180 * a + 35) // 36
        vals = []
        for n in range(first, last + 1):
            h = n - a
            cost = a + k + Q(sum(miss(h, k, 3 + i // 2) for i in range(h)), C_bin(h, k))
            require(cost < target, ("simple", n, cost))
            vals.append(cost)
        print(f"Sample a={a} B={target} k={k} n={first}..{last} max_upper={decimals(max(vals), up=True)}")
    for a, h, k, j in [
        (0, 120, 19, 20),
        (1, 115, 19, 20),
        (1, 114, 19, 20),
        (2, 110, 18, 19),
        (2, 109, 18, 19),
        (3, 105, 18, 19),
        (3, 104, 18, 19),
    ]:
        degrees = [3 + i // 2 for i in range(h + 1)]
        degrees.remove(7)
        cost = a + j + Q(sum(miss(h, j, d) for d in degrees), C_bin(h, j))
        require(cost < 34, ("prefix", a, h))
        p_up = pool_check(a, h, k)
        print(f"Saturated a={a} h={h} k={k} j={j} prefix_up={decimals(cost, up=True)} pool_up={decimals(p_up, up=True)}")
    # Diagnostic for open v2 corner (q,a,m)=(13,4,2) at n=103,104 (not yet formalized in Lean)
    for n in (103, 104):
        h = n - 4
        best_packed = min(4 + k + Q(sum(miss(h, k, 3 + i // 2) for i in range(h)), C_bin(h, k)) for k in range(15, 23))
        degs_p = [3 + i // 2 for i in range(h + 1)]
        degs_p.remove(7)
        prefix_18 = 4 + 18 + Q(sum(miss(h, 18, d) for d in degs_p), C_bin(h, 18))
        pool_17 = pool_check(4, h, 17)
        require(best_packed > 34 and prefix_18 < 34 and pool_17 < 34, ("13_4_2_diag", n, best_packed, prefix_18, pool_17))
        print(f"Diagnostic (13,4,2) n={n} h={h}: packed={decimals(best_packed, 6)} prefix18={decimals(prefix_18, 6, up=True)} pool17={decimals(pool_17, 6, up=True)}")



def v2_failure_caps():
    print("=== v2 failure caps (ceiling rank, no 4 | n) ===")
    a2_m = [2, 3, 5, 7, 8, 8, 7, 6, 4, 3, 2]
    a2_n = [4 * (m * (q - 2) + 2) for q, m in zip(range(4, 15), a2_m)]
    require(max(a2_m) == 8 and max(a2_n) == 232, ("a2 caps", a2_m, a2_n))
    print("a=2 q=4..14 max_m:", list(zip(range(4, 15), a2_m)))
    print("a=2 q=4..14 max_n:", list(zip(range(4, 15), a2_n)), "global max_n =", max(a2_n))
    # From Revision.order_cap_a3 (q=4, m>=3, a>=2 closes a=3 as well)
    a3_m = [2, 2, 3, 3, 3, 3, 3, 3, 2, 2]
    a3_n = [4 * (m * (q - 2) + 3) for q, m in zip(range(4, 14), a3_m)]
    require(max(a3_m) == 3 and max(a3_n) == 120, ("a3 caps", a3_m, a3_n))
    print("a=3 q=4..13 max_m:", list(zip(range(4, 14), a3_m)))
    print("a=3 q=4..13 max_n:", list(zip(range(4, 14), a3_n)), "global max_n =", max(a3_n))
    a4_n = [4 * (2 * (q - 2) + 4) for q in range(4, 14)]
    require(max(a4_n) == 104, ("a4 caps", a4_n))
    print("a=4 (m=2 only) q=4..13 max_n:", list(zip(range(4, 14), a4_n)), "global max_n =", max(a4_n))


def minimum_interval(d):
    def derivative(p):
        return 1 - (1 - p) ** (d - 1) * (1 + (d * d - 1) * p)

    lo, hi = Q(1, d + 1), Q(1)
    require(derivative(lo) < 0 < derivative(hi), d)
    for _ in range(56):
        mid = (lo + hi) / 2
        if derivative(mid) >= 0:
            hi = mid
        else:
            lo = mid
    lower = lo + (1 + (d - 1) * lo) * (1 - hi) ** d
    upper = lo + tail(lo, d)
    require(0 <= upper - lower < Q(1, 10**13), d)
    return lower, upper


def comparison():
    print("=== Regular-graph benchmark M_q (BJ16 Table 1 + Bernoulli) ===")
    bj = [50000] * 3 + [
        49754, 46682, 44016, 41702, 39679, 37957,
        36459, 35117, 33914, 33385, 33052, 32762,
        32505, 32277, 32074, 31891, 31726, 31574,
        31436, 31309, 31192,
    ]
    print("Degree   tabular   Bernoulli interval (outward rounding, 56 bisections)")
    left = right = Q(0)
    for d, num in enumerate(bj, 3):
        l, u = minimum_interval(d)
        ref = Q(num, 100000)
        require(u < ref if d >= 11 else l > ref, ("crossing", d))
        print(f"{d:2}      {decimals(ref, 5)}   [{decimals(l)}, {decimals(u, up=True)}]")
        left += min(ref, l)
        right += min(ref, u)
        if d >= 10 and (d + 6) % 4 == 0:
            q = (d + 6) // 4
            err = Q(5, 100000)
            require(right + err < q if q == 4 else left - err > q, ("comparison", q))
            print(
                "q", q, "sum", decimals(left), decimals(right, up=True),
                "difference", decimals(left - q), decimals(right - q, up=True),
            )
    for d in range(27, 31):
        l, u = minimum_interval(d)
        require(u < Q(1, 4), ("subquarter", d))
        print(f"{d:2}      >0.30     [{decimals(l)}, {decimals(u, up=True)}]")
        left += l
        right += u
    err = Q(5, 100000)
    require(right + err < 9, ("comparison", 9))
    print(
        "q 9 sum", decimals(left), decimals(right, up=True),
        "difference", decimals(left - 9), decimals(right - 9, up=True),
    )


def connected(adj):
    seen = {0}
    stack = [0]
    while stack:
        for w in adj[stack.pop()] - seen:
            seen.add(w)
            stack.append(w)
    return len(seen) == len(adj)


def ring(q, m):
    k = 4 * q - 8
    require(m % 2 == 0 and m > k + 2, "circulant parameters")
    adj = [set() for _ in range(k * m)]

    def edge(u, v):
        require(u != v and u not in adj[v], "simple")
        adj[u].add(v)
        adj[v].add(u)

    for i in range(k):
        d, offset = i + 3, i * m
        for j in range(m):
            for r in range(1, d // 2 + 1):
                if (j, r) != (0, 1):
                    edge(offset + j, offset + (j + r) % m)
            if d % 2 and j < m // 2:
                edge(offset + j, offset + j + m // 2)
        edge(offset + 1, (offset + m) % (k * m))
    degrees = sorted(map(len, adj))
    require(connected(adj) and len(adj) % 4 == 0, "connected, admissible")
    require(degrees[len(adj) // 4 - 1] == q and min(degrees) == 3, "quartile")
    require(Counter(degrees) == {i + 3: m for i in range(k)}, "profile")
    print("Ring q", q, "m", m, "n", len(adj), "degree range", (3, k + 2))
    return adj


def small_check():
    print("=== Circulant rings and local repair checks ===")
    m, q = 12, 4
    adj = ring(q, m)
    minima = []
    for index in range(4 * q - 8):
        base = index * m
        block = [{y - base for y in adj[base + x] if base <= y < base + m} for x in range(m)]
        cut = [s.copy() for s in block]
        block[0].add(1)
        block[1].add(0)
        require(connected(block) and all(len(s) == index + 3 for s in block), index)

        def valid(D, outside_ok):
            return all(
                x in D or len(neighbours & D) + int(outside_ok and x < 2) >= 2
                for x, neighbours in enumerate(cut if outside_ok else block)
            )

        best = m
        for r in range(m + 1):
            for choice in combinations(range(m), r):
                D = set(choice)
                if valid(D, False):
                    best = min(r, best)
                if valid(D, True):
                    require(valid(D | {0}, False), "repair")
        minima.append(best)
    print("Block minima", minima, "ring lower bound", sum(minima) - len(minima))
    print("Local repair tests", len(minima) * 2**m)
    for q in range(5, 9):
        ring(q, 4 * q - 4)


def sharp_rings():
    print("=== Sharpness rings K4 and K4,4 ===")

    def exact_gamma2(adj):
        n = len(adj)
        for r in range(1, n + 1):
            for comb_v in combinations(range(n), r):
                mask = 0
                for v in comb_v:
                    mask |= 1 << v
                if all((mask & (1 << v)) or (adj[v] & mask).bit_count() >= 2 for v in range(n)):
                    return r
        return n

    def switch_copies(block, a, b, copies):
        h = len(block)
        adj = [0] * (copies * h)
        for idx in range(copies):
            off = idx * h
            for u in range(h):
                for v in range(u + 1, h):
                    if (block[u] & (1 << v)) and not (u == a and v == b):
                        adj[off + u] |= 1 << (off + v)
                        adj[off + v] |= 1 << (off + u)
            nxt = ((idx + 1) % copies) * h
            adj[off + b] |= 1 << (nxt + a)
            adj[nxt + a] |= 1 << (off + b)
        sets = [{v for v in range(len(adj)) if adj[u] & (1 << v)} for u in range(len(adj))]
        require(connected(sets), "sharp ring connected")
        return adj

    k4 = [0b1110, 0b1101, 0b1011, 0b0111]
    for copies in (2, 3):
        g = switch_copies(k4, 0, 1, copies)
        require(all(x.bit_count() == 3 for x in g), "k4 3-regular")
        val = exact_gamma2(g)
        require(val == 2 * copies, ("k4 ring", copies, val))
        print(f"Sharp ring K4 copies {copies} n {4 * copies} gamma2 {val}")
    k44 = [0b11110000] * 4 + [0b00001111] * 4
    g = switch_copies(k44, 0, 4, 2)
    require(all(x.bit_count() == 4 for x in g), "k44 4-regular")
    val = exact_gamma2(g)
    require(val == 8, ("k44 ring", 2, val))
    print("Sharp ring K4,4 copies 2 n 16 gamma2", val)


if __name__ == "__main__":
    print("Command: python3 experiment.py")
    print(python_implementation(), python_version(), "standard library, exact rational arithmetic")
    reductions()
    rank_conventions()
    hub_mis_checks()
    without_replacement()
    v2_failure_caps()
    comparison()
    small_check()
    sharp_rings()
    print("All finite checks passed.")
