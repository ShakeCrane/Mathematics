#!/usr/bin/env python3
"""Exact rational and numerical verification for:
Two-Point Autocorrelation and Extremal Shift-Set Variance of the Goldbach Singular Series.

Uses Python standard library only (fractions, math).
"""

from fractions import Fraction
import math
import sys


def primes_up_to(limit: int) -> list[int]:
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            for m in range(p * p, limit + 1, p):
                sieve[m] = False
    return [p for p, ok in enumerate(sieve) if ok]


def odd_primes_up_to(limit: int) -> list[int]:
    return [p for p in primes_up_to(limit) if p > 2]


def exact_sign_gap_certificates() -> None:
    """Verify the sharp rational bounds J >= 715/768, P_5 <= 32/31,
    and forbidden covariance interval (-1/31, 15/128) of width 593/3968."""
    # Exact check of sum_{m >= 5} 1 / (m - 1)^4 < 1 / 192 (actually <= 1/256 + tail)
    # Using telescoping bound: for k >= 4, 1/k^4 < 1/(3*(k-1/2)^3) - 1/(3*(k+1/2)^3)
    # Even simpler elementary rational bound over all odd primes p >= 5:
    # sum_{p >= 5, p odd prime} (p-1)^(-4) <= 1/4^4 + 1/6^4 + 1/10^4 + 1/12^4 + sum_{m >= 8} 1/(2m)^4
    # Since sum_{m >= 8} 1/(2m)^4 = (1/16) * sum_{m >= 8} 1/m^4 <= (1/16) * integral_7^infty x^(-4) dx = 1/(16*3*7^3) = 1/16464.
    s4_head = Fraction(1, 4**4) + Fraction(1, 6**4) + Fraction(1, 10**4) + Fraction(1, 12**4)
    s4_tail = Fraction(1, 16 * 3 * (7**3))  # 1/16464
    s4_upper = s4_head + s4_tail
    assert s4_upper < Fraction(1, 180), f"s4_upper too large: {float(s4_upper)}"

    # Since J = (1 - 1/16) * prod_{p >= 5} (1 - (p-1)^(-4)) >= (15/16) * (1 - s4_upper):
    j_lower_sharp = Fraction(15, 16) * (1 - s4_upper)
    j_cert = Fraction(715, 768)  # 715/768 = (15/16) * (143/144) = 0.93098958...
    assert j_lower_sharp > j_cert, f"Expected {float(j_lower_sharp)} > {float(j_cert)}"

    # Exact check of prod_{p >= 5} (1 + (p-1)^(-3)) <= 32/31:
    # sum_{p >= 5} (p-1)^(-3) <= 1/4^3 + 1/6^3 + 1/10^3 + 1/12^3 + 1/16^3 + 1/18^3
    #   + (1/8) * sum_{m >= 11} 1/m^3, where sum_{m >= 11} 1/m^3 <= integral_10^infty x^(-3) dx = 1/200.
    s3_head = (
        Fraction(1, 4**3)
        + Fraction(1, 6**3)
        + Fraction(1, 10**3)
        + Fraction(1, 12**3)
        + Fraction(1, 16**3)
        + Fraction(1, 18**3)
    )
    s3_tail = Fraction(1, 8 * 200)  # 1/1600
    s3_upper = s3_head + s3_tail
    assert s3_upper < Fraction(1, 32), f"s3_upper = {float(s3_upper)} not < 1/32"
    # By prod (1 + x_i) <= 1 / (1 - sum x_i):
    p5_upper = Fraction(1, 1 - s3_upper)
    p5_cert = Fraction(32, 31)
    assert p5_upper < p5_cert, f"Expected {float(p5_upper)} < {float(p5_cert)}"

    # Consequent sign-gap endpoints:
    r_3div_min = j_cert * Fraction(6, 5)
    c_3div_min = r_3div_min - 1
    r_3ndiv_max = Fraction(15, 16) * p5_cert
    c_3ndiv_max = r_3ndiv_max - 1
    gap_width = c_3div_min - c_3ndiv_max

    assert r_3div_min == Fraction(143, 128)
    assert c_3div_min == Fraction(15, 128)
    assert r_3ndiv_max == Fraction(30, 31)
    assert c_3ndiv_max == Fraction(-1, 31)
    assert gap_width == Fraction(593, 3968)

    print(
        f"[PASS] Sharp sign-gap certificate: J >= {j_cert} ({float(j_cert):.8f}), "
        f"P5 <= {p5_cert} ({float(p5_cert):.8f}), "
        f"forbidden C(h) gap = ({c_3ndiv_max}, {c_3div_min}) of width {gap_width} ({float(gap_width):.8f})"
    )


def exact_local_identities() -> None:
    """Verify local Euler factors, delta_p, first moment, and exponent-7 second moment
    exactly in Q for all odd primes p <= 200."""
    for p in odd_primes_up_to(200):
        pf = Fraction(p)
        cp = pf * (pf - 2) / (pf - 1) ** 2
        bp = Fraction(1, pf - 2)
        g3_p = 1 + Fraction(1, (pf - 1) ** 3)
        j_p = 1 - Fraction(1, (pf - 1) ** 4)
        delta_p = Fraction(1, (pf - 2) * (pf**2 - 2 * pf + 2))

        assert cp**2 * (1 + 2 * bp / pf + bp**2 / pf) == g3_p
        assert cp**2 * (1 + 2 * bp / pf) == j_p
        assert j_p * (1 + delta_p) == g3_p
        assert ((pf - 1) / pf) * j_p + (1 / pf) * g3_p == 1
        assert ((pf - 1) / pf) * j_p**2 + (1 / pf) * g3_p**2 == 1 + Fraction(1, (pf - 1) ** 7)
    print("[PASS] Exact local identities (G3, J, delta_p, first moment, exponent-7 second moment) for all odd primes p <= 200")


def collision_count(A: list[int], g: int) -> int:
    counts = [0] * g
    for a in A:
        counts[a % g] += 1
    return sum(c * c for c in counts)


def balanced_min_collision(H: int, g: int) -> int:
    q, r = divmod(H, g)
    return r * (q + 1) ** 2 + (g - r) * q**2


def exact_shift_set_variance_checks() -> None:
    """Verify truncated shift-set variance extremals, non-interval minimizers,
    strict upper bound, and Fejer bridge V(H) = H C(0) + 2 sum (H-h) C(h)."""
    # Build odd squarefree divisors up to 45 using primes {3, 5, 7, 11, 13}
    primes = [3, 5, 7, 11, 13]
    divisors = [1]
    for p in primes:
        divisors += [d * p for d in divisors]

    def b_func(d: int) -> Fraction:
        res = Fraction(1)
        for p in primes:
            if d % p == 0:
                res *= Fraction(1, p - 2)
        return res

    C_trunc = Fraction(1)
    for p in primes:
        C_trunc *= Fraction(p * (p - 2), (p - 1) ** 2)

    def V_trunc(A: list[int]) -> Fraction:
        H = len(A)
        total = Fraction(0)
        for d in divisors:
            bd = b_func(d)
            for e in divisors:
                be = b_func(e)
                g = math.gcd(d, e)
                total += (bd * be / (d * e)) * (g * collision_count(A, g) - H * H)
        return C_trunc * C_trunc * total

    def C_trunc_lag(h: int) -> Fraction:
        # Exact truncated covariance C_P(h) = R_P(h) - 1
        r_val = Fraction(1)
        for p in primes:
            if h % p == 0:
                r_val *= 1 + Fraction(1, (p - 1) ** 3)
            else:
                r_val *= 1 - Fraction(1, (p - 1) ** 4)
        return r_val - 1

    V_one = V_trunc([0])
    assert V_one == C_trunc_lag(0), "V({0}) must equal C(0)"

    # 1. Verify Fejer bridge V({0,...,H-1}) == H*C(0) + 2*sum_{h=1}^{H-1} (H-h)*C(h)
    for H in range(1, 10):
        I_H = list(range(H))
        v_direct = V_trunc(I_H)
        v_fejer = H * C_trunc_lag(0) + 2 * sum((H - h) * C_trunc_lag(h) for h in range(1, H))
        assert v_direct == v_fejer, f"Fejer bridge mismatch at H={H}"

        # Non-interval balanced minimizer: 2 * {0, ..., H-1} (since gcd(2, g) = 1 for all odd g)
        A_even = [2 * k for k in range(H)]
        assert V_trunc(A_even) == v_direct, f"2*I_H should match V(I_H) at H={H}"

        # Non-balanced set strictly exceeds V(I_H) for H >= 2
        if H >= 2:
            A_ap3 = [3 * k for k in range(H)]
            assert V_trunc(A_ap3) > v_direct, f"3*I_H should strictly exceed V(I_H) at H={H}"
            assert V_trunc(A_ap3) < H * H * V_one, f"Strict upper bound failed at H={H}"

    # 2. Primorial-spaced progression A_Q = {0, Q, 2Q} with Q = 3*5*7*11*13 = 15015
    # matches H^2 * V_trunc({0}) on the truncated prime set {3,5,7,11,13}
    Q = 3 * 5 * 7 * 11 * 13
    assert V_trunc([0, Q, 2 * Q]) == 9 * V_one
    print("[PASS] Exact Fejer bridge, non-interval minimizers (2*I_H), strict upper bound, and primorial saturation verified in Q")


def numerical_constants_and_empirical_check() -> None:
    """Compute high-precision numerical values of J, G3, C(0), exponent-7 variance,
    and compare against Cesaro average of C(h) and C(h)^2 up to X = 20000."""
    primes = odd_primes_up_to(5000)
    J = 1.0
    G3 = 1.0
    M7 = 1.0
    for p in primes:
        J *= 1.0 - (p - 1) ** (-4)
        G3 *= 1.0 + (p - 1) ** (-3)
        M7 *= 1.0 + (p - 1) ** (-7)

    # Precompute delta_p for primes <= 20000 for empirical Cesaro check
    X = 20000
    emp_primes = odd_primes_up_to(X)
    R_vals = [J] * (X + 1)
    for p in emp_primes:
        factor = 1.0 + 1.0 / ((p - 2) * (p * p - 2 * p + 2))
        for m in range(p, X + 1, p):
            R_vals[m] *= factor

    c_vals = [R_vals[h] - 1.0 for h in range(1, X + 1)]
    mean_c = sum(c_vals) / X
    mean_c2 = sum(c * c for c in c_vals) / X
    mean_3div = sum(R_vals[h] for h in range(3, X + 1, 3)) / (X // 3)
    mean_3ndiv = sum(R_vals[h] for h in range(1, X + 1) if h % 3 != 0) / (X - X // 3)
    min_3div = min(R_vals[h] - 1.0 for h in range(3, X + 1, 3))
    max_3ndiv = max(R_vals[h] - 1.0 for h in range(1, X + 1) if h % 3 != 0)

    assert min_3div >= 15 / 128, f"Violation of 3|h lower bound: {min_3div}"
    assert max_3ndiv <= -1 / 31, f"Violation of 3∤h upper bound: {max_3ndiv}"
    assert abs(mean_c) < 1e-3
    assert abs(mean_c2 - (M7 - 1.0)) < 1e-4
    assert abs(mean_3div - 9 / 8) < 1e-3
    assert abs(mean_3ndiv - 15 / 16) < 1e-3

    print(f"[INFO] Numerical constants (p <= 5000): J ≈ {J:.10f}, G3 ≈ {G3:.10f}, V({{0}}) = G3-1 ≈ {G3-1:.10f}")
    print(f"[INFO] Exponent-7 theoretical limit M7 - 1 ≈ {M7 - 1.0:.10f}; empirical X={X} mean C(h)^2 ≈ {mean_c2:.10f}")
    print(f"[INFO] Mod-3 conditional means (X={X}): E[R|3|h] ≈ {mean_3div:.8f} (theory 1.125), E[R|3∤h] ≈ {mean_3ndiv:.8f} (theory 0.9375)")
    print(f"[INFO] Observed extrema (1 <= h <= {X}): max_{{3∤h}} C(h) ≈ {max_3ndiv:.8f} <= -1/31 ({-1/31:.8f}), min_{{3|h}} C(h) ≈ {min_3div:.8f} >= 15/128 ({15/128:.8f})")
    print("[PASS] Empirical Cesaro check agrees with theoretical limits and certified sign gap")


def main() -> int:
    exact_sign_gap_certificates()
    exact_local_identities()
    exact_shift_set_variance_checks()
    numerical_constants_and_empirical_check()
    print("ALL VERIFICATION CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
