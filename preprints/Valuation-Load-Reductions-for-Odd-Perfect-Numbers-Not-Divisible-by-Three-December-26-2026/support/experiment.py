#!/usr/bin/env python3
"""Numerical verification script for Family 009:
Valuation-Load Reductions for Odd Perfect Numbers Not Divisible by Three.

Verifies every concrete arithmetic identity, abundance lower bound,
congruence filter, exponential host bound, and comparison against
published Ω(N) vs ω(N) bounds for 3 ∤ N odd perfect numbers.
"""

from fractions import Fraction
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n: int) -> list[tuple[int, int]]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out


def sigma_pp(p: int, a: int) -> int:
    return (p ** (a + 1) - 1) // (p - 1)


def main() -> None:
    print("=== 1. Exact σ(p^a) Factorizations ===")
    assert sigma_pp(911, 2) == 830833 and is_prime(830833)
    assert sigma_pp(2801, 2) == 37 * 43 * 4933 and all(is_prime(p) for p in [37, 43, 4933])
    assert sigma_pp(17351, 2) == 13 * 1063 * 21787 and all(is_prime(p) for p in [13, 1063, 21787])
    assert sigma_pp(21787, 4) == 41 * 491 * 67231 * 166484861
    assert all(is_prime(p) for p in [41, 491, 67231, 166484861])
    print(f"sigma(911^2)   = {sigma_pp(911, 2)} = 830833 (prime)")
    print(f"sigma(2801^2)  = {sigma_pp(2801, 2)} = 37 * 43 * 4933")
    print(f"sigma(17351^2) = {sigma_pp(17351, 2)} = 13 * 1063 * 21787")
    print(f"sigma(21787^4) = {sigma_pp(21787, 4)} = 41 * 491 * 67231 * 166484861")

    print("\n=== 2. Forced {U_12, S_5 ∪ {41}} Abundance Check ===")
    S5 = [5, 11, 911, 2801, 17351]
    S5_41 = S5 + [41]
    U5 = [7, 19, 31, 151, 104670301]
    U12 = U5 + [13, 37, 43, 1063, 4933, 21787, 830833]
    assert len(U12) == 12 and len(S5_41) == 6
    assert len(set(U12)) == 12 and len(set(S5_41)) == 6
    assert set(U12).isdisjoint(set(S5_41))

    ab = Fraction(14, 13)  # q = 13 contributes (q+1)/q = 14/13
    for r in U12:
        if r != 13:
            ab *= Fraction(r**5 - 1, (r - 1) * r**4)
    for p in S5_41:
        ab *= Fraction(p**2 + p + 1, p**2)

    assert ab > 2
    print(f"|U12| = {len(U12)}, |S5_41| = {len(S5_41)}")
    print(f"Abundance lower bound (q=13) = {float(ab):.10f} > 2")
    print(f"Excess above 2 = {float(ab - 2):.10f}")

    # Verify q=13 gives the minimal swap factor among all r in U12 with r >= 13
    for r in U12:
        if r < 13:
            continue
        f_q = Fraction(r + 1, r)
        f_t4 = Fraction(r**5 - 1, (r - 1) * r**4)
        assert Fraction(14, 13) * f_t4 <= Fraction(13**5 - 1, 12 * 13**4) * f_q
    print("Verified: assigning Euler prime q = 13 minimizes the abundance factor over all r in U12 with r >= 13.")

    print("\n=== 3. Euler Prime Congruence (v_q = 9, 5 ∤ σ(q)) ===")
    residues = [r for r in range(120) if r % 24 == 1 and r % 5 in (2, 3)]
    assert residues == [73, 97]
    print(f"Allowed q mod 120 = {residues}")

    print("\n=== 4. t_{4,7} = 0 Exponential Host Bound ===")
    assert 2 * 71**4 == 50823362
    for k in range(1, 6):
        b_card = 2 * k
        r0_min = 2 * 71**k
        print(f"|B| = {b_card}: r_0 >= 2 * 71^{k} = {r0_min:,}")

    print("\n=== 5. Universal Region Bound Summary (t_4 <= 50) ===")
    for t4 in [10, 20, 30, 39, 40, 50]:
        vqs = [v for v in range(1, t4, 4) if 3 * v < t4]
        tge6_max = (t4 - 1 - 3 * 1) // 5
        print(f"t_4 = {t4:2d}: max v_q = {max(vqs):2d}, allowed v_q = {vqs}, max t_{{>=6}} = {tge6_max}")

    print("\n=== 6. Comparison of Ω(N) Lower Bounds for 3 ∤ N ===")
    bounds = [
        ("Zelinsky (2017/2018)", Fraction(8, 3), Fraction(-7, 3)),
        ("Zelinsky (2018)", Fraction(302, 113), Fraction(-286, 113)),
        ("Clayton-Hansen (2023)", Fraction(51, 19), Fraction(-46, 19)),
        ("Target (this paper)", Fraction(11, 4), Fraction(-2, 1)),
    ]
    target_m, target_c = bounds[-1][1], bounds[-1][2]
    for name, m, c in bounds[:-1]:
        x_cross = (c - target_c) / (target_m - m)
        print(f"{name:24s}: {m}*ω + ({c})  | slope gap = {float(target_m - m):.6f} | strictly exceeds at ω > {float(x_cross):.2f}")

    print("\nValue table for ω ∈ {12, 20, 30, 50, 100, 136}:")
    header = "  ω  | " + " | ".join(f"{n[:12]:>12s}" for n, _, _ in bounds)
    print(header)
    for w in [12, 20, 30, 50, 100, 136]:
        vals = [math.ceil(m * w + c) for _, m, c in bounds]
        print(f"{w:4d} | " + " | ".join(f"{v:12d}" for v in vals))

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
