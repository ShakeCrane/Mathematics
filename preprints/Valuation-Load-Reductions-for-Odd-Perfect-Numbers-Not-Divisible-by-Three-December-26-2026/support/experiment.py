#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact finite checks for Family 009. Run from the manuscript directory."""

from fractions import Fraction as F
from math import ceil, isqrt, prod
from platform import python_version


def prime(p: int) -> bool:
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def sigma(p: int, a: int) -> int:
    return sum(p**i for i in range(a + 1))


def factor_checks() -> None:
    factors = {
        (5, 2): [31],
        (11, 2): [7, 19],
        (911, 2): [830833],
        (2801, 2): [37, 43, 4933],
        (17351, 2): [13, 1063, 21787],
        (21787, 4): [41, 491, 67231, 166484861],
    }
    for (p, a), fs in factors.items():
        assert prime(p) and all(map(prime, fs)) and sigma(p, a) == prod(fs)
        print(f"sigma({p}^{a}) =", " * ".join(map(str, fs)))

    u5 = {7, 19, 31, 151, 104670301}
    s5 = {5, 11, 911, 2801, 17351}
    u12 = u5.union(*(factors[p, 2] for p in s5))
    assert u12 == u5 | {13, 37, 43, 1063, 4933, 21787, 830833}
    assert len(u12) == 12 and all(prime(r) and r % 3 == 1 for r in u12)
    assert all(prime(p) and p % 3 == 2 for p in s5 | {41})

    def f(r, k):
        return F(sigma(r, k), r**k)

    def certificate(q):
        return (prod(f(r, 1 if q == r else 4) for r in u12)
                * prod(f(p, 2) for p in s5 | {41}))

    value = certificate(13)
    assert F(203334425185, 10**11) < value < F(203334425195, 10**11)
    assert value < certificate(None)
    assert all(value < certificate(r) for r in u12 if r > 13)
    print(f"A_13(U12, S5 + 41) = {float(value):.10f} (rounded), exact comparison > 2")

    # The second certificate uses only four prescribed valuations.
    required = set().union(*(factors[p, 2] for p in [5, 11, 2801, 17351]))
    assert {7, 19, 31, 13, 37, 43, 21787} <= required
    assert all(p % 4 == 3 for p in (7, 19, 31, 21787))
    exponents = {5: 2, 7: 2, 11: 2, 19: 2, 31: 2, 13: 1, 37: 1, 41: 1, 43: 1}
    m = prod(p**k for p, k in exponents.items())
    sm = prod(sigma(p, k) for p, k in exponents.items())
    assert (m, sm) == (43606319977895675, 87412997668395168)
    assert sm > 2*m
    assert all(sigma(21787, k) % r == 0 for k, r in enumerate([4, 3, 4, 41, 4], 1))
    print(f"Nine-prime divisor M = {m}, sigma(M) = {sm}, excess = {sm - 2*m}")


def count_checks() -> None:
    # Maxima for the projected inequality alone, not realizability by an integer N.
    for t, vmax, hmax in [(10, 1, 1), (20, 5, 3), (30, 9, 5), (39, 9, 7),
                           (40, 13, 7), (50, 13, 9)]:
        pairs = [(v, h) for v in range(1, t, 4) for h in range(t) if 3*v + 5*h < t]
        assert (max(v for v, h in pairs), max(h for v, h in pairs)) == (vmax, hmax)
        print(f"t = {t}, separate maxima v = {vmax}, h = {hmax}")

    def passes(t, v, a, b, c):
        s = a + b + c
        return (a + 2*b + 3*c <= 4*t + v and
                4*(v + 4*t + 2*s) + 8 < 11*(1 + t + s))

    assert passes(39, 13, 40, 0, 43) and 40 == 39 + 1 and 3*13 == 39
    assert passes(1, 1, 2, 0, 1) and 1 + 1 + 3 < 136
    for x, a, b, c, D, s in [(51, 26, 1, 59, 53, 86), (50, 27, 0, 58, 54, 85)]:
        assert passes(x, 1, a, b, c) and 1 + x + s >= 136
        assert (2*a + b, a + b + c) == (D, s)
        print(f"Zero-branch witness (x,a,b,c) = {(x,a,b,c)}, D = {D}, s = {s}")

    residues = [q for q in range(120) if q % 24 == 1 and q % 5 in (2, 3)]
    assert residues == [73, 97]
    assert prime(241) and 241 % 24 == 1 and 241 % 5 == 1
    assert sigma(241, 1) % 5 and sigma(241, 9) % 5 == 0
    print("CRT residues with q = 1 mod 24 and q = 2 or 3 mod 5:", residues)
    assert sigma(21, 4) == 204205 < 71**2 * 41
    assert all(sigma(r, 4) % 60 == 41 for r in range(60)
               if r % 2 and r % 3 == 1 and r % 5 != 1)
    assert 2 * 71**4 == 50823362
    print("Conditional host bound for |B| = 8:", 2 * 71**4)


def table_checks() -> None:
    estimates = [
        ("Ochem-Rao 2014", F(2), F(51), [151, 251, 323]),
        ("Zelinsky 2018", F(8, 3), F(-7, 3), [131, 265, 361]),
        ("Zelinsky 2021", F(302, 113), F(-286, 113), [132, 265, 361]),
        ("Clayton-Hansen 2023", F(51, 19), F(-46, 19), [132, 266, 363]),
        ("Target", F(11, 4), F(-2), [136, 273, 372]),
    ]
    print("Ceilings for w = 50, 100, 136")
    for name, m, c, expected in estimates:
        assert [ceil(m*w + c) for w in (50, 100, 136)] == expected
        print(name, m, c, expected)
    assert F(11, 4) - F(51, 19) == F(5, 76) and -2 + F(46, 19) == F(32, 76)
    assert F(53) / (F(11, 4) - 2) == F(212, 3)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are checked.")
    print("python3 support/experiment.py | Python", python_version(), "| exact integer and rational checks")
    factor_checks()
    count_checks()
    table_checks()
    print("ALL CHECKS PASSED.")
