#!/usr/bin/env python3
"""Exact finite-window enumeration for the square-energy manuscript.

All combinatorial decisions use integers. Floating point is used only to
evaluate the closed-form constant C(lambda) for display.
"""
from fractions import Fraction
from math import acosh, gcd, isqrt, sqrt


def floor_lambda_sqrt(n: int, lam: Fraction) -> int:
    return isqrt(lam.numerator * lam.numerator * n) // lam.denominator


def phi(n: int) -> int:
    result, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            result -= result // p
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        result -= result // m
    return result


def divisor_weight(q: int) -> Fraction:
    return sum((Fraction(phi(d), d) for d in range(1, q + 1) if q % d == 0),
               Fraction(0, 1))


def main_constant(lam: Fraction) -> float:
    total = 0.0
    kmax = (lam.numerator * lam.numerator - 1) // (
        8 * lam.denominator * lam.denominator
    )
    x = float(lam)
    for k in range(1, kmax + 1):
        weight = float(divisor_weight(2 * k))
        bracket = x * acosh(x / sqrt(8 * k)) - sqrt(x * x - 8 * k)
        total += weight * bracket
    return (16.0 / 3.0) * (2.0 * sqrt(2.0) - 1.0) * total


def exact_energy_excess(X: int, lam: Fraction):
    """Return E_lambda(X), sorted-collision count, and diagonal count.

    The exact energy multiplicity is 8 for u < v and 4 for u = v.
    """
    Y = 2 * X - 1
    Hmax = floor_lambda_sqrt(Y, lam)
    sorted_total = 0
    diagonal_total = 0
    kmax = (lam.numerator * lam.numerator - 1) // (
        8 * lam.denominator * lam.denominator
    )

    for k in range(1, kmax + 1):
        q = 2 * k
        for u in range(1, max(1, Hmax - q)):
            vmax = Hmax - u - q
            vmin = max(u, (q * (X + k) + u - 1) // u)
            vmax = min(vmax, (q * (Y + Hmax + k)) // u)
            if vmax < vmin:
                continue

            period = q // gcd(q, u)
            first = ((vmin + period - 1) // period) * period
            for v in range(first, vmax + 1, period):
                a = (u * v) // q - k
                d = a + u + v + q
                if a < X:
                    continue

                hi = min(Y, a)
                if hi < X or hi + floor_lambda_sqrt(hi, lam) < d:
                    continue

                lo, right = X, hi
                while lo < right:
                    mid = (lo + right) // 2
                    if mid + floor_lambda_sqrt(mid, lam) >= d:
                        right = mid
                    else:
                        lo = mid + 1

                count = hi - lo + 1
                sorted_total += count
                if u == v:
                    diagonal_total += count

    energy = 8 * sorted_total - 4 * diagonal_total
    return energy, sorted_total, diagonal_total


def main():
    lambdas = [Fraction(3), Fraction(4), Fraction(5), Fraction(6)]
    sizes = [10_000, 100_000]
    for lam in lambdas:
        C = main_constant(lam)
        print(f"lambda={lam}, C(lambda)={C:.12f}")
        for X in sizes:
            energy, sorted_count, diagonal = exact_energy_excess(X, lam)
            ratio = energy / (X ** 1.5)
            print(
                f"  X={X:>7}, E={energy:>12}, "
                f"E/X^(3/2)={ratio:.9f}, "
                f"ratio/C={ratio / C:.9f}, diagonal={diagonal}"
            )


if __name__ == "__main__":
    main()
