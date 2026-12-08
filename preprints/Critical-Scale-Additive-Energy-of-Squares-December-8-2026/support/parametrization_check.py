#!/usr/bin/env python3
"""Independent small-range check of the square-collision parametrization.

The first count forms all ordered pair sums directly. The second count uses
the (k,u,v) parametrization and the 8/4 ordered multiplicities.
This is a finite consistency check, not a proof of the asymptotic.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt


def floor_lambda_sqrt(n: int, lam: Fraction) -> int:
    return isqrt(lam.numerator * lam.numerator * n) // lam.denominator


def direct_energy_excess(n: int, lam: Fraction) -> int:
    h = floor_lambda_sqrt(n, lam)
    squares = [j * j for j in range(n, n + h + 1)]
    pair_sums = Counter(x + y for x in squares for y in squares)
    energy = sum(multiplicity * multiplicity
                 for multiplicity in pair_sums.values())
    size = len(squares)
    return energy - (2 * size * size - size)


def parametrized_energy_excess(n: int, lam: Fraction) -> int:
    h = floor_lambda_sqrt(n, lam)
    kmax = (lam.numerator * lam.numerator - 1) // (
        8 * lam.denominator * lam.denominator
    )
    total = 0
    for k in range(1, kmax + 1):
        q = 2 * k
        for u in range(1, h - q + 1):
            vmax = h - u - q
            for v in range(u, vmax + 1):
                if (u * v) % q:
                    continue
                a = (u * v) // q - k
                d = a + u + v + q
                if a >= n and d <= n + h:
                    total += 4 if u == v else 8
    return total


def main() -> None:
    checks = 0
    for lam_int in range(1, 9):
        lam = Fraction(lam_int)
        for n in range(1, 101):
            direct = direct_energy_excess(n, lam)
            parametrized = parametrized_energy_excess(n, lam)
            if direct != parametrized:
                raise AssertionError(
                    f"mismatch: lambda={lam}, n={n}, "
                    f"direct={direct}, parametrized={parametrized}"
                )
            checks += 1
    print(f"PASS: {checks} exact direct/parametrized energy comparisons "
          "(lambda=1..8, n=1..100)")


if __name__ == "__main__":
    main()
